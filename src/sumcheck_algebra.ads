--  Sumcheck_Algebra: the array vocabulary of the sumcheck protocol
--  (Sections 6.1 to 6.4 of the spec), the circuit types and their
--  evaluation (Section 6.3), generic over a field (ADR 0024).
--
--  Documentation: docs/guide/03-sumcheck.md, Sections 3.2 and 3.3.
--  Decisions implemented here: ADR 0022 (scope and index names), 0023
--  (structural Gold against ghost references), 0024 (field by formal
--  package), 0025 (polynomials and Lagrange constants), 0027
--  (vectors), 0070 (the kernels in upstream's form and the ring laws),
--  0080 (the shape and the eq2 table); frame: ADR 0002, 0003, 0011,
--  0020, 0079.
--
--  Proof status, per instance (Sumcheck_Algebra_GF2_128 and
--  Sumcheck_Algebra_P256 are both library units and both proved).
--  Every subprogram is Silver.
--  Gold here is structural (ADR 0023): the postcondition says that the
--  executable code equals a ghost reference transcribing the formula
--  of the spec or of the upstream reference implementation, with the
--  operations in the order the reference applies them. No contract
--  below uses a field law. The bodies of Bind and Bindeq compute in
--  upstream's form, with fewer products, and reach the reference
--  through the ring laws of Field_Signature (ADR 0070). The algebraic
--  facts about the formulas themselves are tested, not proved: that
--  bindeq agrees with eq (register row V9), that the Lagrange basis
--  interpolates (V10), that the denominator inverses are inverses
--  (V11).
--
--    Eq               : Gold against Eq_Ref (product over the bits of
--                       X, least significant first, from One).
--    Eq2              : Gold by definition (expression function).
--    Bindeq           : Gold, pointwise against Bindeq_Ref, the
--                       recursive definition of Section 6.2.
--    Bind             : Gold, the formula of Section 6.1 with zero
--                       padding is the postcondition.
--    Bind_In_Place    : Gold, the postcondition of Bind on the vector
--                       as it came, the entries above untouched.
--    Eq2_Table        : Gold against Beq2: entry X is
--                       bindeq (G0) (X) + alpha bindeq (G1) (X).
--    Lagrange_Basis   : Gold by definition, with the per-field
--                       denominator inverses (ADR 0025).
--    Eval_Quad        : Gold against Acc_Ref (quad sum per output wire
--                       in term order, k * w[h1] * w[h0]) and Z_Ref
--                       (the Z assertions of Section 6.3.3).
--    Eval_Circuit     : Gold, layer by layer through Eval_Quad on one
--                       flat wire buffer: the input segment is W, every
--                       layer segment is the quad sum of the next, and
--                       the status is "all Z assertions hold and every
--                       output wire is Zero". The prover evaluates the
--                       packed circuit (Packed_Eval, Gold against the
--                       same references on the expansion, ADR 0080);
--                       Eval_Quad and Eval_Circuit stay as the oracle
--                       prover_kat compares it with, not on the program
--                       path.
--    Bind_G           : Gold, the per-term formula is the
--                       postcondition.
--    Eval_Bound_Quad  : Gold against EBQ_Ref (sum over terms in order).
--    Eval_Bound_Quad_T: Gold against EBQT_Ref: the same
--                       sum with eq read from the bindeq tables of
--                       Section 6.2, built once per layer, instead of
--                       computed bit by bit for every term. That the two
--                       sums agree is the tested fact that bindeq agrees
--                       with eq; Eval_Bound_Quad stays as the reference.
--                       Bind_G, Eval_Bound_Quad and Eval_Bound_Quad_T
--                       are not on the program path either: they are
--                       the oracles of the harnesses.
--    Shape_Of         : Gold by definition: the circuit without its
--                       terms (ADR 0080). The
--                       sizes of the proof, the challenges, the pads and
--                       the wires are functions of the shape, so that
--                       the units that need sizes only never hold the
--                       terms. Lemma_Shape_Of: a well-formed circuit has
--                       a shape that satisfies Shape_Ok.
--
--  Tested (docs/guide/03-sumcheck.md, Section 5): the explicit circuits
--  of Appendix B.3 and the algebra against an independent Python
--  reference (sumcheck_kat, tiers 1 and 2). Trusted
--  (docs/guide/trusted-base.md): that Same is the equality of the
--  element type (T6); the agreement of the compiled code with the
--  source proved, for the contracts and ghost code at the level
--  Proof_Only (T8); enough memory for the wire segments and tables on
--  the heap (P1).
--
--  Errors are statuses (ADR 0022, D6): a Z assertion that fails or an
--  output wire that is not Zero makes OK False; nothing is raised.
--
--  Index names (ADR 0022): for layer J, NW_In (J) is the number of
--  input wires (the reference's layers[J].nw, the draft's NW[J + 1])
--  and Logw (J) the number of sumcheck rounds; NW_Out (J) is the
--  number of output wires (layers[J - 1].nw, or noutput for J = 0).
--  A term of layer J has G < NW_Out (J) and H0, H1 < NW_In (J).
--
--  The verifier handles public data; no constant-time requirement
--  applies here (ADR 0022). The only branches on element values are
--  the tests k = Zero on circuit constants. Bind and Bind_In_Place
--  serve the prover as well, on the wires of a layer, private data:
--  their loops are fixed by the lengths and read no element in a
--  branch (ADR 0051); the guarantee is scoped to builds with
--  assertions disabled (ADR 0006, register row S4).
--
--  Eq2_Table is filled by recursion, as upstream's fill_recursive
--  (rust/runtime/sumcheck/src/eq.rs at d5e6be7, ADR 0080): the
--  entries split at their high bit, the weights of the two tables
--  carried down, in one array. The depth is L, at most Max_Bindeq_Log
--  (24), bounded by a Subprogram_Variant: the stack holds 24 frames of
--  two weights each. The table depends on public data only (the
--  challenges); the recursion branches on L alone, so the
--  constant-time discipline is not engaged.

pragma SPARK_Mode (On);

with Interfaces; use Interfaces;
with Proof_Levels;
with Ada.Numerics.Big_Numbers.Big_Integers;
use  Ada.Numerics.Big_Numbers.Big_Integers;
with Field_Signature;
with Ring_Laws;

generic
   with package F is new Field_Signature (<>);
package Sumcheck_Algebra is

   subtype Element is F.Element;

   Zero       : Element renames F.Zero;
   One        : Element renames F.One;
   P2         : Element renames F.P2;
   L0_Den_Inv : Element renames F.L0_Den_Inv;
   L1_Den_Inv : Element renames F.L1_Den_Inv;
   L2_Den_Inv : Element renames F.L2_Den_Inv;

   --  The field operations, reached through wrappers that carry no
   --  postcondition. The wrappers are opaque to the provers: the
   --  contracts of the concrete field (Mul_Ref for GF(2^128), the
   --  integer model for P-256) never enter a protocol proof, which
   --  keeps every proof below a matter of congruence between the code
   --  and its ghost reference (ADR 0023) and makes the verification
   --  conditions the same for every instance. Equality is the
   --  predefined "=" of the element type. The bodies are expression
   --  functions, hidden; only the ring laws below unhide them.
   function "+" (A, B : Element) return Element with
     Global => null, Inline,
     Annotate => (GNATprove, Hide_Info, "Expression_Function_Body");
   function "-" (A, B : Element) return Element with
     Global => null, Inline,
     Annotate => (GNATprove, Hide_Info, "Expression_Function_Body");
   function "*" (A, B : Element) return Element with
     Global => null, Inline,
     Annotate => (GNATprove, Hide_Info, "Expression_Function_Body");
   function Neg (A : Element) return Element with
     Global => null, Inline,
     Annotate => (GNATprove, Hide_Info, "Expression_Function_Body");
   use type F.Element;

   --  Logical equality for the structural contracts (Field_Signature):
   --  Same (A, B) is equality of terms for the provers and the
   --  predefined "=" at run time. Every "equals the reference" below is
   --  stated with Same; the semantic tests of the code (k = Zero, a
   --  product = Zero, an output = Zero) keep the predefined "=".
   function Same (A, B : Element) return Boolean renames F.Same;

   --  The ring laws of the field on the wrappers (ADR 0070), each
   --  proved from the law of the field with the wrappers unhidden.
   procedure Lemma_Mul_Assoc (A, B, C : Element) with
     Ghost => Proof_Only, Global => null,
     Post  => Same ((A * B) * C, A * (B * C));
   procedure Lemma_Mul_Comm (A, B : Element) with
     Ghost => Proof_Only, Global => null,
     Post  => Same (A * B, B * A);
   procedure Lemma_Mul_One (A : Element) with
     Ghost => Proof_Only, Global => null,
     Post  => Same (A * One, A);
   procedure Lemma_Mul_Distrib (A, B, C : Element) with
     Ghost => Proof_Only, Global => null,
     Post  => Same (A * (B + C), A * B + A * C);
   procedure Lemma_Mul_Distrib_Sub (A, B, C : Element) with
     Ghost => Proof_Only, Global => null,
     Post  => Same (A * (B - C), A * B - A * C);
   procedure Lemma_Add_Assoc (A, B, C : Element) with
     Ghost => Proof_Only, Global => null,
     Post  => Same ((A + B) + C, A + (B + C));
   procedure Lemma_Add_Comm (A, B : Element) with
     Ghost => Proof_Only, Global => null,
     Post  => Same (A + B, B + A);
   procedure Lemma_Add_Zero (A : Element) with
     Ghost => Proof_Only, Global => null,
     Post  => Same (A + Zero, A);
   procedure Lemma_Add_Neg (A : Element) with
     Ghost => Proof_Only, Global => null,
     Post  => Same (A + Neg (A), Zero);
   procedure Lemma_Sub_Def (A, B : Element) with
     Ghost => Proof_Only, Global => null,
     Post  => Same (A - B, A + Neg (B));

   --  The wrappers are the field's operations: for the units that
   --  read a value of the instance as an element of the field.
   procedure Lemma_Ops_Def (A, B : Element) with
     Ghost => Proof_Only, Global => null,
     Post  => Same (A + B, F."+" (A, B)) and then Same (A * B, F."*" (A, B))
              and then Same (Neg (A), F.Neg (A));

   --  Their consequences, for the bodies here and for the prover. The
   --  instance sees the wrappers only, so the contracts of the field
   --  stay out of these proofs.
   package RL is new Ring_Laws
     (Element, Zero, One, "+", "-", "*", Neg, Same,
      Lemma_Mul_Assoc, Lemma_Mul_Comm, Lemma_Mul_One, Lemma_Mul_Distrib,
      Lemma_Mul_Distrib_Sub, Lemma_Add_Assoc, Lemma_Add_Comm,
      Lemma_Add_Zero, Lemma_Add_Neg, Lemma_Sub_Def);

   --  The round evaluations of the prover from three sums (ADR 0070),
   --  on the operations of the field, which the prover computes with:
   --  Comb_F is RL.Comb, and each lemma below is the lemma of RL with
   --  the wrappers unhidden.
   function Comb_F (X, A0, S1, A2 : Element) return Element is
     (F."+" (F."+" (A0, F."*" (X, F."-" (F."-" (S1, A0), A2))),
             F."*" (F."*" (X, X), A2)))
   with Global => null, Inline;

   procedure Lemma_Comb_Zero_F (X : Element) with
     Ghost => Proof_Only, Global => null,
     Post  => Same (Comb_F (X, Zero, Zero, Zero), Zero);

   procedure Lemma_Comb_Add_F (X, A, S, D, A2, S2, D2 : Element) with
     Ghost => Proof_Only, Global => null,
     Post  => Same (Comb_F (X, F."+" (A, A2), F."+" (S, S2), F."+" (D, D2)),
                    F."+" (Comb_F (X, A, S, D), Comb_F (X, A2, S2, D2)));

   procedure Lemma_Comb_Pair_F (X, Q0, Q1, W0, W1 : Element) with
     Ghost => Proof_Only, Global => null,
     Post  => Same (F."*" (F."+" (Q0, F."*" (X, F."-" (Q1, Q0))),
                           F."+" (W0, F."*" (X, F."-" (W1, W0)))),
                    Comb_F (X, F."*" (Q0, W0), F."*" (Q1, W1),
                            F."*" (F."-" (Q1, Q0), F."-" (W1, W0))));

   --  p (1) from the claim of the round (ADR 0075): (p0 + y) - p0 = y.
   procedure Lemma_Cancel_L_F (P, Y : Element) with
     Ghost => Proof_Only, Global => null,
     Post  => Same (F."-" (F."+" (P, Y), P), Y);

   --  The identities of the bound quad of the prover (ADR 0071), on
   --  the operations of the field.
   procedure Lemma_Split_Zero_F (F0, F1 : Element) with
     Ghost => Proof_Only, Global => null,
     Post  => Same (F."+" (F."*" (F0, Zero), F."*" (F1, Zero)),
                    Zero);

   procedure Lemma_Split_L_F (F0, F1, V0, V1, Y : Element) with
     Ghost => Proof_Only, Global => null,
     Post  => Same (F."+" (F."*" (F0, F."+" (V0, Y)), F."*" (F1, V1)),
                    F."+" (F."+" (F."*" (F0, V0), F."*" (F1, V1)), F."*" (F0,
                                                                          Y)));

   procedure Lemma_Split_R_F (F0, F1, V0, V1, Y : Element) with
     Ghost => Proof_Only, Global => null,
     Post  => Same (F."+" (F."*" (F0, V0), F."*" (F1, F."+" (V1, Y))),
                    F."+" (F."+" (F."*" (F0, V0), F."*" (F1, V1)), F."*" (F1,
                                                                          Y)));

   procedure Lemma_Split_LR_F (F0, F1, V0, V1, Y0, Y1 : Element) with
     Ghost => Proof_Only, Global => null,
     Post  => Same (F."+" (F."*" (F0, F."+" (V0, Y0)), F."*" (F1, F."+" (V1,
                                                                         Y1))),
                    F."+" (F."+" (F."*" (F0, V0), F."*" (F1, V1)),
                           F."+" (F."*" (F0, Y0), F."*" (F1, Y1))));

   procedure Lemma_Corner_Even_F (K, C : Element) with
     Ghost => Proof_Only, Global => null,
     Post  => Same (F."-" (K, F."*" (K, C)),
                    F."*" (F."-" (One, C), K));

   procedure Lemma_Corner_Odd_F (K, C : Element) with
     Ghost => Proof_Only, Global => null,
     Post  => Same (F."*" (K, C),
                    F."*" (C, K));

   procedure Lemma_Corner_Two_F (K0, K1, C : Element) with
     Ghost => Proof_Only, Global => null,
     Post  => Same (F."+" (K0, F."*" (F."-" (K1, K0), C)),
                    F."+" (F."*" (F."-" (One, C), K0), F."*" (C, K1)));

   procedure Lemma_Move_L_F (K, P0, Fc, P1 : Element) with
     Ghost => Proof_Only, Global => null,
     Post  => Same (F."*" (F."*" (K, F."*" (P0, Fc)), P1),
                    F."*" (Fc, F."*" (F."*" (K, P0), P1)));

   procedure Lemma_Move_R_F (K, P0, P1, Fc : Element) with
     Ghost => Proof_Only, Global => null,
     Post  => Same (F."*" (F."*" (K, P0), F."*" (P1, Fc)),
                    F."*" (Fc, F."*" (F."*" (K, P0), P1)));

   procedure Lemma_One_Mul_F (B : Element) with
     Ghost => Proof_Only, Global => null,
     Post  => Same (F."*" (One, B),
                    B);

   procedure Lemma_One_Twice_F (K : Element) with
     Ghost => Proof_Only, Global => null,
     Post  => Same (F."*" (F."*" (K, One), One),
                    K);

   procedure Lemma_Zero_Mul_Twice_F (B, X : Element) with
     Ghost => Proof_Only, Global => null,
     Post  => Same (F."*" (F."*" (B, Zero), X),
                    Zero);

   procedure Lemma_Assoc_Add_F (S, R, K : Element) with
     Ghost => Proof_Only, Global => null,
     Post  => Same (F."+" (F."+" (S, R), K),
                    F."+" (S, F."+" (R, K)));

   procedure Lemma_Zero_Add_Once_F (K : Element) with
     Ghost => Proof_Only, Global => null,
     Post  => Same (F."+" (Zero, K),
                    K);

   procedure Lemma_Add_Zero_Once_F (S : Element) with
     Ghost => Proof_Only, Global => null,
     Post  => Same (F."+" (S, Zero),
                    S);

   procedure Lemma_Mul_One_Once_F (P : Element) with
     Ghost => Proof_Only, Global => null,
     Post  => Same (F."*" (P, One),
                    P);

   procedure Lemma_Assoc_Mul_F (P, Fc, B : Element) with
     Ghost => Proof_Only, Global => null,
     Post  => Same (F."*" (F."*" (P, Fc), B),
                    F."*" (P, F."*" (Fc, B)));

   procedure Lemma_Zero_Mul_R_F (X : Element) with
     Ghost => Proof_Only, Global => null,
     Post  => Same (F."*" (X, Zero),
                    Zero);

   --  The corners of Bind_H, from the operations of the field to the
   --  wrappers (ADR 0071).

   procedure Lemma_Corner_Two_W (K0, K1, C : Element) with
     Ghost => Proof_Only, Global => null,
     Post  => Same (F."+" (K0, F."*" (F."-" (K1, K0), C)),
                    (One - C) * K0 + C * K1);

   procedure Lemma_Corner_Even_W (K, C : Element) with
     Ghost => Proof_Only, Global => null,
     Post  => Same (F."-" (K, F."*" (K, C)), (One - C) * K);

   procedure Lemma_Corner_Odd_W (K, C : Element) with
     Ghost => Proof_Only, Global => null,
     Post  => Same (F."*" (K, C), C * K);

   procedure Lemma_Add_W (A, B : Element) with
     Ghost => Proof_Only, Global => null,
     Post  => Same (F."+" (A, B), A + B);

   procedure Lemma_Mul_W (A, B : Element) with
     Ghost => Proof_Only, Global => null,
     Post  => Same (F."*" (A, B), A * B);

   --  Arrays of elements are indexed from 0; the index subtype stops
   --  one short of Natural'Last so that 'Length always fits Natural.
   subtype Index is Natural range 0 .. Natural'Last - 1;

   type Element_Array is array (Index range <>) of Element;

   --  Bounds. Max_Logw is MAX_LOGW of the reference (Section 6.6): at
   --  most 40 binding challenges per layer. Max_Wires, Max_Layers and
   --  Max_Terms bound the circuits this unit accepts so that wire
   --  offsets and term positions fit in Natural:
   --  (Max_Layers + 1) * Max_Wires < 2^31.
   Max_Logw   : constant := 40;
   Max_Wires  : constant := 2 ** 24;
   Max_Layers : constant := 64;
   Max_Terms  : constant := 2 ** 28;

   --  Largest number of challenges Bindeq expands (2^24 elements).
   Max_Bindeq_Log : constant := 24;

   subtype Logw_Type   is Natural range 0 .. Max_Logw;
   subtype Wire_Count  is Natural range 0 .. Max_Wires;
   subtype Wire_Index  is Natural range 0 .. Max_Wires - 1;
   subtype Layer_Last  is Natural range 0 .. Max_Layers - 1;
   subtype Term_Count  is Natural range 0 .. Max_Terms;
   subtype Term_Index  is Positive range 1 .. Max_Terms + 1;

   --  Bit B of X ((x_int >> b) & 1 in the reference). X is a wire index
   --  below 2^31, so bits 31 and above are 0. Deliberately opaque to the
   --  provers (a function with a body, no postcondition): Eq and its
   --  reference Eq_Ref call the same function, so their equality is a
   --  matter of congruence, and no bit-vector reasoning enters any
   --  proof. That this function reads bit B is a tested property.
   function Bit_Of (X : Natural; B : Natural) return Boolean with
     Global => null, Pre => B <= Max_Logw;

   --  2^N as a mathematical integer, for the sizes of Bindeq (ghost;
   --  the same pattern as Weight in P256_Field, ADR 0014).
   function Pow2 (N : Natural) return Big_Integer is
     (if N = 0 then To_Big_Integer (1) else 2 * Pow2 (N - 1))
   with Ghost, Global => null,
        Pre  => N <= Max_Bindeq_Log,
        Post => Pow2'Result >= 1,
        Subprogram_Variant => (Decreases => N);

   --  Element I of A under the zero-padding convention of Section 6.1
   --  (vector_ref in the reference).
   function Pad (A : Element_Array; I : Natural) return Element is
     (if I < A'Length then A (I) else Zero)
   with Global => null, Pre => A'First = 0;

   -------------------------------------------------------------------
   --  Section 6.2: eq and eq2.
   -------------------------------------------------------------------

   --  Reference for eq: the product over bits 0 .. N - 1 of X, from
   --  One, of R (b) when the bit is set and One - R (b) otherwise.
   function Eq_Ref (R : Element_Array; X : Natural; N : Natural)
                    return Element is
     (if N = 0 then One
      elsif Bit_Of (X, N - 1) then Eq_Ref (R, X, N - 1) * R (N - 1)
      else Eq_Ref (R, X, N - 1) * (One - R (N - 1)))
   with Ghost, Global => null,
        Pre => R'First = 0 and then N <= R'Length and then N <= Max_Logw,
        Subprogram_Variant => (Decreases => N);

   function Eq (R : Element_Array; X : Natural; N : Natural)
                return Element
   with Global => null,
        Pre  => R'First = 0 and then N <= R'Length and then N <= Max_Logw,
        Post => Same (Eq'Result, Eq_Ref (R, X, N));

   --  eq2 (x, logn, g0, g1, alpha) = eq (g0, x) + alpha * eq (g1, x).
   function Eq2 (X : Natural; N : Natural; G0, G1 : Element_Array;
                 Alpha : Element) return Element is
     (Eq (G0, X, N) + Alpha * Eq (G1, X, N))
   with Global => null,
        Pre => G0'First = 0 and then G1'First = 0
          and then N <= G0'Length and then N <= G1'Length
          and then N <= Max_Logw;

   -------------------------------------------------------------------
   --  Section 6.2: bindeq. Bindeq_Ref (C, K, I) is element I of
   --  bindeq (C (K .. C'Last)), read off the recursive definition:
   --  b (2 i) = (1 - c0) a (i), b (2 i + 1) = c0 a (i).
   -------------------------------------------------------------------

   function Bindeq_Ref (C : Element_Array; K : Natural; I : Natural)
                        return Element is
     (if K = C'Length then One
      elsif I mod 2 = 0 then (One - C (K)) * Bindeq_Ref (C, K + 1, I / 2)
      else C (K) * Bindeq_Ref (C, K + 1, I / 2))
   with Ghost, Global => null,
        Pre => C'First = 0 and then C'Length <= Max_Bindeq_Log
          and then K <= C'Length,
        Subprogram_Variant => (Increases => K);

   procedure Bindeq (C : Element_Array; B : out Element_Array) with
     Global => null,
     Pre  => C'First = 0 and then C'Length <= Max_Bindeq_Log
       and then B'First = 0
       and then To_Big_Integer (B'Length) = Pow2 (C'Length),
     Post => (for all I in B'Range => Same (B (I), Bindeq_Ref (C, 0, I)));

   -------------------------------------------------------------------
   --  Section 6.1: bind across the first dimension, with zero padding.
   -------------------------------------------------------------------

   procedure Bind (A : Element_Array; X : Element; B : out Element_Array)
   with
     Global => null,
     Pre  => A'First = 0 and then A'Length <= Max_Wires
       and then B'First = 0 and then B'Length = (A'Length + 1) / 2,
     Post => (for all I in B'Range =>
                Same (B (I),
                      (One - X) * Pad (A, 2 * I) + X * Pad (A, 2 * I + 1)));

   --  Bind in place (dense::bind of the reference, ADR 0080):
   --  entry I of the first (N + 1) / 2 from entries 2 I and 2 I + 1 of
   --  the first N of the array as it came, the entries from N on
   --  untouched; N halves. The same reference as Bind, on A'Old. The
   --  prover binds each hand's vector where it is, one of them the
   --  wires of the layer, instead of writing a second vector.
   procedure Bind_In_Place
     (A : in out Element_Array; N : in out Natural; X : Element)
   with
     Global => null,
     Pre  => A'First = 0 and then N <= A'Length and then N <= Max_Wires,
     Post => N = (N'Old + 1) / 2
       and then (for all I in 0 .. N - 1 =>
                   Same (A (I),
                         (One - X) * Pad (A'Old (0 .. N'Old - 1), 2 * I)
                         + X * Pad (A'Old (0 .. N'Old - 1), 2 * I + 1)))
       and then (for all K in N'Old .. A'Last => Same (A (K), A'Old (K)));

   -------------------------------------------------------------------
   --  Section 6.4: the Lagrange basis on the points 0, 1, P2.
   -------------------------------------------------------------------

   type Basis is array (0 .. 2) of Element;

   function Lagrange_Basis (R : Element) return Basis is
     [0 => ((R - One) * (R - P2)) * L0_Den_Inv,
      1 => (R * (R - P2)) * L1_Den_Inv,
      2 => (R * (R - One)) * L2_Den_Inv]
   with Global => null;

   -------------------------------------------------------------------
   --  Section 6.3: circuits as data (ADR 0011). A term (g, h0, h1, k)
   --  with k /= Zero is Q [g, h1, h0] = k; with k = Zero it is a Z
   --  assertion, w (h1) * w (h0) = 0 (Section 6.3.3).
   -------------------------------------------------------------------

   type Term is record
      K      : Element;
      G      : Wire_Index;
      H0, H1 : Wire_Index;
   end record;

   type Term_Array is array (Term_Index range <>) of Term;

   --  Every term of T names an output wire below NV and input wires
   --  below NW.
   function Fits (T : Term_Array; NV, NW : Natural) return Boolean is
     (for all I in T'Range =>
        T (I).G < NV and then T (I).H0 < NW and then T (I).H1 < NW)
   with Global => null;

   --  Every input wire read by T, at offset Base in a buffer of length
   --  W_Len, lies inside the buffer.
   function In_Window (T : Term_Array; W_Len, Base : Natural)
                       return Boolean is
     (Base <= W_Len
      and then (for all I in T'Range =>
                  T (I).H0 < W_Len - Base and then T (I).H1 < W_Len - Base))
   with Global => null;

   --  A layer owns Terms (First .. Last) of the circuit's term list,
   --  reads NW_In input wires and binds them in Logw rounds.
   type Layer is record
      Logw  : Logw_Type;
      NW_In : Wire_Count;
      First : Term_Index;
      Last  : Term_Count;
   end record;

   type Layer_Array is array (Natural range <>) of Layer;

   --  Layers 0 .. Last_Layer (NL = Last_Layer + 1 of them) and NT
   --  terms in one flat list; layer 0 produces the outputs, the last
   --  layer reads the inputs. Raw_Circuit is the representation;
   --  Circuit, below, is the subtype that carries the well-formedness
   --  predicate (a predicate cannot sit on the record itself when its
   --  function takes the record as argument).
   type Raw_Circuit (Last_Layer : Layer_Last; NT : Term_Count) is record
      Noutput : Wire_Count;
      Ninput  : Wire_Count;
      Npublic : Wire_Count;
      Layers  : Layer_Array (0 .. Last_Layer);
      Terms   : Term_Array (1 .. NT);
   end record;

   --  Number of output wires of layer J (ADR 0022).
   function NW_Out (C : Raw_Circuit; J : Natural) return Wire_Count is
     (if J = 0 then C.Noutput else C.Layers (J - 1).NW_In)
   with Global => null, Pre => J <= C.Last_Layer;

   --  Well-formedness (ADR 0011, ADR 0022): the layers partition the
   --  term list in order; every term names wires in range; a layer's
   --  input wires fit in Logw bits; the last layer reads the inputs.
   function Well_Formed (C : Raw_Circuit) return Boolean is
     (C.Npublic <= C.Ninput
      and then C.Layers (0).First = 1
      and then C.Layers (C.Last_Layer).Last = C.NT
      and then (for all J in 1 .. C.Last_Layer =>
                  C.Layers (J).First = C.Layers (J - 1).Last + 1)
      and then (for all J in 0 .. C.Last_Layer =>
                  C.Layers (J).Last + 1 >= C.Layers (J).First
                  and then C.Layers (J).Last <= C.NT)
      and then (for all J in 0 .. C.Last_Layer =>
                  Unsigned_64 (C.Layers (J).NW_In)
                    <= Shift_Left (1, C.Layers (J).Logw))
      and then C.Layers (C.Last_Layer).NW_In = C.Ninput
      and then (for all J in 0 .. C.Last_Layer =>
                  Fits (C.Terms (C.Layers (J).First .. C.Layers (J).Last),
                        (if J = 0 then C.Noutput
                         else C.Layers (J - 1).NW_In),
                        C.Layers (J).NW_In)))
   with Global => null;

   subtype Circuit is Raw_Circuit
     with Dynamic_Predicate => Well_Formed (Circuit);

   --  The shape of a circuit: the circuit without its terms (ADR
   --  0080). The sizes of the proof, the challenges, the
   --  pads and the wires depend on the shape alone, so the units that
   --  need sizes only take it, and the packed form (Packed_Circuits)
   --  gives its shape without expanding a term. Shape_Ok is what
   --  Well_Formed says of the shape: every conjunct that names no term.
   type Raw_Shape (Last_Layer : Layer_Last; NT : Term_Count) is record
      Noutput : Wire_Count;
      Ninput  : Wire_Count;
      Npublic : Wire_Count;
      Layers  : Layer_Array (0 .. Last_Layer);
   end record;

   function Shape_Ok (S : Raw_Shape) return Boolean is
     (S.Npublic <= S.Ninput
      and then S.Layers (0).First = 1
      and then S.Layers (S.Last_Layer).Last = S.NT
      and then (for all J in 1 .. S.Last_Layer =>
                  S.Layers (J).First = S.Layers (J - 1).Last + 1)
      and then (for all J in 0 .. S.Last_Layer =>
                  S.Layers (J).Last + 1 >= S.Layers (J).First
                  and then S.Layers (J).Last <= S.NT)
      and then (for all J in 0 .. S.Last_Layer =>
                  Unsigned_64 (S.Layers (J).NW_In)
                    <= Shift_Left (1, S.Layers (J).Logw))
      and then S.Layers (S.Last_Layer).NW_In = S.Ninput)
   with Global => null;

   subtype Shape is Raw_Shape
     with Dynamic_Predicate => Shape_Ok (Shape);

   --  The shape of a circuit: its header and its layer table.
   function Shape_Of (C : Raw_Circuit) return Raw_Shape is
     ((Last_Layer => C.Last_Layer,
       NT         => C.NT,
       Noutput    => C.Noutput,
       Ninput     => C.Ninput,
       Npublic    => C.Npublic,
       Layers     => C.Layers))
   with Global => null;

   --  A well-formed circuit has a shape that satisfies Shape_Ok: the
   --  conjuncts of Shape_Ok are conjuncts of Well_Formed.
   procedure Lemma_Shape_Of (C : Raw_Circuit) with
     Ghost  => Proof_Only,
     Global => null,
     Pre    => Well_Formed (C),
     Post   => Shape_Ok (Shape_Of (C));

   --  The terms of layer J.
   function Layer_Terms (C : Circuit; J : Natural) return Term_Array is
     (C.Terms (C.Layers (J).First .. C.Layers (J).Last))
   with Global => null, Pre => J <= C.Last_Layer;

   -------------------------------------------------------------------
   --  Section 6.3.2 and 6.3.3: evaluation of one layer.
   --
   --  W is a buffer and Base an offset into it: the layer's input wire
   --  h is W (Base + h). Eval_Circuit keeps every layer in one buffer
   --  and passes the offset of the next layer; a plain call uses
   --  Base = 0.
   -------------------------------------------------------------------

   --  Element I of W, Zero beyond its end; the references below and the
   --  postcondition of Eval_Circuit are total in the index so that they
   --  need no bounds (the precondition on Wires'Length makes every index
   --  they use fall inside the buffer).
   function W_At (W : Element_Array; I : Natural) return Element is
     (if I < W'Length then W (I) else Zero)
   with Ghost, Global => null, Pre => W'First = 0;

   --  Accumulated value of output wire G after the first N terms: for
   --  each term with g = G and k /= Zero, k * w (h1) * w (h0) is added,
   --  in that association (eval_quad in the reference).
   function Acc_Ref (W : Element_Array; Base : Natural; T : Term_Array;
                     N : Natural; G : Natural) return Element is
     (if N = 0 then Zero
      elsif T (T'First + N - 1).G = G and then T (T'First + N - 1).K /= Zero
      then Acc_Ref (W, Base, T, N - 1, G)
             + ((T (T'First + N - 1).K
                   * W_At (W, Base + T (T'First + N - 1).H1))
                * W_At (W, Base + T (T'First + N - 1).H0))
      else Acc_Ref (W, Base, T, N - 1, G))
   with Ghost, Global => null,
        Annotate => (GNATprove, Hide_Info, "Expression_Function_Body"),
        Pre => W'First = 0 and then N <= T'Length
          and then Base <= Natural'Last - Max_Wires,
        Subprogram_Variant => (Decreases => N);

   --  Every Z assertion among the first N terms holds: for each term
   --  with k = Zero, w (h1) * w (h0) = Zero.
   function Z_Ref (W : Element_Array; Base : Natural; T : Term_Array;
                   N : Natural) return Boolean is
     (N = 0
      or else (Z_Ref (W, Base, T, N - 1)
               and then (T (T'First + N - 1).K /= Zero
                         or else W_At (W, Base + T (T'First + N - 1).H1)
                                   * W_At (W, Base + T (T'First + N - 1).H0)
                                 = Zero)))
   with Ghost, Global => null,
        Annotate => (GNATprove, Hide_Info, "Expression_Function_Body"),
        Pre => W'First = 0 and then N <= T'Length
          and then Base <= Natural'Last - Max_Wires,
        Subprogram_Variant => (Decreases => N);

   procedure Eval_Quad (W : Element_Array; Base : Natural; T : Term_Array;
                        V : out Element_Array; OK : out Boolean)
   with
     Global => null,
     Pre  => W'First = 0 and then V'First = 0
       and then W'Length <= Natural'Last - Max_Wires
       and then In_Window (T, W'Length, Base)
       and then (for all I in T'Range => T (I).G < V'Length),
     Post => OK = Z_Ref (W, Base, T, T'Length)
       and then (for all G in V'Range =>
                   Same (V (G), Acc_Ref (W, Base, T, T'Length, G)));

   -------------------------------------------------------------------
   --  Section 6.3: evaluation of the whole circuit into one buffer.
   --
   --  Segment J of the buffer holds V [J], the wires computed by layer
   --  J (segment NL is the input W): Seg_Size (S, J) elements from
   --  offset Off (S, J), S the shape of the circuit. Total_Wires (S) is
   --  the buffer length.
   -------------------------------------------------------------------

   function Seg_Size (S : Shape; J : Natural) return Wire_Count is
     (if J = 0 then S.Noutput else S.Layers (J - 1).NW_In)
   with Global => null, Pre => J <= S.Last_Layer + 1;

   function Off (S : Shape; J : Natural) return Natural is
     (if J = 0 then 0 else Off (S, J - 1) + Seg_Size (S, J - 1))
   with Global => null,
        Annotate => (GNATprove, Hide_Info, "Expression_Function_Body"),
        Pre  => J <= S.Last_Layer + 2,
        Post => Off'Result <= J * Max_Wires,
        Subprogram_Variant => (Decreases => J);

   function Total_Wires (S : Shape) return Natural is
     (Off (S, S.Last_Layer + 2))
   with Global => null;

   -------------------------------------------------------------------
   --  The wires one segment per layer (ADR 0080). The prover
   --  holds segment J in its own heap array of Seg_Size (S, J) elements
   --  and frees it once the layer that reads it is proved, as upstream's
   --  prove_core takes and drops each layer's vector
   --  (rust/runtime/sumcheck/src/prover.rs at d5e6be7). Segs_Null is
   --  the array as Allocate_Segs leaves it, Segs_Shape the array with
   --  every segment at its size. Layer_Holds_Seg and Layer_Z_Seg below
   --  are Layer_Holds and Layer_Z with the segments in place of the
   --  buffer and its offsets: the same references, read at base 0.
   -------------------------------------------------------------------

   type Seg_Access is access Element_Array;
   type Seg_Array is array (Natural range <>) of Seg_Access;
   type Seg_Array_Access is access Seg_Array;

   function Segs_Null (Wr : Seg_Array) return Boolean is
     (for all J in Wr'Range => Wr (J) = null)
   with Global => null;

   function Segs_Shape (Wr : Seg_Array; S : Shape) return Boolean is
     (Wr'First = 0 and then Wr'Last = S.Last_Layer + 1
      and then (for all J in Wr'Range =>
                  Wr (J) /= null and then Wr (J)'First = 0
                  and then Wr (J)'Length = Seg_Size (S, J)))
   with Global => null;

   --  The segments from J on allocated at their size, the ones below J
   --  null: the state of the prover's array once the layers before J - 1
   --  are proved and their segments freed (Segs_Shape is Segs_From at 0).
   function Segs_From (Wr : Seg_Array; S : Shape; J : Natural)
                       return Boolean is
     (Wr'First = 0 and then Wr'Last = S.Last_Layer + 1
      and then (for all K in Wr'Range =>
                  (if K < J then Wr (K) = null
                   else Wr (K) /= null and then Wr (K)'First = 0
                        and then Wr (K)'Length = Seg_Size (S, K))))
   with Global => null;

   --  The array of Last_Layer + 2 segments, every one null.
   procedure Allocate_Segs (S : Shape; Wr : out Seg_Array_Access) with
     Global => null,
     Post   => Wr /= null and then Wr'First = 0
               and then Wr'Last = S.Last_Layer + 1
               and then Segs_Null (Wr.all);

   --  Frees every segment still allocated, then the array.
   procedure Release_Segs (Wr : in out Seg_Array_Access) with
     Global => null,
     Post   => Wr = null;

   --  Segment J equals the quad sum of segment J + 1 (Section 6.3.2).
   function Layer_Holds (C : Circuit; Wires : Element_Array; J : Natural)
                         return Boolean is
     (for all G in 0 .. Seg_Size (Shape_Of (C), J) - 1 =>
        Same (W_At (Wires, Off (Shape_Of (C), J) + G),
              Acc_Ref (Wires, Off (Shape_Of (C), J + 1), Layer_Terms (C, J),
                       Layer_Terms (C, J)'Length, G)))
   with Ghost, Global => null,
        Annotate => (GNATprove, Hide_Info, "Expression_Function_Body"),
        Pre => Wires'First = 0 and then J <= C.Last_Layer;

   --  The Z assertions of layer J hold on segment J + 1 (Section 6.3.3).
   function Layer_Z (C : Circuit; Wires : Element_Array; J : Natural)
                     return Boolean is
     (Z_Ref (Wires, Off (Shape_Of (C), J + 1), Layer_Terms (C, J),
             Layer_Terms (C, J)'Length))
   with Ghost, Global => null,
        Pre => Wires'First = 0 and then J <= C.Last_Layer;

   --  Layer_Holds on the segments: Out_Seg, the wires computed by layer
   --  J, is the quad sum of In_Seg, the wires layer J reads, the
   --  references at base 0 (Section 6.3.2). Hidden as Layer_Holds is;
   --  Lemma_Layer_Seg_Intro introduces it from the values.
   function Layer_Holds_Seg
     (C : Circuit; Out_Seg, In_Seg : Element_Array; J : Natural)
      return Boolean is
     (for all G in 0 .. Seg_Size (Shape_Of (C), J) - 1 =>
        Same (Out_Seg (G),
              Acc_Ref (In_Seg, 0, Layer_Terms (C, J),
                       Layer_Terms (C, J)'Length, G)))
   with Ghost, Global => null,
        Annotate => (GNATprove, Hide_Info, "Expression_Function_Body"),
        Pre => Out_Seg'First = 0 and then In_Seg'First = 0
               and then J <= C.Last_Layer
               and then Out_Seg'Length = Seg_Size (Shape_Of (C), J);

   --  Layer_Z on the segment layer J reads (Section 6.3.3). Hidden as
   --  well: quantified over the layers in a loop invariant, its body
   --  (the slice of the layer inside Z_Ref) is more than the provers
   --  carry across an iteration; Lemma_Layer_Z_Seg_Eq opens it where
   --  the status of one layer is established.
   function Layer_Z_Seg (C : Circuit; In_Seg : Element_Array; J : Natural)
                         return Boolean is
     (Z_Ref (In_Seg, 0, Layer_Terms (C, J), Layer_Terms (C, J)'Length))
   with Ghost, Global => null,
        Annotate => (GNATprove, Hide_Info, "Expression_Function_Body"),
        Pre => In_Seg'First = 0 and then J <= C.Last_Layer;

   procedure Lemma_Layer_Z_Seg_Eq
     (C : Circuit; In_Seg : Element_Array; J : Natural)
   with
     Ghost, Global => null,
     Pre  => In_Seg'First = 0 and then J <= C.Last_Layer,
     Post => Layer_Z_Seg (C, In_Seg, J)
             = Z_Ref (In_Seg, 0, Layer_Terms (C, J),
                      Layer_Terms (C, J)'Length);

   procedure Lemma_Layer_Seg_Intro
     (C : Circuit; Out_Seg, In_Seg : Element_Array; J : Natural)
   with
     Ghost, Global => null,
     Pre  => Out_Seg'First = 0 and then In_Seg'First = 0
             and then J <= C.Last_Layer
             and then Out_Seg'Length = Seg_Size (Shape_Of (C), J)
             and then (for all G in Out_Seg'Range =>
                         Same (Out_Seg (G),
                               Acc_Ref (In_Seg, 0, Layer_Terms (C, J),
                                        Layer_Terms (C, J)'Length, G))),
     Post => Layer_Holds_Seg (C, Out_Seg, In_Seg, J);

   procedure Eval_Circuit (C : Circuit; W : Element_Array;
                           Wires : in out Element_Array; OK : out Boolean)
   with
     Global => null,
     Pre  => W'First = 0 and then W'Length = C.Ninput
       and then Wires'First = 0
       and then Wires'Length = Total_Wires (Shape_Of (C)),
     Post => (for all I in 0 .. C.Ninput - 1 =>
                Same (W_At (Wires, Off (Shape_Of (C), C.Last_Layer + 1) + I),
                      W (I)))
       and then (for all J in 0 .. C.Last_Layer => Layer_Holds (C, Wires, J))
       and then OK = ((for all J in 0 .. C.Last_Layer => Layer_Z (C, Wires, J))
                      and then (for all G in 0 .. C.Noutput - 1 =>
                                  W_At (Wires, G) = Zero));

   --  The lemmas of the proof of Eval_Circuit, for the evaluation of
   --  the packed circuit as well (Packed_Eval): the offsets of the
   --  segments, the frame of a layer under a change of another segment,
   --  and the introduction of Layer_Holds from the values of a segment.

   --  Off is non-decreasing in the segment index.
   procedure Lemma_Off_Mono (S : Shape; I, J : Natural) with
     Ghost, Global => null,
     Pre  => I <= J and then J <= S.Last_Layer + 2,
     Post => Off (S, I) <= Off (S, J),
     Subprogram_Variant => (Decreases => J);

   --  One step of the definition of Off, for the callers that do not see
   --  its body.
   procedure Lemma_Off_Step (S : Shape; J : Natural) with
     Ghost, Global => null,
     Pre  => J <= S.Last_Layer + 1,
     Post => Off (S, J + 1) = Off (S, J) + Seg_Size (S, J);

   --  Two buffers of the same length that agree from the offset of
   --  segment From + 1 on: a layer J above From that holds in B1 holds
   --  in B2, and its Z status is the same in both.
   procedure Lemma_Layer_Frame (C : Circuit; B1, B2 : Element_Array;
                                J, From : Natural)
   with
     Ghost, Global => null,
     Pre  => B1'First = 0 and then B2'First = 0
       and then B1'Length = B2'Length
       and then From < J and then J <= C.Last_Layer
       and then (for all K in Off (Shape_Of (C), From + 1) .. B1'Last =>
                   Same (B1 (K), B2 (K)))
       and then Layer_Holds (C, B1, J),
     Post => Layer_Holds (C, B2, J)
       and then Layer_Z (C, B1, J) = Layer_Z (C, B2, J);

   --  Same agreement: the references of layer From (which read segment
   --  From + 1 only) are the same in both buffers.
   procedure Lemma_From_Frame (C : Circuit; B1, B2 : Element_Array;
                               From : Natural)
   with
     Ghost, Global => null,
     Pre  => B1'First = 0 and then B2'First = 0
       and then B1'Length = B2'Length
       and then From <= C.Last_Layer
       and then (for all K in Off (Shape_Of (C), From + 1) .. B1'Last =>
                   Same (B1 (K), B2 (K))),
     Post => (for all G in 0 .. Seg_Size (Shape_Of (C), From) - 1 =>
                Same (Acc_Ref (B1, Off (Shape_Of (C), From + 1),
                               Layer_Terms (C, From),
                               Layer_Terms (C, From)'Length, G),
                      Acc_Ref (B2, Off (Shape_Of (C), From + 1),
                               Layer_Terms (C, From),
                               Layer_Terms (C, From)'Length, G)))
       and then Layer_Z (C, B1, From) = Layer_Z (C, B2, From);

   --  Segment J of Wires holds V, and V is the quad sum of segment J + 1
   --  of Wires: then layer J holds in Wires.
   procedure Lemma_Layer_Intro (C : Circuit; Wires : Element_Array;
                                J : Natural; V : Element_Array)
   with
     Ghost, Global => null,
     Pre  => Wires'First = 0 and then J <= C.Last_Layer
       and then V'First = 0 and then V'Length = Seg_Size (Shape_Of (C), J)
       and then Off (Shape_Of (C), J) + Seg_Size (Shape_Of (C), J)
                <= Wires'Length
       and then (for all G in V'Range =>
                   Same (Wires (Off (Shape_Of (C), J) + G), V (G)))
       and then (for all G in V'Range =>
                   Same (V (G),
                         Acc_Ref (Wires, Off (Shape_Of (C), J + 1),
                                  Layer_Terms (C, J),
                                  Layer_Terms (C, J)'Length, G))),
     Post => Layer_Holds (C, Wires, J);

   -------------------------------------------------------------------
   --  bind_g and eval_bound_quad of the reference (sumcheck/common.rs):
   --  binding the output index of every term with the two claim
   --  challenge vectors, and the fully bound quad.
   -------------------------------------------------------------------

   --  The coefficient of a term once g is bound: beta * eq2 (g) for a
   --  Z term, k * eq2 (g) otherwise.
   function Bound_K (Tm : Term; Logv : Natural; G0, G1 : Element_Array;
                     Alpha, Beta : Element) return Element is
     (if Tm.K = Zero then Beta * Eq2 (Tm.G, Logv, G0, G1, Alpha)
      else Tm.K * Eq2 (Tm.G, Logv, G0, G1, Alpha))
   with Global => null,
        Pre => G0'First = 0 and then G1'First = 0
          and then Logv <= G0'Length and then Logv <= G1'Length
          and then Logv <= Max_Logw;

   procedure Bind_G (T : in out Term_Array; Logv : Natural;
                     G0, G1 : Element_Array; Alpha, Beta : Element)
   with
     Global => null,
     Pre  => G0'First = 0 and then G1'First = 0
       and then Logv <= G0'Length and then Logv <= G1'Length
       and then Logv <= Max_Logw,
     Post => (for all I in T'Range =>
                Same (T (I).K, Bound_K (T'Old (I), Logv, G0, G1, Alpha, Beta))
                and then T (I).G = 0
                and then T (I).H0 = T'Old (I).H0
                and then T (I).H1 = T'Old (I).H1);

   --  Sum over the first N terms of
   --  bound_k * eq (HC0, h0, Logw) * eq (HC1, h1, Logw), in that order.
   function EBQ_Ref (T : Term_Array; N : Natural; Logv : Natural;
                     G0, G1 : Element_Array; HC0, HC1 : Element_Array;
                     Logw : Natural; Alpha, Beta : Element) return Element
   is
     (if N = 0 then Zero
      else EBQ_Ref (T, N - 1, Logv, G0, G1, HC0, HC1, Logw, Alpha, Beta)
             + ((Bound_K (T (T'First + N - 1), Logv, G0, G1, Alpha, Beta)
                   * Eq (HC0, T (T'First + N - 1).H0, Logw))
                * Eq (HC1, T (T'First + N - 1).H1, Logw)))
   with Ghost, Global => null,
        Pre => N <= T'Length
          and then G0'First = 0 and then G1'First = 0
          and then Logv <= G0'Length and then Logv <= G1'Length
          and then Logv <= Max_Logw
          and then HC0'First = 0 and then HC1'First = 0
          and then Logw <= HC0'Length and then Logw <= HC1'Length
          and then Logw <= Max_Logw,
        Subprogram_Variant => (Decreases => N);

   -------------------------------------------------------------------
   --  The bound quad by tables (ADR 0063). The value of eq at X on
   --  the first L challenges of C, read from bindeq of Section 6.2
   --  (Zero beyond the table), and eq2 the same way.
   -------------------------------------------------------------------

   --  2^L, the length of a bindeq table, computed by doubling (the
   --  provers do not bound 2**L for a variable L); as Pow2 states it.
   function Table_Len (L : Natural) return Positive with
     Global => null,
     Pre    => L <= Max_Bindeq_Log,
     Post   => To_Big_Integer (Table_Len'Result) = Pow2 (L)
               and then Table_Len'Result <= 2**Max_Bindeq_Log;

   function Beq (C : Element_Array; L : Natural; X : Natural) return Element
   is
     (if X < Table_Len (L) then Bindeq_Ref (C (0 .. L - 1), 0, X) else Zero)
   with Ghost => Proof_Only, Global => null,
        Pre => C'First = 0 and then L <= C'Length
               and then L <= Max_Bindeq_Log;

   function Beq2 (X : Natural; L : Natural; G0, G1 : Element_Array;
                  Alpha : Element) return Element
   is
     (if X < Table_Len (L)
      then Bindeq_Ref (G0 (0 .. L - 1), 0, X)
           + Alpha * Bindeq_Ref (G1 (0 .. L - 1), 0, X)
      else Zero)
   with Ghost => Proof_Only, Global => null,
        Pre => G0'First = 0 and then G1'First = 0
               and then L <= G0'Length and then L <= G1'Length
               and then L <= Max_Bindeq_Log;

   --  The eq2 table: E (X) = bindeq (G0) (X) + alpha bindeq (G1) (X) for
   --  every X below 2^L, built on the heap.
   procedure Eq2_Table
     (L      : Natural;
      G0, G1 : Element_Array;
      Alpha  : Element;
      E      : out Element_Array)
   with
     Global => null,
     Pre  => G0'First = 0 and then G1'First = 0
       and then L <= G0'Length and then L <= G1'Length
       and then L <= Max_Bindeq_Log
       and then E'First = 0 and then E'Last = Table_Len (L) - 1,
     Post => (Proof_Only =>
                (for all X in E'Range =>
                   Same (E (X), Beq2 (X, L, G0, G1, Alpha))));

   --  Bound_K with the tables.
   function Bound_KT (Tm : Term; Logv : Natural; G0, G1 : Element_Array;
                      Alpha, Beta : Element) return Element
   is
     (if Tm.K = Zero then Beta * Beq2 (Tm.G, Logv, G0, G1, Alpha)
      else Tm.K * Beq2 (Tm.G, Logv, G0, G1, Alpha))
   with Ghost => Proof_Only, Global => null,
        Pre => G0'First = 0 and then G1'First = 0
               and then Logv <= G0'Length and then Logv <= G1'Length
               and then Logv <= Max_Bindeq_Log;

   function EBQT_Ref (T : Term_Array; N : Natural; Logv : Natural;
                      G0, G1 : Element_Array; HC0, HC1 : Element_Array;
                      Logw : Natural; Alpha, Beta : Element) return Element
   is
     (if N = 0 then Zero
      else EBQT_Ref (T, N - 1, Logv, G0, G1, HC0, HC1, Logw, Alpha, Beta)
             + ((Bound_KT (T (T'First + N - 1), Logv, G0, G1, Alpha, Beta)
                   * Beq (HC0, Logw, T (T'First + N - 1).H0))
                * Beq (HC1, Logw, T (T'First + N - 1).H1)))
   with Ghost => Proof_Only, Global => null,
        Annotate => (GNATprove, Hide_Info, "Expression_Function_Body"),
        Pre => N <= T'Length
          and then G0'First = 0 and then G1'First = 0
          and then Logv <= G0'Length and then Logv <= G1'Length
          and then Logv <= Max_Bindeq_Log
          and then HC0'First = 0 and then HC1'First = 0
          and then Logw <= HC0'Length and then Logw <= HC1'Length
          and then Logw <= Max_Bindeq_Log,
        Subprogram_Variant => (Decreases => N);

   --  eval_bound_quad with the tables: E = bindeq (G0) + alpha bindeq (G1)
   --  over 2^Logv entries and bindeq of HC0 and HC1 over 2^Logw, built
   --  once on the heap; three multiplications per term.
   procedure Eval_Bound_Quad_T
     (T        : Term_Array;
      Logv     : Natural;
      G0, G1   : Element_Array;
      HC0, HC1 : Element_Array;
      Logw     : Natural;
      Alpha, Beta : Element;
      Result   : out Element)
   with
     Global => null,
     Pre  => G0'First = 0 and then G1'First = 0
       and then Logv <= G0'Length and then Logv <= G1'Length
       and then Logv <= Max_Bindeq_Log
       and then HC0'First = 0 and then HC1'First = 0
       and then Logw <= HC0'Length and then Logw <= HC1'Length
       and then Logw <= Max_Bindeq_Log,
     Post => (Proof_Only =>
                Same (Result,
                      EBQT_Ref (T, T'Length, Logv, G0, G1, HC0, HC1, Logw,
                                Alpha, Beta)));

   function Eval_Bound_Quad (T : Term_Array; Logv : Natural;
                             G0, G1 : Element_Array;
                             HC0, HC1 : Element_Array; Logw : Natural;
                             Alpha, Beta : Element) return Element
   with
     Global => null,
     Pre  => G0'First = 0 and then G1'First = 0
       and then Logv <= G0'Length and then Logv <= G1'Length
       and then Logv <= Max_Logw
       and then HC0'First = 0 and then HC1'First = 0
       and then Logw <= HC0'Length and then Logw <= HC1'Length
       and then Logw <= Max_Logw,
     Post => Same (Eval_Bound_Quad'Result,
                   EBQ_Ref (T, T'Length, Logv, G0, G1, HC0, HC1, Logw,
                            Alpha, Beta));

   -------------------------------------------------------------------
   --  The references of the bound quad read only the challenges they
   --  bind (ADR 0071): two challenge vectors that agree on their first
   --  L entries give the same value.
   -------------------------------------------------------------------

   procedure Lemma_Bindeq_Frame (C1, C2 : Element_Array; K : Natural;
                                 I : Natural)
   with Ghost => Proof_Only, Global => null,
        Pre  => C1'First = 0 and then C2'First = 0
                and then C1'Length = C2'Length
                and then C1'Length <= Max_Bindeq_Log
                and then K <= C1'Length
                and then (for all J in K .. C1'Length - 1 =>
                            Same (C1 (J), C2 (J))),
        Post => Same (Bindeq_Ref (C1, K, I), Bindeq_Ref (C2, K, I)),
        Subprogram_Variant => (Increases => K);

   procedure Lemma_Beq_Frame (C1, C2 : Element_Array; L : Natural;
                              X : Natural)
   with Ghost => Proof_Only, Global => null,
        Pre  => C1'First = 0 and then C2'First = 0
                and then L <= C1'Length and then L <= C2'Length
                and then L <= Max_Bindeq_Log
                and then (for all J in 0 .. L - 1 => Same (C1 (J), C2 (J))),
        Post => Same (Beq (C1, L, X), Beq (C2, L, X));

   procedure Lemma_Eq_Frame (R1, R2 : Element_Array; X : Natural;
                             N : Natural)
   with Ghost => Proof_Only, Global => null,
        Pre  => R1'First = 0 and then R2'First = 0
                and then N <= R1'Length and then N <= R2'Length
                and then N <= Max_Logw
                and then (for all J in 0 .. N - 1 => Same (R1 (J), R2 (J))),
        Post => Same (Eq_Ref (R1, X, N), Eq_Ref (R2, X, N)),
        Subprogram_Variant => (Decreases => N);

   procedure Lemma_EBQT_Frame
     (T                  : Term_Array;
      N                  : Natural;
      Logv               : Natural;
      G0, G1, D0, D1     : Element_Array;
      HC0, HC1, E0, E1   : Element_Array;
      Logw               : Natural;
      Alpha, Beta        : Element)
   with Ghost => Proof_Only, Global => null,
        Pre  => N <= T'Length
          and then G0'First = 0 and then G1'First = 0
          and then D0'First = 0 and then D1'First = 0
          and then Logv <= G0'Length and then Logv <= G1'Length
          and then Logv <= D0'Length and then Logv <= D1'Length
          and then Logv <= Max_Bindeq_Log
          and then HC0'First = 0 and then HC1'First = 0
          and then E0'First = 0 and then E1'First = 0
          and then Logw <= HC0'Length and then Logw <= HC1'Length
          and then Logw <= E0'Length and then Logw <= E1'Length
          and then Logw <= Max_Bindeq_Log
          and then (for all J in 0 .. Logv - 1 =>
                      Same (G0 (J), D0 (J)) and then Same (G1 (J), D1 (J)))
          and then (for all J in 0 .. Logw - 1 =>
                      Same (HC0 (J), E0 (J)) and then Same (HC1 (J), E1 (J))),
        Post => Same (EBQT_Ref (T, N, Logv, G0, G1, HC0, HC1, Logw,
                                Alpha, Beta),
                      EBQT_Ref (T, N, Logv, D0, D1, E0, E1, Logw,
                                Alpha, Beta)),
        Subprogram_Variant => (Decreases => N);

   procedure Lemma_EBQ_Frame
     (T                  : Term_Array;
      N                  : Natural;
      Logv               : Natural;
      G0, G1, D0, D1     : Element_Array;
      HC0, HC1, E0, E1   : Element_Array;
      Logw               : Natural;
      Alpha, Beta        : Element)
   with Ghost => Proof_Only, Global => null,
        Pre  => N <= T'Length
          and then G0'First = 0 and then G1'First = 0
          and then D0'First = 0 and then D1'First = 0
          and then Logv <= G0'Length and then Logv <= G1'Length
          and then Logv <= D0'Length and then Logv <= D1'Length
          and then Logv <= Max_Logw
          and then HC0'First = 0 and then HC1'First = 0
          and then E0'First = 0 and then E1'First = 0
          and then Logw <= HC0'Length and then Logw <= HC1'Length
          and then Logw <= E0'Length and then Logw <= E1'Length
          and then Logw <= Max_Logw
          and then (for all J in 0 .. Logv - 1 =>
                      Same (G0 (J), D0 (J)) and then Same (G1 (J), D1 (J)))
          and then (for all J in 0 .. Logw - 1 =>
                      Same (HC0 (J), E0 (J)) and then Same (HC1 (J), E1 (J))),
        Post => Same (EBQ_Ref (T, N, Logv, G0, G1, HC0, HC1, Logw,
                               Alpha, Beta),
                      EBQ_Ref (T, N, Logv, D0, D1, E0, E1, Logw,
                               Alpha, Beta)),
        Subprogram_Variant => (Decreases => N);

end Sumcheck_Algebra;
