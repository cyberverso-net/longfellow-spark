--  The catalogue's check of the registered hash circuit (ADR 0095): the
--  templates of upstream's gadget code at 0d92f80c, the required set of
--  the four clauses Bits, Chain, Zero_Tail and Length, and Check.
--
--  It also checks the item's two SHA-256 blocks, numbered 40 and 41
--  after the chain's 40, in the same loops (ADR 0099): they belong to
--  the clause Value_Digest, whose proof ends in a second unit, and Run
--  hands out the bits of the length (Lb) that unit reads.
--
--  The templates are upstream's functions as written, over the values
--  of Catalogue_Values, each citing its lines:
--  - Logic, lib/circuits/logic/logic.h;
--  - BitAdder, lib/circuits/logic/bit_adder.h 93 to 140;
--  - BitPlucker, lib/circuits/logic/bit_plucker.h 104 to 170, with
--    Polynomial::eval, lib/algebra/polynomial.h 36 to 67;
--  - FlatSHA256Circuit, lib/circuits/sha/flatsha256_circuit.h.
--  The required set follows the layout of the inputs of
--  Mdoc_Relation.Hash, in the order of scripts/values-check.py, the
--  order in which scripts/bindings.py writes the certificate's section.
--
--  Nothing here is trusted. A template that misstated upstream's code,
--  or a required set that was too small, would make the check refuse
--  the registered circuit or the theorem fail to prove; it could not
--  make a false statement about the circuit.
--
--  Proof status: free of run-time errors (Silver), and Check's
--  postcondition, the witness it gives on acceptance (ADR 0095, the
--  theorem). The lemmas at V are Gold, over Lean lemmas where they use
--  G1 (Lemma_Is_Bit_At, register row L3). The theorem that uses the
--  witness is Catalogue_Hash.Theorem. Partition catalogue.

pragma SPARK_Mode (On);

with Bytes;
with Circuit_Certificates;
with Circuit_Check_GF2_128;
with Circuit_Checker_GF2_128;
with Gadgets;
with Gadgets.Bits;
with Gadgets.Words;
with Mdoc_Relation.Hash;
with GF2_128;
with Catalogue_Engine_GF2_128;
with Catalogue_Forms_GF2_128;
with Catalogue_Unfolding_GF2_128;
with Catalogue_Polynomials_GF2_128;
with Catalogue_Values_GF2_128;
with Packed_Circuits_GF2_128;
with Sumcheck_Algebra_GF2_128;
with Proof_Levels;
with Interfaces;
with Sha256;

package Catalogue_Hash is

   package CC renames Circuit_Certificates;
   package CK renames Circuit_Checker_GF2_128;
   package CE renames Catalogue_Engine_GF2_128;
   package PC renames Packed_Circuits_GF2_128;
   package SA renames Sumcheck_Algebra_GF2_128;
   package CF renames Catalogue_Forms_GF2_128;
   package CPG renames Catalogue_Polynomials_GF2_128;
   package CVG renames Catalogue_Values_GF2_128;
   use type CVG.Value;
   use type CE.Status;
   use type SA.Seg_Access;
   use type Interfaces.Unsigned_64;

   type Status is
     (Accepted,
      Forms_Too_Large,         --  the forms or the assertion table
      Bad_Plucker,             --  a constant term of the plucker is 0 or 1
      Claim_Too_Large,
      Claim_Too_Deep,
      Too_Many_Substitutions,
      Claim_Mismatch,
      Bad_Binding,
      Not_An_Assertion,
      Bindings_Short,
      Bindings_Left);          --  bindings or terms left after the run

   --  The layout of the inputs: the positions of Mdoc_Relation.Hash,
   --  which is ghost, copied for the run (X then W, W from Public_Count).
   Public_Count : constant := 952;
   X_Id         : constant := 1;
   X_Tags       : constant := 945;
   W_E          : constant := 0;
   W_Count      : constant := 768;
   W_Message    : constant := 776;
   W_Blocks     : constant := 21_112;
   W_Valid_From : constant := 79_992;
   W_Item       : constant := 80_040;
   W_Item_Blocks  : constant := 81_064;
   W_Digest_Index : constant := 84_008;
   W_Pads       : constant := 84_160;
   Max_Blocks   : constant := 40;
   Item_Blocks  : constant := 2;
   All_Blocks   : constant := Max_Blocks + Item_Blocks;
   Trace_Size   : constant := 1_472;    --  one block's packed elements
   Elements     : constant := All_Blocks * Trace_Size;
   Prefix_Length : constant := 18;
   Input_Count  : constant := Public_Count + 84_166;

   --  The fact of the plucker that Check compares at each run: the
   --  constant term of each of the four plucking polynomials is neither
   --  0 nor 1 (ADR 0095). Check refuses with Bad_Plucker otherwise.
   function Plucker_Ok (C : Gadgets.Bits.Coefficients) return Boolean is
     (for all KB in Gadgets.Bits.Pluck_Index =>
        not GF2_128."=" (C (KB, 0), GF2_128.Zero)
        and then not GF2_128."=" (C (KB, 0), GF2_128.One))
   with Global => null;


   --  The forms of the run are those Catalogue_Forms.Build lays out
   --  for the circuit and its certificate.
   function Forms_Of
     (P : PC.Packed_Circuit; K : CC.Certificate; Cx : CE.Context)
      return Boolean
   is (Cx.First = P.Ninput
       and then Cx.Pool'First = 1 and then Cx.Start'First = 0
       and then (for all J in 0 .. P.Last_Layer =>
                   CK.Out_Count (P, J) <= SA.Max_Wires)
       and then CF.Forms_Match (P, K, Cx.Pool.all, Cx.Start.all)
       and then CF.Asserts_Match (P, K, Cx.Asserts.all))
   with Ghost => Proof_Only, Global => null,
        Pre => CE.Context_Ok (Cx);

   -------------------------------------------------------------------
   --  Run_Shape (ADR 0095): each required instance at its place in the
   --  layout, its ports fixed by the layout, the record of what the
   --  engine did there. Only whether a point was made, and the point,
   --  is data of the run: the engine decides it at run time from the
   --  bindings before it. Organised as the templates.
   -------------------------------------------------------------------

   --  assert_is_bit, logic.h 218 to 221: V V as the engine ran it (P,
   --  the product), then V - V V, as Sub writes it (Ng = -1 times P,
   --  T = V + Ng), required zero.
   type Is_Bit_Rec is record
      V        : CVG.Value;
      VV       : CE.Times_Rec;
      P, Ng, T : CVG.Value;
      A        : CE.Assert_Done;
   end record;

   function Is_Bit_Ok (B : Is_Bit_Rec; Cx : CE.Context) return Boolean is
     (CVG.Model_Fits
      and then CE.Times_Ok (B.VV, Cx)
      and then CVG.Same_Value (B.VV.X, B.V)
      and then CVG.Same_Value (B.VV.Y, B.V)
      and then CVG.Same_Value (B.VV.R, B.P)
      and then CVG.Is_Scaled (B.Ng, SA.Neg (SA.One), B.P)
      and then CVG.Is_Sum (B.T, B.V, B.Ng)
      and then CE.Done_Ok (B.A, B.T, Cx))
   with Ghost => Proof_Only, Global => null,
        Pre => CE.Context_Ok (Cx);

   --  The variables of the bit inputs: Bits (X, W) of
   --  Mdoc_Relation.Hash, the variable of an input its position.
   Last_Bit_Var : constant := Public_Count + W_Pads - 1;
   subtype Bit_Var is Positive range 1 .. Last_Bit_Var;

   function Is_Bit_Input (I : Bit_Var) return Boolean is
     (I in X_Id .. X_Tags - 1
      or else I in Public_Count + W_E .. Public_Count + W_Blocks - 1
      or else I in Public_Count + W_Valid_From
                   .. Public_Count + W_Item_Blocks - 1
      or else I in Public_Count + W_Digest_Index .. Public_Count + W_Pads - 1)
   with Global => null;

   --  At values V where the forms hold, the constant is one and each
   --  entry of the assertion table has the product zero, an instance of
   --  assert_is_bit makes its port a bit (G1, Lemma_Output_Is_Bit).
   procedure Lemma_Is_Bit_At
     (B : Is_Bit_Rec; Cx : CE.Context; V : SA.Element_Array)
   with
     Ghost  => Proof_Only,
     Global => null,
     Pre    =>
       CE.Context_Ok (Cx) and then Is_Bit_Ok (B, Cx)
       and then Catalogue_Unfolding_GF2_128.Forms_Hold
                  (Cx.Pool.all, Cx.Start.all, Cx.First, V)
       and then SA.Same (CPG.V_At (V, 0), SA.One)
       and then
       (for all I in Cx.Asserts'Range =>
          SA.Same (SA."*" (CF.Meaning_At (Cx.Asserts (I).A, V),
                           CF.Meaning_At (Cx.Asserts (I).B, V)),
                   SA.Zero)),
     Post   => CVG.Model_Fits and then Gadgets.Is_Bit (CVG.EvalV (B.V, V));

   -------------------------------------------------------------------
   --  The logic gadgets (lib/circuits/logic/logic.h): each instance's
   --  record, with its ports as parameters (fixed by the caller, as the
   --  layout gives them), and what it means at V on bits.
   -------------------------------------------------------------------

   --  The facts of the walk at V: the forms hold, the constant is one,
   --  each entry of the assertion table has the product zero.
   function Facts_At (Cx : CE.Context; V : SA.Element_Array)
     return Boolean
   is (Catalogue_Unfolding_GF2_128.Forms_Hold
         (Cx.Pool.all, Cx.Start.all, Cx.First, V)
       and then SA.Same (CPG.V_At (V, 0), SA.One)
       and then
       (for all I in Cx.Asserts'Range =>
          SA.Same (SA."*" (CF.Meaning_At (Cx.Asserts (I).A, V),
                           CF.Meaning_At (Cx.Asserts (I).B, V)),
                   SA.Zero)))
   with Ghost => Proof_Only, Global => null,
        Pre => CE.Context_Ok (Cx);

   --  A bit at V: Same as zero or one; read as a Boolean.
   function Is_B (X : SA.Element) return Boolean is
     (SA.Same (X, SA.Zero) or else SA.Same (X, SA.One))
   with Ghost => Proof_Only, Global => null;

   function B_Of (X : SA.Element) return Boolean is (SA.Same (X, SA.One))
   with Ghost => Proof_Only, Global => null;

   --  On bits, 1 - a is not a, a b is a and b, a + b is a xor b.
   procedure Lemma_Not_B (A, R : SA.Element)
   with Ghost => Proof_Only, Global => null,
        Pre  => Is_B (A)
                and then SA.Same (R, SA."+" (SA.One,
                                             SA."*" (SA.Neg (SA.One), A))),
        Post => Is_B (R) and then B_Of (R) = not B_Of (A);

   procedure Lemma_And_B (A, B, R : SA.Element)
   with Ghost => Proof_Only, Global => null,
        Pre  => Is_B (A) and then Is_B (B)
                and then SA.Same (R, SA."*" (A, B)),
        Post => Is_B (R) and then B_Of (R) = (B_Of (A) and B_Of (B));

   procedure Lemma_Xor_B (A, B, R : SA.Element)
   with Ghost => Proof_Only, Global => null,
        Pre  => Is_B (A) and then Is_B (B)
                and then SA.Same (R, SA."+" (A, B)),
        Post => Is_B (R) and then B_Of (R) = (B_Of (A) xor B_Of (B));

   --  lnot, logic.h 239 to 242: 1 - x, as Sub writes it (Ng = -1 x).
   type Not_Rec is record
      Ng : CVG.Value;
   end record;

   function Not_Ok (N : Not_Rec; X, R : CVG.Value) return Boolean is
     (CVG.Model_Fits
      and then CVG.Is_Scaled (N.Ng, SA.Neg (SA.One), X)
      and then CVG.Is_Sum (R, CVG.Const (SA.One), N.Ng))
   with Ghost => Proof_Only, Global => null;

   procedure Lemma_Not_At (N : Not_Rec; X, R : CVG.Value;
                           V : SA.Element_Array)
   with Ghost => Proof_Only, Global => null,
        Pre  => Not_Ok (N, X, R) and then Is_B (CVG.EvalV (X, V)),
        Post => CVG.Model_Fits and then Is_B (CVG.EvalV (R, V))
                and then B_Of (CVG.EvalV (R, V))
                         = not B_Of (CVG.EvalV (X, V));

   --  land, 244 to 247: the product, as Times ran it.
   function And_Ok
     (T : CE.Times_Rec; X, Y, R : CVG.Value; Cx : CE.Context)
      return Boolean
   is (CE.Times_Ok (T, Cx)
       and then CVG.Same_Value (T.X, X) and then CVG.Same_Value (T.Y, Y)
       and then CVG.Same_Value (T.R, R))
   with Ghost => Proof_Only, Global => null,
        Pre => CE.Context_Ok (Cx);

   procedure Lemma_And_At
     (T : CE.Times_Rec; X, Y, R : CVG.Value; Cx : CE.Context;
      V : SA.Element_Array)
   with Ghost => Proof_Only, Global => null,
        Pre  => CE.Context_Ok (Cx) and then And_Ok (T, X, Y, R, Cx)
                and then Facts_At (Cx, V)
                and then Is_B (CVG.EvalV (X, V))
                and then Is_B (CVG.EvalV (Y, V)),
        Post => CVG.Model_Fits and then Is_B (CVG.EvalV (R, V))
                and then B_Of (CVG.EvalV (R, V))
                         = (B_Of (CVG.EvalV (X, V))
                            and B_Of (CVG.EvalV (Y, V)));

   --  lxor, 258 to 263, and lor_exclusive, 278: the sum.
   function Xor_Ok (X, Y, R : CVG.Value) return Boolean is
     (CVG.Model_Fits and then CVG.Is_Sum (R, X, Y))
   with Ghost => Proof_Only, Global => null;

   procedure Lemma_Xor_At (X, Y, R : CVG.Value; V : SA.Element_Array)
   with Ghost => Proof_Only, Global => null,
        Pre  => Xor_Ok (X, Y, R)
                and then Is_B (CVG.EvalV (X, V))
                and then Is_B (CVG.EvalV (Y, V)),
        Post => CVG.Model_Fits and then Is_B (CVG.EvalV (R, V))
                and then B_Of (CVG.EvalV (R, V))
                         = (B_Of (CVG.EvalV (X, V))
                            xor B_Of (CVG.EvalV (Y, V)));

   --  lor, 265 to 269: not (not a and not b).
   type Or_Rec is record
      NA, NB, NT : Not_Rec;
      T          : CE.Times_Rec;
      VA, VB, VT : CVG.Value;
   end record;

   function Or_Ok
     (O : Or_Rec; A, B, R : CVG.Value; Cx : CE.Context) return Boolean
   is (Not_Ok (O.NA, A, O.VA) and then Not_Ok (O.NB, B, O.VB)
       and then And_Ok (O.T, O.VA, O.VB, O.VT, Cx)
       and then Not_Ok (O.NT, O.VT, R))
   with Ghost => Proof_Only, Global => null,
        Pre => CE.Context_Ok (Cx);

   procedure Lemma_Or_At
     (O : Or_Rec; A, B, R : CVG.Value; Cx : CE.Context;
      V : SA.Element_Array)
   with Ghost => Proof_Only, Global => null,
        Pre  => CE.Context_Ok (Cx) and then Or_Ok (O, A, B, R, Cx)
                and then Facts_At (Cx, V)
                and then Is_B (CVG.EvalV (A, V))
                and then Is_B (CVG.EvalV (B, V)),
        Post => CVG.Model_Fits and then Is_B (CVG.EvalV (R, V))
                and then B_Of (CVG.EvalV (R, V))
                         = (B_Of (CVG.EvalV (A, V))
                            or B_Of (CVG.EvalV (B, V)));

   --  lCh, 286 to 290: x y + (1 - x) z.
   type Ch_Rec is record
      XY, T         : CE.Times_Rec;
      NX            : Not_Rec;
      VXY, VNX, VT  : CVG.Value;
   end record;

   function Ch_Ok
     (C : Ch_Rec; X, Y, Z, R : CVG.Value; Cx : CE.Context) return Boolean
   is (And_Ok (C.XY, X, Y, C.VXY, Cx)
       and then Not_Ok (C.NX, X, C.VNX)
       and then And_Ok (C.T, C.VNX, Z, C.VT, Cx)
       and then Xor_Ok (C.VXY, C.VT, R))
   with Ghost => Proof_Only, Global => null,
        Pre => CE.Context_Ok (Cx);

   procedure Lemma_Ch_At
     (C : Ch_Rec; X, Y, Z, R : CVG.Value; Cx : CE.Context;
      V : SA.Element_Array)
   with Ghost => Proof_Only, Global => null,
        Pre  => CE.Context_Ok (Cx) and then Ch_Ok (C, X, Y, Z, R, Cx)
                and then Facts_At (Cx, V)
                and then Is_B (CVG.EvalV (X, V))
                and then Is_B (CVG.EvalV (Y, V))
                and then Is_B (CVG.EvalV (Z, V)),
        Post => CVG.Model_Fits and then Is_B (CVG.EvalV (R, V))
                and then B_Of (CVG.EvalV (R, V))
                         = (if B_Of (CVG.EvalV (X, V))
                            then B_Of (CVG.EvalV (Y, V))
                            else B_Of (CVG.EvalV (Z, V)));

   --  lMaj, 293 to 299: x y + (x + y) z.
   type Maj_Rec is record
      G, T         : CE.Times_Rec;
      VP, VG, VT   : CVG.Value;
   end record;

   function Maj_Ok
     (M : Maj_Rec; X, Y, Z, R : CVG.Value; Cx : CE.Context) return Boolean
   is (Xor_Ok (X, Y, M.VP)
       and then And_Ok (M.G, X, Y, M.VG, Cx)
       and then And_Ok (M.T, M.VP, Z, M.VT, Cx)
       and then Xor_Ok (M.VG, M.VT, R))
   with Ghost => Proof_Only, Global => null,
        Pre => CE.Context_Ok (Cx);

   procedure Lemma_Maj_At
     (M : Maj_Rec; X, Y, Z, R : CVG.Value; Cx : CE.Context;
      V : SA.Element_Array)
   with Ghost => Proof_Only, Global => null,
        Pre  => CE.Context_Ok (Cx) and then Maj_Ok (M, X, Y, Z, R, Cx)
                and then Facts_At (Cx, V)
                and then Is_B (CVG.EvalV (X, V))
                and then Is_B (CVG.EvalV (Y, V))
                and then Is_B (CVG.EvalV (Z, V)),
        Post => CVG.Model_Fits and then Is_B (CVG.EvalV (R, V))
                and then B_Of (CVG.EvalV (R, V))
                         = ((B_Of (CVG.EvalV (X, V))
                             and B_Of (CVG.EvalV (Y, V)))
                            or (B_Of (CVG.EvalV (X, V))
                                and B_Of (CVG.EvalV (Z, V)))
                            or (B_Of (CVG.EvalV (Y, V))
                                and B_Of (CVG.EvalV (Z, V))));

   --  assert1, 192 to 195: not x, required zero.
   type A1_Rec is record
      N  : Not_Rec;
      VT : CVG.Value;
      A  : CE.Assert_Done;
   end record;

   function A1_Ok (R : A1_Rec; X : CVG.Value; Cx : CE.Context)
     return Boolean
   is (Not_Ok (R.N, X, R.VT) and then CE.Done_Ok (R.A, R.VT, Cx))
   with Ghost => Proof_Only, Global => null,
        Pre => CE.Context_Ok (Cx);

   procedure Lemma_A1_At
     (R : A1_Rec; X : CVG.Value; Cx : CE.Context; V : SA.Element_Array)
   with Ghost => Proof_Only, Global => null,
        Pre  => CE.Context_Ok (Cx) and then A1_Ok (R, X, Cx)
                and then Facts_At (Cx, V)
                and then Is_B (CVG.EvalV (X, V)),
        Post => CVG.Model_Fits and then B_Of (CVG.EvalV (X, V));

   --  assert_eq, 201 to 203: a + b, required zero.
   type AEq_Rec is record
      VT : CVG.Value;
      A  : CE.Assert_Done;
   end record;

   function AEq_Ok (R : AEq_Rec; A, B : CVG.Value; Cx : CE.Context)
     return Boolean
   is (Xor_Ok (A, B, R.VT) and then CE.Done_Ok (R.A, R.VT, Cx))
   with Ghost => Proof_Only, Global => null,
        Pre => CE.Context_Ok (Cx);

   procedure Lemma_AEq_At
     (R : AEq_Rec; A, B : CVG.Value; Cx : CE.Context;
      V : SA.Element_Array)
   with Ghost => Proof_Only, Global => null,
        Pre  => CE.Context_Ok (Cx) and then AEq_Ok (R, A, B, Cx)
                and then Facts_At (Cx, V),
        Post => CVG.Model_Fits
                and then SA.Same (CVG.EvalV (A, V), CVG.EvalV (B, V));

   --  assert_implies, 204 to 206: lor (lnot a, b), asserted one.
   type Imp_Rec is record
      NA       : Not_Rec;
      O        : Or_Rec;
      A1       : A1_Rec;
      VNA, VT  : CVG.Value;
   end record;

   function Imp_Ok (R : Imp_Rec; A, B : CVG.Value; Cx : CE.Context)
     return Boolean
   is (Not_Ok (R.NA, A, R.VNA)
       and then Or_Ok (R.O, R.VNA, B, R.VT, Cx)
       and then A1_Ok (R.A1, R.VT, Cx))
   with Ghost => Proof_Only, Global => null,
        Pre => CE.Context_Ok (Cx);

   procedure Lemma_Imp_At
     (R : Imp_Rec; A, B : CVG.Value; Cx : CE.Context;
      V : SA.Element_Array)
   with Ghost => Proof_Only, Global => null,
        Pre  => CE.Context_Ok (Cx) and then Imp_Ok (R, A, B, Cx)
                and then Facts_At (Cx, V)
                and then Is_B (CVG.EvalV (A, V))
                and then Is_B (CVG.EvalV (B, V)),
        Post => CVG.Model_Fits
                and then (if B_Of (CVG.EvalV (A, V))
                          then B_Of (CVG.EvalV (B, V)));

   No_Not : constant Not_Rec := (Ng => CVG.Zero_Value)
   with Ghost => Proof_Only;

   No_Or : constant Or_Rec :=
     (NA | NB | NT => No_Not, T => CE.No_Times,
      VA | VB | VT => CVG.Zero_Value)
   with Ghost => Proof_Only;

   No_A1 : constant A1_Rec :=
     (N => No_Not, VT => CVG.Zero_Value, A => CE.No_Done)
   with Ghost => Proof_Only;

   --  The bits of a vector: the ports of a comparison.
   type Bit_Vector is array (Natural range <>) of CVG.Value;

   --  A word of 32 bits, and a list of words.
   subtype Word is Bit_Vector (0 .. 31);
   type Word_Array is array (Natural range <>) of Word;

   --  xor3 of rotations or shifts of X (vxor3, flatsha256_circuit.h 306
   --  to 328). The third operand of bit I: X rotated by R, or shifted
   --  (Shr), the constant 0 past bit 31.
   function Xor3_C
     (X : Word; R : Natural; Shr : Boolean; I : Gadgets.Bit_Index)
      return CVG.Value
   is (if Shr then
         (if I + R < 32 then X (I + R) else CVG.Const (SA.Zero))
       else X ((I + R) mod 32))
   with Ghost => Proof_Only, Global => null, Pre => R < 32;

   --  The first sum of each bit.
   type Xor3_Rec is array (Gadgets.Bit_Index) of CVG.Value;

   function Xor3_Ok
     (Q : Xor3_Rec; X : Word; R1, R2, R3 : Natural; Shr : Boolean;
      W : Word) return Boolean
   is (for all I in Gadgets.Bit_Index =>
         Xor_Ok (X ((I + R1) mod 32), X ((I + R2) mod 32), Q (I))
         and then Xor_Ok (Q (I), Xor3_C (X, R3, Shr, I), W (I)))
   with Ghost => Proof_Only, Global => null,
        Pre => R1 < 32 and then R2 < 32 and then R3 < 32;

   subtype Bit8 is Bit_Vector (0 .. 7);

   --  eq_reduce and lt_reduce, logic.h 1182 to 1237: a comparison of the
   --  bits I0 .. I1 - 1 of A and B, by halves. Every comparison of the
   --  run is on 8 bits, so a range is within 0 .. 8. The record of a call
   --  is a table with a cell for each range of its recursion, the cell
   --  of (I0, I1) at row I1, column I0; its predicate reads the cells of
   --  the ranges below it.
   subtype Red_Pos is Natural range 0 .. 8;

   function Mid (I0, I1 : Red_Pos) return Red_Pos is (I0 + (I1 - I0) / 2)
   with Ghost => Proof_Only, Global => null, Pre => I0 <= I1;

   --  A range of bits of both ports, not empty.
   function Ports_Ok (A, B : Bit_Vector; I0, I1 : Red_Pos) return Boolean
   is (I0 < I1 and then I0 >= A'First and then I0 >= B'First
       and then I1 - 1 <= A'Last and then I1 - 1 <= B'Last)
   with Ghost => Proof_Only, Global => null;

   --  eq_reduce: a leaf is lnot (lxor (a, b)), a node land of the halves.
   type Eq_Cell is record
      VX   : CVG.Value;
      N    : Not_Rec;
      T    : CE.Times_Rec;
      L, H : CVG.Value;
      R    : CVG.Value;
   end record;

   type Eq_Row is array (Red_Pos) of Eq_Cell;
   type Eq_Table is array (Red_Pos) of Eq_Row;

   function Eq_Set (R : Eq_Row; I : Red_Pos; C : Eq_Cell) return Eq_Row
   is ([for J in Red_Pos => (if J = I then C else R (J))])
   with Ghost => Proof_Only, Global => null;

   --  The cell C of a leaf, on the bits X and Y.
   function Eq_Leaf_Ok (C : Eq_Cell; X, Y : CVG.Value) return Boolean
   is (Xor_Ok (X, Y, C.VX) and then Not_Ok (C.N, C.VX, C.R))
   with Ghost => Proof_Only, Global => null;

   --  The cell C of a node, on the cells Lo and Hi of its halves.
   function Eq_Node_Ok
     (C, Lo, Hi : Eq_Cell; Cx : CE.Context) return Boolean
   is (CVG.Same_Value (Lo.R, C.L) and then CVG.Same_Value (Hi.R, C.H)
       and then And_Ok (C.T, C.L, C.H, C.R, Cx))
   with Ghost => Proof_Only, Global => null, Pre => CE.Context_Ok (Cx);

   function Eq_Ok
     (Tb : Eq_Table; I0, I1 : Red_Pos; A, B : Bit_Vector; Cx : CE.Context)
      return Boolean
   is (if I1 = I0 + 1 then
         Eq_Leaf_Ok (Tb (I1) (I0), A (I0), B (I0))
       else
         Eq_Ok (Tb, I0, Mid (I0, I1), A, B, Cx)
         and then Eq_Ok (Tb, Mid (I0, I1), I1, A, B, Cx)
         and then Eq_Node_Ok (Tb (I1) (I0), Tb (Mid (I0, I1)) (I0),
                              Tb (I1) (Mid (I0, I1)), Cx))
   with Ghost => Proof_Only, Global => null,
        Pre => CE.Context_Ok (Cx) and then Ports_Ok (A, B, I0, I1),
        Subprogram_Variant => (Decreases => I1 - I0);

   --  One step of Eq_Ok. The proofs that join two halves hide the body
   --  of Eq_Ok, which the provers would otherwise unfold without end,
   --  and take the steps they need from this lemma.
   procedure Lemma_Eq_Step
     (Tb : Eq_Table; I0, I1 : Red_Pos; A, B : Bit_Vector; Cx : CE.Context)
   with Ghost => Proof_Only, Global => null,
        Pre  => CE.Context_Ok (Cx) and then Ports_Ok (A, B, I0, I1),
        Post =>
          Eq_Ok (Tb, I0, I1, A, B, Cx)
          = (if I1 = I0 + 1 then
               Eq_Leaf_Ok (Tb (I1) (I0), A (I0), B (I0))
             else
               Eq_Ok (Tb, I0, Mid (I0, I1), A, B, Cx)
               and then Eq_Ok (Tb, Mid (I0, I1), I1, A, B, Cx)
               and then Eq_Node_Ok (Tb (I1) (I0), Tb (Mid (I0, I1)) (I0),
                                    Tb (I1) (Mid (I0, I1)), Cx));

   --  The table of a node: the rows up to Im from the first half's
   --  table Lo, the others from the second's, Hi, with the node's cell C.
   function Eq_Merge
     (Lo, Hi : Eq_Table; I0, Im, I1 : Red_Pos; C : Eq_Cell) return Eq_Table
   is ([for J in Red_Pos =>
          (if J <= Im then Lo (J)
           elsif J = I1 then Eq_Set (Hi (J), I0, C)
           else Hi (J))])
   with Ghost => Proof_Only, Global => null;

   procedure Lemma_Eq_Lo
     (Lo, Hi : Eq_Table; I0, Im, I1 : Red_Pos; C : Eq_Cell;
      J0, J1 : Red_Pos; A, B : Bit_Vector; Cx : CE.Context)
   with Ghost => Proof_Only, Global => null,
        Pre  => CE.Context_Ok (Cx) and then Ports_Ok (A, B, J0, J1)
                and then J1 <= Im and then Im < I1,
        Post => (if Eq_Ok (Lo, J0, J1, A, B, Cx) then
                   Eq_Ok (Eq_Merge (Lo, Hi, I0, Im, I1, C), J0, J1, A, B,
                          Cx)),
        Subprogram_Variant => (Decreases => J1 - J0);

   procedure Lemma_Eq_Hi
     (Lo, Hi : Eq_Table; I0, Im, I1 : Red_Pos; C : Eq_Cell;
      J0, J1 : Red_Pos; A, B : Bit_Vector; Cx : CE.Context)
   with Ghost => Proof_Only, Global => null,
        Pre  => CE.Context_Ok (Cx) and then Ports_Ok (A, B, J0, J1)
                and then I0 < Im and then Im <= J0,
        Post => (if Eq_Ok (Hi, J0, J1, A, B, Cx) then
                   Eq_Ok (Eq_Merge (Lo, Hi, I0, Im, I1, C), J0, J1, A, B,
                          Cx)),
        Subprogram_Variant => (Decreases => J1 - J0);

   --  The cells of the merged table that the proofs read, one lemma
   --  each, in a context without the recursion: in the second half's
   --  ranges the cells are those of Hi (row I1 changes only at column
   --  I0, below them); at the node, its cell is C and its halves' cells
   --  are those of Lo and Hi.
   procedure Lemma_Eq_Hi_Cells
     (Lo, Hi : Eq_Table; I0, Im, I1 : Red_Pos; C : Eq_Cell;
      J0, J1 : Red_Pos; A, B : Bit_Vector; Cx : CE.Context)
   with Ghost => Proof_Only, Global => null,
        Pre  => CE.Context_Ok (Cx) and then Ports_Ok (A, B, J0, J1)
                and then I0 < Im and then Im <= J0,
        Post =>
          (if J1 = J0 + 1 then
             Eq_Leaf_Ok (Eq_Merge (Lo, Hi, I0, Im, I1, C) (J1) (J0),
                         A (J0), B (J0))
             = Eq_Leaf_Ok (Hi (J1) (J0), A (J0), B (J0))
           else
             Eq_Node_Ok
               (Eq_Merge (Lo, Hi, I0, Im, I1, C) (J1) (J0),
                Eq_Merge (Lo, Hi, I0, Im, I1, C) (Mid (J0, J1)) (J0),
                Eq_Merge (Lo, Hi, I0, Im, I1, C) (J1) (Mid (J0, J1)), Cx)
             = Eq_Node_Ok (Hi (J1) (J0), Hi (Mid (J0, J1)) (J0),
                           Hi (J1) (Mid (J0, J1)), Cx));

   procedure Lemma_Eq_Node_Cells
     (Lo, Hi : Eq_Table; I0, Im, I1 : Red_Pos; C : Eq_Cell;
      Cx : CE.Context)
   with Ghost => Proof_Only, Global => null,
        Pre  => CE.Context_Ok (Cx) and then I0 < Im and then Im < I1,
        Post =>
          Eq_Node_Ok
            (Eq_Merge (Lo, Hi, I0, Im, I1, C) (I1) (I0),
             Eq_Merge (Lo, Hi, I0, Im, I1, C) (Im) (I0),
             Eq_Merge (Lo, Hi, I0, Im, I1, C) (I1) (Im), Cx)
          = Eq_Node_Ok (C, Lo (Im) (I0), Hi (I1) (Im), Cx)
          and then CVG.Same_Value
                     (Eq_Merge (Lo, Hi, I0, Im, I1, C) (I1) (I0).R,
                      C.R);

   --  The table of a leaf: Tb with the cell C at (I0, I1).
   function Eq_Put
     (Tb : Eq_Table; I0, I1 : Red_Pos; C : Eq_Cell) return Eq_Table
   is ([for J in Red_Pos =>
          (if J = I1 then Eq_Set (Tb (J), I0, C) else Tb (J))])
   with Ghost => Proof_Only, Global => null;

   --  The templates' last steps, out of the context of Run: a leaf, and
   --  a node from its halves.
   procedure Lemma_Eq_Leaf
     (Tb : Eq_Table; I0 : Red_Pos; C : Eq_Cell; A, B : Bit_Vector;
      Cx : CE.Context)
   with Ghost => Proof_Only, Global => null,
        Pre  => CE.Context_Ok (Cx) and then I0 < Red_Pos'Last
                and then Ports_Ok (A, B, I0, I0 + 1),
        Post => (if Eq_Leaf_Ok (C, A (I0), B (I0)) then
                   Eq_Ok (Eq_Put (Tb, I0, I0 + 1, C), I0, I0 + 1, A, B,
                          Cx))
                and then CVG.Same_Value
                           (Eq_Put (Tb, I0, I0 + 1, C) (I0 + 1) (I0).R, C.R);

   procedure Lemma_Eq_Node
     (Lo, Hi : Eq_Table; I0, Im, I1 : Red_Pos; C : Eq_Cell;
      A, B : Bit_Vector; Cx : CE.Context)
   with Ghost => Proof_Only, Global => null,
        Pre  => CE.Context_Ok (Cx) and then Ports_Ok (A, B, I0, I1)
                and then I1 > I0 + 1 and then Im = Mid (I0, I1),
        Post => (if Eq_Ok (Lo, I0, Im, A, B, Cx)
                   and then Eq_Ok (Hi, Im, I1, A, B, Cx)
                   and then Eq_Node_Ok (C, Lo (Im) (I0), Hi (I1) (Im), Cx)
                 then
                   Eq_Ok (Eq_Merge (Lo, Hi, I0, Im, I1, C), I0, I1, A, B,
                          Cx))
                and then CVG.Same_Value
                           (Eq_Merge (Lo, Hi, I0, Im, I1, C) (I1) (I0).R, C.R);

   --  lt_reduce: a leaf is eq = lnot (lxor (a, b)), lt = land (lnot (a),
   --  b); a node eq = land (eq1, eq0), lt = lor_exclusive (lt1, land
   --  (eq1, lt0)), with 0 the low half and 1 the high half.
   type Lt_Cell is record
      VX, VNA                : CVG.Value;
      NE, NA                 : Not_Rec;
      TE, TL                 : CE.Times_Rec;
      E0, L0, E1, L1, VT     : CVG.Value;
      Eq, Lt                 : CVG.Value;
   end record;

   type Lt_Row is array (Red_Pos) of Lt_Cell;
   type Lt_Table is array (Red_Pos) of Lt_Row;

   function Lt_Set (R : Lt_Row; I : Red_Pos; C : Lt_Cell) return Lt_Row
   is ([for J in Red_Pos => (if J = I then C else R (J))])
   with Ghost => Proof_Only, Global => null;

   function Lt_Leaf_Ok
     (C : Lt_Cell; X, Y : CVG.Value; Cx : CE.Context) return Boolean
   is (Xor_Ok (X, Y, C.VX)
       and then Not_Ok (C.NE, C.VX, C.Eq)
       and then Not_Ok (C.NA, X, C.VNA)
       and then And_Ok (C.TL, C.VNA, Y, C.Lt, Cx))
   with Ghost => Proof_Only, Global => null, Pre => CE.Context_Ok (Cx);

   function Lt_Node_Ok
     (C, Lo, Hi : Lt_Cell; Cx : CE.Context) return Boolean
   is (CVG.Same_Value (Lo.Eq, C.E0)
       and then CVG.Same_Value (Lo.Lt, C.L0)
       and then CVG.Same_Value (Hi.Eq, C.E1)
       and then CVG.Same_Value (Hi.Lt, C.L1)
       and then And_Ok (C.TE, C.E1, C.E0, C.Eq, Cx)
       and then And_Ok (C.TL, C.E1, C.L0, C.VT, Cx)
       and then Xor_Ok (C.L1, C.VT, C.Lt))
   with Ghost => Proof_Only, Global => null, Pre => CE.Context_Ok (Cx);

   function Lt_Ok
     (Tb : Lt_Table; I0, I1 : Red_Pos; A, B : Bit_Vector; Cx : CE.Context)
      return Boolean
   is (if I1 = I0 + 1 then
         Lt_Leaf_Ok (Tb (I1) (I0), A (I0), B (I0), Cx)
       else
         Lt_Ok (Tb, I0, Mid (I0, I1), A, B, Cx)
         and then Lt_Ok (Tb, Mid (I0, I1), I1, A, B, Cx)
         and then Lt_Node_Ok (Tb (I1) (I0), Tb (Mid (I0, I1)) (I0),
                              Tb (I1) (Mid (I0, I1)), Cx))
   with Ghost => Proof_Only, Global => null,
        Pre => CE.Context_Ok (Cx) and then Ports_Ok (A, B, I0, I1),
        Subprogram_Variant => (Decreases => I1 - I0);

   --  One step of Lt_Ok, as Lemma_Eq_Step.
   procedure Lemma_Lt_Step
     (Tb : Lt_Table; I0, I1 : Red_Pos; A, B : Bit_Vector; Cx : CE.Context)
   with Ghost => Proof_Only, Global => null,
        Pre  => CE.Context_Ok (Cx) and then Ports_Ok (A, B, I0, I1),
        Post =>
          Lt_Ok (Tb, I0, I1, A, B, Cx)
          = (if I1 = I0 + 1 then
               Lt_Leaf_Ok (Tb (I1) (I0), A (I0), B (I0), Cx)
             else
               Lt_Ok (Tb, I0, Mid (I0, I1), A, B, Cx)
               and then Lt_Ok (Tb, Mid (I0, I1), I1, A, B, Cx)
               and then Lt_Node_Ok (Tb (I1) (I0), Tb (Mid (I0, I1)) (I0),
                                    Tb (I1) (Mid (I0, I1)), Cx));

   function Lt_Merge
     (Lo, Hi : Lt_Table; I0, Im, I1 : Red_Pos; C : Lt_Cell) return Lt_Table
   is ([for J in Red_Pos =>
          (if J <= Im then Lo (J)
           elsif J = I1 then Lt_Set (Hi (J), I0, C)
           else Hi (J))])
   with Ghost => Proof_Only, Global => null;

   procedure Lemma_Lt_Lo
     (Lo, Hi : Lt_Table; I0, Im, I1 : Red_Pos; C : Lt_Cell;
      J0, J1 : Red_Pos; A, B : Bit_Vector; Cx : CE.Context)
   with Ghost => Proof_Only, Global => null,
        Pre  => CE.Context_Ok (Cx) and then Ports_Ok (A, B, J0, J1)
                and then J1 <= Im and then Im < I1,
        Post => (if Lt_Ok (Lo, J0, J1, A, B, Cx) then
                   Lt_Ok (Lt_Merge (Lo, Hi, I0, Im, I1, C), J0, J1, A, B,
                          Cx)),
        Subprogram_Variant => (Decreases => J1 - J0);

   procedure Lemma_Lt_Hi
     (Lo, Hi : Lt_Table; I0, Im, I1 : Red_Pos; C : Lt_Cell;
      J0, J1 : Red_Pos; A, B : Bit_Vector; Cx : CE.Context)
   with Ghost => Proof_Only, Global => null,
        Pre  => CE.Context_Ok (Cx) and then Ports_Ok (A, B, J0, J1)
                and then I0 < Im and then Im <= J0 and then J1 <= I1,
        Post => (if Lt_Ok (Hi, J0, J1, A, B, Cx) then
                   Lt_Ok (Lt_Merge (Lo, Hi, I0, Im, I1, C), J0, J1, A, B,
                          Cx)),
        Subprogram_Variant => (Decreases => J1 - J0);

   --  The cells of the merged table that the proofs read, one lemma
   --  each, in a context without the recursion: in the second half's
   --  ranges the cells are those of Hi (row I1 changes only at column
   --  I0, below them); at the node, its cell is C and its halves' cells
   --  are those of Lo and Hi.
   procedure Lemma_Lt_Hi_Cells
     (Lo, Hi : Lt_Table; I0, Im, I1 : Red_Pos; C : Lt_Cell;
      J0, J1 : Red_Pos; A, B : Bit_Vector; Cx : CE.Context)
   with Ghost => Proof_Only, Global => null,
        Pre  => CE.Context_Ok (Cx) and then Ports_Ok (A, B, J0, J1)
                and then I0 < Im and then Im <= J0 and then J1 <= I1,
        Post =>
          (if J1 = J0 + 1 then
             Lt_Leaf_Ok (Lt_Merge (Lo, Hi, I0, Im, I1, C) (J1) (J0),
                         A (J0), B (J0), Cx)
             = Lt_Leaf_Ok (Hi (J1) (J0), A (J0), B (J0), Cx)
           else
             Lt_Node_Ok
               (Lt_Merge (Lo, Hi, I0, Im, I1, C) (J1) (J0),
                Lt_Merge (Lo, Hi, I0, Im, I1, C) (Mid (J0, J1)) (J0),
                Lt_Merge (Lo, Hi, I0, Im, I1, C) (J1) (Mid (J0, J1)), Cx)
             = Lt_Node_Ok (Hi (J1) (J0), Hi (Mid (J0, J1)) (J0),
                           Hi (J1) (Mid (J0, J1)), Cx));

   procedure Lemma_Lt_Node_Cells
     (Lo, Hi : Lt_Table; I0, Im, I1 : Red_Pos; C : Lt_Cell;
      Cx : CE.Context)
   with Ghost => Proof_Only, Global => null,
        Pre  => CE.Context_Ok (Cx) and then I0 < Im and then Im < I1,
        Post =>
          Lt_Node_Ok
            (Lt_Merge (Lo, Hi, I0, Im, I1, C) (I1) (I0),
             Lt_Merge (Lo, Hi, I0, Im, I1, C) (Im) (I0),
             Lt_Merge (Lo, Hi, I0, Im, I1, C) (I1) (Im), Cx)
          = Lt_Node_Ok (C, Lo (Im) (I0), Hi (I1) (Im), Cx)
          and then CVG.Same_Value
                     (Lt_Merge (Lo, Hi, I0, Im, I1, C) (I1) (I0).Eq,
                      C.Eq)
          and then CVG.Same_Value
                     (Lt_Merge (Lo, Hi, I0, Im, I1, C) (I1) (I0).Lt, C.Lt);

   --  The table of a leaf: Tb with the cell C at (I0, I1).
   function Lt_Put
     (Tb : Lt_Table; I0, I1 : Red_Pos; C : Lt_Cell) return Lt_Table
   is ([for J in Red_Pos =>
          (if J = I1 then Lt_Set (Tb (J), I0, C) else Tb (J))])
   with Ghost => Proof_Only, Global => null;

   --  The templates' last steps, out of the context of Run: a leaf, and
   --  a node from its halves.
   procedure Lemma_Lt_Leaf
     (Tb : Lt_Table; I0 : Red_Pos; C : Lt_Cell; A, B : Bit_Vector;
      Cx : CE.Context)
   with Ghost => Proof_Only, Global => null,
        Pre  => CE.Context_Ok (Cx) and then I0 < Red_Pos'Last
                and then Ports_Ok (A, B, I0, I0 + 1),
        Post => (if Lt_Leaf_Ok (C, A (I0), B (I0), Cx) then
                   Lt_Ok (Lt_Put (Tb, I0, I0 + 1, C), I0, I0 + 1, A, B,
                          Cx))
                and then CVG.Same_Value
                           (Lt_Put (Tb, I0, I0 + 1, C) (I0 + 1) (I0).Eq, C.Eq)
                and then CVG.Same_Value
                           (Lt_Put (Tb, I0, I0 + 1, C) (I0 + 1) (I0).Lt, C.Lt);

   procedure Lemma_Lt_Node
     (Lo, Hi : Lt_Table; I0, Im, I1 : Red_Pos; C : Lt_Cell;
      A, B : Bit_Vector; Cx : CE.Context)
   with Ghost => Proof_Only, Global => null,
        Pre  => CE.Context_Ok (Cx) and then Ports_Ok (A, B, I0, I1)
                and then I1 > I0 + 1 and then Im = Mid (I0, I1),
        Post => (if Lt_Ok (Lo, I0, Im, A, B, Cx)
                   and then Lt_Ok (Hi, Im, I1, A, B, Cx)
                   and then Lt_Node_Ok (C, Lo (Im) (I0), Hi (I1) (Im), Cx)
                 then
                   Lt_Ok (Lt_Merge (Lo, Hi, I0, Im, I1, C), I0, I1, A, B,
                          Cx))
                and then CVG.Same_Value
                           (Lt_Merge (Lo, Hi, I0, Im, I1, C) (I1) (I0).Eq,
                            C.Eq)
                and then CVG.Same_Value
                           (Lt_Merge (Lo, Hi, I0, Im, I1, C) (I1) (I0).Lt,
                            C.Lt);

   --  The meaning at V. Bits_At: the bits I0 .. I1 - 1 of A are bits.
   --  Eq_Of: A and B agree there. Lt_Of: A is below B there, read with
   --  bit I1 - 1 the most significant: at some K, a is 0 and b is 1, and
   --  above K they agree.
   function Bits_At
     (A : Bit_Vector; I0, I1 : Red_Pos; V : SA.Element_Array)
      return Boolean
   is (for all I in I0 .. I1 - 1 => Is_B (CVG.EvalV (A (I), V)))
   with Ghost => Proof_Only, Global => null,
        Pre => CVG.Model_Fits and then I0 >= A'First
               and then (if I0 < I1 then I1 - 1 <= A'Last);

   function Eq_Of
     (A, B : Bit_Vector; I0, I1 : Red_Pos; V : SA.Element_Array)
      return Boolean
   is (for all I in I0 .. I1 - 1 =>
         B_Of (CVG.EvalV (A (I), V)) = B_Of (CVG.EvalV (B (I), V)))
   with Ghost => Proof_Only, Global => null,
        Pre => CVG.Model_Fits and then I0 >= A'First and then I0 >= B'First
               and then (if I0 < I1 then
                           I1 - 1 <= A'Last and then I1 - 1 <= B'Last);

   function Lt_At
     (A, B : Bit_Vector; K, I1 : Red_Pos; V : SA.Element_Array)
      return Boolean
   is (not B_Of (CVG.EvalV (A (K), V)) and then B_Of (CVG.EvalV (B (K), V))
       and then Eq_Of (A, B, K + 1, I1, V))
   with Ghost => Proof_Only, Global => null,
        Pre => CVG.Model_Fits and then K < I1
               and then K >= A'First and then K >= B'First
               and then K <= A'Last and then K <= B'Last
               and then I1 - 1 <= A'Last and then I1 - 1 <= B'Last;

   function Lt_Of
     (A, B : Bit_Vector; I0, I1 : Red_Pos; V : SA.Element_Array)
      return Boolean
   is (for some K in I0 .. I1 - 1 => Lt_At (A, B, K, I1, V))
   with Ghost => Proof_Only, Global => null,
        Pre => CVG.Model_Fits and then I0 >= A'First and then I0 >= B'First
               and then (if I0 < I1 then
                           I1 - 1 <= A'Last and then I1 - 1 <= B'Last);

   procedure Lemma_Eq_At
     (Tb : Eq_Table; I0, I1 : Red_Pos; A, B : Bit_Vector; Cx : CE.Context;
      V : SA.Element_Array)
   with Ghost => Proof_Only, Global => null,
        Pre  => CE.Context_Ok (Cx) and then Ports_Ok (A, B, I0, I1)
                and then Eq_Ok (Tb, I0, I1, A, B, Cx)
                and then Facts_At (Cx, V) and then CVG.Model_Fits
                and then Bits_At (A, I0, I1, V)
                and then Bits_At (B, I0, I1, V),
        Post => Is_B (CVG.EvalV (Tb (I1) (I0).R, V))
                and then B_Of (CVG.EvalV (Tb (I1) (I0).R, V))
                         = Eq_Of (A, B, I0, I1, V),
        Subprogram_Variant => (Decreases => I1 - I0);

   --  The step of a node of lt_reduce, on the meaning alone.
   procedure Lemma_Lt_Split
     (A, B : Bit_Vector; I0, Im, I1 : Red_Pos; V : SA.Element_Array)
   with Ghost => Proof_Only, Global => null,
        Pre  => CVG.Model_Fits and then I0 < Im and then Im < I1
                and then Ports_Ok (A, B, I0, I1),
        Post => Lt_Of (A, B, I0, I1, V)
                = (Lt_Of (A, B, Im, I1, V)
                   or else (Eq_Of (A, B, Im, I1, V)
                            and then Lt_Of (A, B, I0, Im, V)))
                and then not (Lt_Of (A, B, Im, I1, V)
                              and then Eq_Of (A, B, Im, I1, V))
                and then Eq_Of (A, B, I0, I1, V)
                         = (Eq_Of (A, B, I0, Im, V)
                            and then Eq_Of (A, B, Im, I1, V));

   procedure Lemma_Lt_At
     (Tb : Lt_Table; I0, I1 : Red_Pos; A, B : Bit_Vector; Cx : CE.Context;
      V : SA.Element_Array)
   with Ghost => Proof_Only, Global => null,
        Pre  => CE.Context_Ok (Cx) and then Ports_Ok (A, B, I0, I1)
                and then Lt_Ok (Tb, I0, I1, A, B, Cx)
                and then Facts_At (Cx, V) and then CVG.Model_Fits
                and then Bits_At (A, I0, I1, V)
                and then Bits_At (B, I0, I1, V),
        Post => Is_B (CVG.EvalV (Tb (I1) (I0).Eq, V))
                and then B_Of (CVG.EvalV (Tb (I1) (I0).Eq, V))
                         = Eq_Of (A, B, I0, I1, V)
                and then Is_B (CVG.EvalV (Tb (I1) (I0).Lt, V))
                and then B_Of (CVG.EvalV (Tb (I1) (I0).Lt, V))
                         = Lt_Of (A, B, I0, I1, V),
        Subprogram_Variant => (Decreases => I1 - I0);

   --  vbit, logic.h 778 to 784: bit I of N as a constant.
   function Bit_Set (N : Interfaces.Unsigned_64; I : Natural) return Boolean
   is (I < 64 and then (Interfaces.Shift_Right (N, I) and 1) = 1)
   with Ghost => Proof_Only, Global => null;

   function VBit_Of (N : Interfaces.Unsigned_64; I : Natural)
     return CVG.Value
   is (CVG.Const (if Bit_Set (N, I) then SA.One else SA.Zero))
   with Ghost => Proof_Only, Global => null;

   --  The constant's bits, as vbit gave them.
   function Const_Bits (B : Bit8; N : Interfaces.Unsigned_64) return Boolean
   is (for all I in 0 .. 7 => CVG.Same_Value (B (I), VBit_Of (N, I)))
   with Ghost => Proof_Only, Global => null;

   --  The prefix of the preimage (mdoc_hash.h 287 to 297), and bit T of
   --  byte P of the preimage: the prefix's constants, then the message's
   --  inputs.
   Prefix_Bytes : constant array (0 .. Prefix_Length - 1)
     of Interfaces.Unsigned_64 :=
     [16#84#, 16#6A#, 16#53#, 16#69#, 16#67#, 16#6E#, 16#61#,
      16#74#, 16#75#, 16#72#, 16#65#, 16#31#,
      16#43#, 16#A1#, 16#01#, 16#26#, 16#40#, 16#59#];

   function Byte_Val (P, T : Natural) return CVG.Value
   is (if P < Prefix_Length then VBit_Of (Prefix_Bytes (P), T)
       else CVG.Var (Public_Count + W_Message + 8 * (P - Prefix_Length)
                     + T))
   with Ghost => Proof_Only, Global => null,
        Pre => P < 64 * Max_Blocks and then T < 8;

   procedure Lemma_Const_Bits
     (B : Bit8; N : Interfaces.Unsigned_64; V : SA.Element_Array)
   with Ghost => Proof_Only, Global => null,
        Pre  => CVG.Model_Fits and then Const_Bits (B, N),
        Post => Bits_At (B, 0, 8, V)
                and then (for all I in 0 .. 7 =>
                            B_Of (CVG.EvalV (B (I), V)) = Bit_Set (N, I));

   --  veq, logic.h 925 to 932: A equals the constant N.
   type Veq_Rec is record
      B  : Bit8;
      Tb : Eq_Table;
   end record;

   function Veq_Ok
     (Q : Veq_Rec; A : Bit8; N : Interfaces.Unsigned_64; R : CVG.Value;
      Cx : CE.Context) return Boolean
   is (Const_Bits (Q.B, N)
       and then Eq_Ok (Q.Tb, 0, 8, A, Q.B, Cx)
       and then CVG.Same_Value (Q.Tb (8) (0).R, R))
   with Ghost => Proof_Only, Global => null,
        Pre => CE.Context_Ok (Cx);

   procedure Lemma_Veq_At
     (Q : Veq_Rec; A : Bit8; N : Interfaces.Unsigned_64; R : CVG.Value;
      Cx : CE.Context; V : SA.Element_Array)
   with Ghost => Proof_Only, Global => null,
        Pre  => CE.Context_Ok (Cx) and then Veq_Ok (Q, A, N, R, Cx)
                and then Facts_At (Cx, V) and then CVG.Model_Fits
                and then Bits_At (A, 0, 8, V),
        Post => Is_B (CVG.EvalV (R, V))
                and then B_Of (CVG.EvalV (R, V))
                         = (for all I in 0 .. 7 =>
                              B_Of (CVG.EvalV (A (I), V)) = Bit_Set (N, I));

   --  vleq, logic.h 952 to 956: A at most the constant N, as not (N < A).
   --  vlt, 934 to 937, is the lt of lt_reduce over the 8 bits.
   type Vleq_Rec is record
      B  : Bit8;
      Tb : Lt_Table;
      VT : CVG.Value;
      N  : Not_Rec;
   end record;

   function Vleq_Ok
     (Q : Vleq_Rec; A : Bit8; N : Interfaces.Unsigned_64; R : CVG.Value;
      Cx : CE.Context) return Boolean
   is (Const_Bits (Q.B, N)
       and then Lt_Ok (Q.Tb, 0, 8, Q.B, A, Cx)
       and then CVG.Same_Value (Q.Tb (8) (0).Lt, Q.VT)
       and then Not_Ok (Q.N, Q.VT, R))
   with Ghost => Proof_Only, Global => null,
        Pre => CE.Context_Ok (Cx);

   --  N below A at V: at some K, a is 1 and N's bit is 0, and above K
   --  they agree.
   function Above_At
     (A : Bit8; N : Interfaces.Unsigned_64; K : Natural;
      V : SA.Element_Array) return Boolean
   is (B_Of (CVG.EvalV (A (K), V)) and then not Bit_Set (N, K)
       and then (for all J in K + 1 .. 7 =>
                   B_Of (CVG.EvalV (A (J), V)) = Bit_Set (N, J)))
   with Ghost => Proof_Only, Global => null,
        Pre => CVG.Model_Fits and then K <= 7;

   function Above_Of
     (A : Bit8; N : Interfaces.Unsigned_64; V : SA.Element_Array)
      return Boolean
   is (for some K in 0 .. 7 => Above_At (A, N, K, V))
   with Ghost => Proof_Only, Global => null,
        Pre => CVG.Model_Fits;

   procedure Lemma_Vleq_At
     (Q : Vleq_Rec; A : Bit8; N : Interfaces.Unsigned_64; R : CVG.Value;
      Cx : CE.Context; V : SA.Element_Array)
   with Ghost => Proof_Only, Global => null,
        Pre  => CE.Context_Ok (Cx) and then Vleq_Ok (Q, A, N, R, Cx)
                and then Facts_At (Cx, V) and then CVG.Model_Fits
                and then Bits_At (A, 0, 8, V),
        Post => Is_B (CVG.EvalV (R, V))
                and then B_Of (CVG.EvalV (R, V)) = not Above_Of (A, N, V);

   No_Eq_Cell : constant Eq_Cell :=
     (VX | L | H | R => CVG.Zero_Value, N => No_Not, T => CE.No_Times)
   with Ghost => Proof_Only;

   No_Lt_Cell : constant Lt_Cell :=
     (VX | VNA | E0 | L0 | E1 | L1 | VT | Eq | Lt => CVG.Zero_Value,
      NE | NA => No_Not, TE | TL => CE.No_Times)
   with Ghost => Proof_Only;

   No_Veq : constant Veq_Rec :=
     (B  => [others => CVG.Zero_Value],
      Tb => [others => [others => No_Eq_Cell]])
   with Ghost => Proof_Only;

   No_Vleq : constant Vleq_Rec :=
     (B  => [others => CVG.Zero_Value],
      Tb => [others => [others => No_Lt_Cell]],
      VT => CVG.Zero_Value, N => No_Not)
   with Ghost => Proof_Only;

   -------------------------------------------------------------------
   --  The plucker (lib/circuits/logic/bit_plucker.h 104 to 170) and
   --  Polynomial::eval (lib/algebra/polynomial.h 36 to 67): the powers
   --  of an element, then the four bits as sums of the coefficients
   --  times the powers.
   -------------------------------------------------------------------

   subtype Pow_Index is Natural range 0 .. 15;
   subtype Pow_Step is Natural range 2 .. 15;
   subtype Pow_Upto is Natural range 0 .. 16;

   type Pow_Values is array (Pow_Index) of CVG.Value;
   type Pow_Times is array (Pow_Step) of CE.Times_Rec;

   --  powers_of_x, polynomial.h 36 to 51: the powers Xi of X, x^0 = 1,
   --  x^1 = x, and x^J = x^(J - J / 2) x^(J / 2), product J as Times
   --  ran it (T (J)). Read on its cells, so that the proofs can hide
   --  And_Ok and keep the products as they are.
   function Pow_Step_Ok
     (T : Pow_Times; Xi : Pow_Values; J : Pow_Step; Cx : CE.Context)
      return Boolean
   is (And_Ok (T (J), Xi (J - J / 2), Xi (J / 2), Xi (J), Cx))
   with Ghost => Proof_Only, Global => null,
        Pre => CE.Context_Ok (Cx);

   --  One product at V.
   procedure Lemma_Pow_Step_At
     (T : Pow_Times; Xi : Pow_Values; J : Pow_Step; Cx : CE.Context;
      V : SA.Element_Array)
   with Ghost => Proof_Only, Global => null,
        Pre  => CE.Context_Ok (Cx) and then Pow_Step_Ok (T, Xi, J, Cx)
                and then Facts_At (Cx, V),
        Post => CVG.Model_Fits
                and then
                SA.Same (CVG.EvalV (Xi (J), V),
                         GF2_128.Mul (CVG.EvalV (Xi (J - J / 2), V),
                                      CVG.EvalV (Xi (J / 2), V)));

   --  The products below J kept when product J is added: each reads
   --  only cells at or below its own index.
   function Pow_Below_Ok
     (T : Pow_Times; Xi : Pow_Values; J : Pow_Upto; Fresh : Boolean;
      Cx : CE.Context) return Boolean
   is (for all I in Pow_Step =>
         (if I < J and then (Fresh or else (I /= 2 and then I /= 4)) then
            Pow_Step_Ok (T, Xi, I, Cx)))
   with Ghost => Proof_Only, Global => null,
        Pre => CE.Context_Ok (Cx);

   --  Product J and power J put in place. The proofs read the updates
   --  through these functions, one term for the lemma and the code.
   function Times_Put
     (T : Pow_Times; J : Pow_Step; Tr : CE.Times_Rec) return Pow_Times
   is ([for I in Pow_Step => (if I = J then Tr else T (I))])
   with Ghost => Proof_Only, Global => null;

   function Values_Put
     (Xi : Pow_Values; J : Pow_Index; R : CVG.Value) return Pow_Values
   is ([for I in Pow_Index => (if I = J then R else Xi (I))])
   with Global => null;

   procedure Lemma_Pow_Frame
     (T : Pow_Times; Xi : Pow_Values; J : Pow_Step; Tr : CE.Times_Rec;
      R : CVG.Value; Fresh : Boolean; Cx : CE.Context)
   with Ghost => Proof_Only, Global => null,
        Pre  => CE.Context_Ok (Cx),
        Post => (if Pow_Below_Ok (T, Xi, J, Fresh, Cx)
                   and then And_Ok (Tr, Xi (J - J / 2), Xi (J / 2), R, Cx)
                 then
                   Pow_Below_Ok (Times_Put (T, J, Tr), Values_Put (Xi, J, R),
                                 J + 1, Fresh, Cx));

   --  No product below the first one computed.
   procedure Lemma_Pow_Empty
     (T : Pow_Times; Xi : Pow_Values; Fresh : Boolean; Cx : CE.Context)
   with Ghost => Proof_Only, Global => null,
        Pre  => CE.Context_Ok (Cx),
        Post => Pow_Below_Ok (T, Xi, 2, Fresh, Cx)
                and then
                (if not Fresh then Pow_Below_Ok (T, Xi, 3, Fresh, Cx));

   --  With Fresh False, products 2 and 4 are given: J passes them.
   procedure Lemma_Pow_Skip
     (T : Pow_Times; Xi : Pow_Values; J : Pow_Step; Cx : CE.Context)
   with Ghost => Proof_Only, Global => null,
        Pre  => CE.Context_Ok (Cx) and then (J = 2 or else J = 4),
        Post => (if Pow_Below_Ok (T, Xi, J, False, Cx) then
                   Pow_Below_Ok (T, Xi, J + 1, False, Cx));

   --  The powers of X. With Fresh False, x^2 and x^4 are given (the
   --  terms the first plucking of the element kept, read again by
   --  unpack), and only the other products are this instance's.
   function Powers_Ok
     (T : Pow_Times; Xi : Pow_Values; X : CVG.Value; Fresh : Boolean;
      Cx : CE.Context) return Boolean
   is (CVG.Same_Value (Xi (0), CVG.Const (SA.One))
       and then CVG.Same_Value (Xi (1), X)
       and then Pow_Below_Ok (T, Xi, 16, Fresh, Cx))
   with Ghost => Proof_Only, Global => null,
        Pre => CE.Context_Ok (Cx);

   --  e^A e^B = e^(A + B), the powers of Gadgets.Bits.
   procedure Lemma_Power_Mul (E : GF2_128.Element; A, B : Pow_Index)
   with Ghost => Proof_Only, Global => null,
        Pre  => A + B <= Pow_Index'Last,
        Post => SA.Same (GF2_128.Mul (Gadgets.Bits.Power (E, A),
                                      Gadgets.Bits.Power (E, B)),
                         Gadgets.Bits.Power (E, A + B)),
        Subprogram_Variant => (Decreases => B);

   --  At V, power J of the record is Power (e, J), e the value of X;
   --  with Fresh False, given so for x^2 and x^4.
   procedure Lemma_Powers_At
     (T : Pow_Times; Xi : Pow_Values; X : CVG.Value; Fresh : Boolean;
      Cx : CE.Context; V : SA.Element_Array)
   with Ghost => Proof_Only, Global => null,
        Pre  => CE.Context_Ok (Cx) and then Powers_Ok (T, Xi, X, Fresh, Cx)
                and then Facts_At (Cx, V)
                and then
                (Fresh
                 or else
                 (CVG.Model_Fits
                  and then SA.Same (CVG.EvalV (Xi (2), V),
                                    Gadgets.Bits.Power
                                      (CVG.EvalV (X, V), 2))
                  and then SA.Same (CVG.EvalV (Xi (4), V),
                                    Gadgets.Bits.Power
                                      (CVG.EvalV (X, V), 4)))),
        Post => CVG.Model_Fits
                and then
                (for all J in Pow_Index =>
                   SA.Same (CVG.EvalV (Xi (J), V),
                            Gadgets.Bits.Power (CVG.EvalV (X, V), J)));

   --  The four bits, P.eval (plucker_[k], e) for k < 4, bit_plucker.h
   --  140 to 151: from zero, add C (K, I) x^I for I from 0 to 15, each
   --  term as Scale ran it and each sum as Add ran it.
   type Pluck_Terms is array (Pow_Index) of CVG.Value;

   --  The terms of one bit.
   type Pluck_Row is record
      Pr  : Pluck_Terms;  --  the sum before term I
      Sc  : Pluck_Terms;  --  C (K, I) x^I
      Acc : Pluck_Terms;  --  the sum after term I
   end record;

   type Pluck_Rec is array (Gadgets.Bits.Pluck_Index) of Pluck_Row;

   No_Pluck_Row : constant Pluck_Row :=
     (Pr | Sc | Acc => [others => CVG.Zero_Value])
   with Ghost => Proof_Only;

   --  One term: Sc = C X, as Scale ran it, and Acc = Pr + Sc, as Add
   --  ran it. The proofs hide it and read it at V with the lemma below.
   function Pluck_Cell_Ok
     (Sc, Acc, Pr : CVG.Value; C : GF2_128.Element; X : CVG.Value)
      return Boolean
   is (CVG.Model_Fits
       and then CVG.Is_Scaled (Sc, C, X)
       and then CVG.Is_Sum (Acc, Pr, Sc))
   with Ghost => Proof_Only, Global => null;

   procedure Lemma_Pluck_Cell_At
     (Sc, Acc, Pr : CVG.Value; C : GF2_128.Element; X : CVG.Value;
      V : SA.Element_Array)
   with Ghost => Proof_Only, Global => null,
        Pre  => Pluck_Cell_Ok (Sc, Acc, Pr, C, X),
        Post => CVG.Model_Fits
                and then
                SA.Same (CVG.EvalV (Acc, V),
                         GF2_128.Add (CVG.EvalV (Pr, V),
                                      GF2_128.Mul (C, CVG.EvalV (X, V))));

   --  Term I of bit K: the cell, and its sum before it is the sum after
   --  the term before, or zero.
   function Pluck_Term_Ok
     (Rw : Pluck_Row; C : Gadgets.Bits.Coefficients; Xi : Pow_Values;
      K : Gadgets.Bits.Pluck_Index; I : Pow_Index) return Boolean
   is (Pluck_Cell_Ok (Rw.Sc (I), Rw.Acc (I), Rw.Pr (I), C (K, I), Xi (I))
       and then
       CVG.Same_Value (Rw.Pr (I),
                       (if I = 0 then CVG.Const (SA.Zero)
                        else Rw.Acc (I - 1))))
   with Ghost => Proof_Only, Global => null;

   --  The row of bit K. The proofs that only carry it hide it.
   function Pluck_Row_Ok
     (Rw : Pluck_Row; C : Gadgets.Bits.Coefficients; Xi : Pow_Values;
      K : Gadgets.Bits.Pluck_Index) return Boolean
   is (CVG.Model_Fits
       and then (for all I in Pow_Index => Pluck_Term_Ok (Rw, C, Xi, K, I)))
   with Ghost => Proof_Only, Global => null;

   --  The terms below I of the row of bit K.
   function Row_Below_Ok
     (Rw : Pluck_Row; C : Gadgets.Bits.Coefficients; Xi : Pow_Values;
      K : Gadgets.Bits.Pluck_Index; I : Pow_Upto) return Boolean
   is (for all I2 in Pow_Index =>
         (if I2 < I then Pluck_Term_Ok (Rw, C, Xi, K, I2)))
   with Ghost => Proof_Only, Global => null;

   --  The terms below I kept when term I is added: each reads only
   --  cells at or below its own index.
   --  Term I of a row put in place.
   function Row_Put
     (Rw : Pluck_Row; I : Pow_Index; P, S, A : CVG.Value) return Pluck_Row
   is ((Pr  => [for I2 in Pow_Index => (if I2 = I then P else Rw.Pr (I2))],
        Sc  => [for I2 in Pow_Index => (if I2 = I then S else Rw.Sc (I2))],
        Acc => [for I2 in Pow_Index =>
                  (if I2 = I then A else Rw.Acc (I2))]))
   with Ghost => Proof_Only, Global => null;

   procedure Lemma_Row_Frame
     (Rw : Pluck_Row; C : Gadgets.Bits.Coefficients; Xi : Pow_Values;
      K : Gadgets.Bits.Pluck_Index; I : Pow_Index; P, S, A : CVG.Value)
   with Ghost => Proof_Only, Global => null,
        Post => (if Row_Below_Ok (Rw, C, Xi, K, I)
                   and then Pluck_Cell_Ok (S, A, P, C (K, I), Xi (I))
                   and then
                   CVG.Same_Value (P, (if I = 0 then CVG.Const (SA.Zero)
                                       else Rw.Acc (I - 1)))
                 then
                   Row_Below_Ok (Row_Put (Rw, I, P, S, A), C, Xi, K, I + 1));

   procedure Lemma_Row_Empty
     (Rw : Pluck_Row; C : Gadgets.Bits.Coefficients; Xi : Pow_Values;
      K : Gadgets.Bits.Pluck_Index)
   with Ghost => Proof_Only, Global => null,
        Post => Row_Below_Ok (Rw, C, Xi, K, 0);

   procedure Lemma_Row_Full
     (Rw : Pluck_Row; C : Gadgets.Bits.Coefficients; Xi : Pow_Values;
      K : Gadgets.Bits.Pluck_Index)
   with Ghost => Proof_Only, Global => null,
        Post => (if CVG.Model_Fits and then Row_Below_Ok (Rw, C, Xi, K, 16)
                 then Pluck_Row_Ok (Rw, C, Xi, K));

   function Pluck_Ok
     (Q : Pluck_Rec; C : Gadgets.Bits.Coefficients; Xi : Pow_Values;
      Out_Bits : Bit_Vector) return Boolean
   is (CVG.Model_Fits
       and then Out_Bits'First = 0 and then Out_Bits'Last = 3
       and then
       (for all K in Gadgets.Bits.Pluck_Index =>
          Pluck_Row_Ok (Q (K), C, Xi, K)
          and then CVG.Same_Value (Out_Bits (K), Q (K).Acc (15))))
   with Ghost => Proof_Only, Global => null;

   --  At V, the row's last sum is the plucking polynomial K at e.
   --  Term I of a row, read from the row's predicate.
   procedure Lemma_Pluck_Term_Of
     (Rw : Pluck_Row; C : Gadgets.Bits.Coefficients; Xi : Pow_Values;
      K : Gadgets.Bits.Pluck_Index; I : Pow_Index)
   with Ghost => Proof_Only, Global => null,
        Pre  => Pluck_Row_Ok (Rw, C, Xi, K),
        Post => CVG.Model_Fits
                and then Pluck_Term_Ok (Rw, C, Xi, K, I);

   procedure Lemma_Pluck_Row_At
     (Rw : Pluck_Row; C : Gadgets.Bits.Coefficients; Xi : Pow_Values;
      K : Gadgets.Bits.Pluck_Index; E : GF2_128.Element;
      V : SA.Element_Array)
   with Ghost => Proof_Only, Global => null,
        Pre  => Pluck_Row_Ok (Rw, C, Xi, K)
                and then
                (for all J in Pow_Index =>
                   SA.Same (CVG.EvalV (Xi (J), V),
                            Gadgets.Bits.Power (E, J))),
        Post => SA.Same (CVG.EvalV (Rw.Acc (15), V),
                         Gadgets.Bits.Pluck (C, K, E));

   --  An element plucked: its powers, their products, its four bits.
   type Elem_Rec is record
      Xi : Pow_Values;
      T  : Pow_Times;
      Q  : Pluck_Rec;
   end record;

   function Elem_Ok
     (R : Elem_Rec; X : CVG.Value; Fresh : Boolean;
      C : Gadgets.Bits.Coefficients; Out_Bits : Bit_Vector;
      Cx : CE.Context) return Boolean
   is (Powers_Ok (R.T, R.Xi, X, Fresh, Cx)
       and then Pluck_Ok (R.Q, C, R.Xi, Out_Bits))
   with Ghost => Proof_Only, Global => null,
        Pre => CE.Context_Ok (Cx);

   --  At V, the bits are the plucking polynomials at e:
   --  Gadgets.Bits.Pluck (C, K, e).
   procedure Lemma_Pluck_At
     (Q : Pluck_Rec; C : Gadgets.Bits.Coefficients; Xi : Pow_Values;
      Out_Bits : Bit_Vector; E : GF2_128.Element; V : SA.Element_Array)
   with Ghost => Proof_Only, Global => null,
        Pre  => Pluck_Ok (Q, C, Xi, Out_Bits)
                and then
                (for all J in Pow_Index =>
                   SA.Same (CVG.EvalV (Xi (J), V),
                            Gadgets.Bits.Power (E, J))),
        Post => (for all K in Gadgets.Bits.Pluck_Index =>
                   SA.Same (CVG.EvalV (Out_Bits (K), V),
                            Gadgets.Bits.Pluck (C, K, E)));

   --  A product of values of at most one term has at most one term: a
   --  scaling or a product of single terms is a single term or zero,
   --  and a binding point replaces a value by its variable or keeps it.
   --  So the term the first plucking kept of x^2 and x^4 is the whole
   --  value, which unpack reads again.
   procedure Lemma_Times_Single (Tr : CE.Times_Rec; Cx : CE.Context)
   with Ghost => Proof_Only, Global => null,
        Pre  => CE.Context_Ok (Cx) and then CE.Times_Ok (Tr, Cx)
                and then Tr.X.N <= 1 and then Tr.Y.N <= 1,
        Post => Tr.R.N <= 1;

   --  The positions of the bits of a word, 0 to 32, and an element at
   --  each.
   subtype Fac_Pos is Natural range 0 .. 32;
   type Factor_Array is array (Fac_Pos) of GF2_128.Element;

   -------------------------------------------------------------------
   --  as_field_element, bit_adder.h 107 to 113: the product over the
   --  bits I0 .. I1 - 1 of a word of the factors mux (v_i, x^(2^i), 1)
   --  = x^(2^i) v_i + (1 - v_i), by halves, as eq_reduce: a table of
   --  cells by range, row I1, column I0.
   -------------------------------------------------------------------

   function Fmid (I0, I1 : Fac_Pos) return Fac_Pos is (I0 + (I1 - I0) / 2)
   with Ghost => Proof_Only, Global => null, Pre => I0 <= I1;

   --  A range of bits of the word, not empty.
   function Port_Ok (A : Bit_Vector; I0, I1 : Fac_Pos) return Boolean
   is (I0 < I1 and then I0 >= A'First and then I1 - 1 <= A'Last)
   with Ghost => Proof_Only, Global => null;

   --  A leaf: Cif = x^(2^i) v, Ng = -1 v and Ciff = 1 + Ng (Sub), R =
   --  Cif + Ciff. A node: the product of the halves.
   type Afe_Cell is record
      Cif, Ng, Ciff : CVG.Value;
      T             : CE.Times_Rec;
      L, H          : CVG.Value;
      R             : CVG.Value;
   end record;

   No_Afe_Cell : constant Afe_Cell :=
     (Cif | Ng | Ciff | L | H | R => CVG.Zero_Value, T => CE.No_Times)
   with Ghost => Proof_Only;

   type Afe_Row is array (Fac_Pos) of Afe_Cell;
   type Afe_Table is array (Fac_Pos) of Afe_Row;

   function Afe_Set (R : Afe_Row; I : Fac_Pos; C : Afe_Cell) return Afe_Row
   is ([for J in Fac_Pos => (if J = I then C else R (J))])
   with Ghost => Proof_Only, Global => null;

   --  The cell C of the leaf of bit I, on the bit B.
   function Afe_Leaf_Ok (C : Afe_Cell; I : Fac_Pos; B : CVG.Value)
     return Boolean
   is (CVG.Model_Fits and then I < 32
       and then CVG.Is_Scaled (C.Cif, Gadgets.Words.Alpha_2 (I), B)
       and then CVG.Is_Scaled (C.Ng, SA.Neg (SA.One), B)
       and then CVG.Is_Sum (C.Ciff, CVG.Const (SA.One), C.Ng)
       and then CVG.Is_Sum (C.R, C.Cif, C.Ciff))
   with Ghost => Proof_Only, Global => null;

   --  The cell C of a node, on the cells Lo and Hi of its halves: the
   --  product of their values (And_Ok reads a product, as land).
   function Afe_Node_Ok
     (C, Lo, Hi : Afe_Cell; Cx : CE.Context) return Boolean
   is (CVG.Same_Value (Lo.R, C.L) and then CVG.Same_Value (Hi.R, C.H)
       and then And_Ok (C.T, C.L, C.H, C.R, Cx))
   with Ghost => Proof_Only, Global => null, Pre => CE.Context_Ok (Cx);

   function Afe_Ok
     (Tb : Afe_Table; I0, I1 : Fac_Pos; A : Bit_Vector; Cx : CE.Context)
      return Boolean
   is (if I1 = I0 + 1 then
         Afe_Leaf_Ok (Tb (I1) (I0), I0, A (I0))
       else
         Afe_Ok (Tb, I0, Fmid (I0, I1), A, Cx)
         and then Afe_Ok (Tb, Fmid (I0, I1), I1, A, Cx)
         and then Afe_Node_Ok (Tb (I1) (I0), Tb (Fmid (I0, I1)) (I0),
                              Tb (I1) (Fmid (I0, I1)), Cx))
   with Ghost => Proof_Only, Global => null,
        Pre => CE.Context_Ok (Cx) and then Port_Ok (A, I0, I1),
        Subprogram_Variant => (Decreases => I1 - I0);

   --  One step of Afe_Ok. The proofs that join two halves hide the body
   --  of Afe_Ok, which the provers would otherwise unfold without end,
   --  and take the steps they need from this lemma.
   procedure Lemma_Afe_Step
     (Tb : Afe_Table; I0, I1 : Fac_Pos; A : Bit_Vector; Cx : CE.Context)
   with Ghost => Proof_Only, Global => null,
        Pre  => CE.Context_Ok (Cx) and then Port_Ok (A, I0, I1),
        Post =>
          Afe_Ok (Tb, I0, I1, A, Cx)
          = (if I1 = I0 + 1 then
               Afe_Leaf_Ok (Tb (I1) (I0), I0, A (I0))
             else
               Afe_Ok (Tb, I0, Fmid (I0, I1), A, Cx)
               and then Afe_Ok (Tb, Fmid (I0, I1), I1, A, Cx)
               and then Afe_Node_Ok (Tb (I1) (I0), Tb (Fmid (I0, I1)) (I0),
                                    Tb (I1) (Fmid (I0, I1)), Cx));

   --  The table of a node: the rows up to Im from the first half's
   --  table Lo, the others from the second's, Hi, with the node's cell C.
   function Afe_Merge
     (Lo, Hi : Afe_Table; I0, Im, I1 : Fac_Pos; C : Afe_Cell) return Afe_Table
   is ([for J in Fac_Pos =>
          (if J <= Im then Lo (J)
           elsif J = I1 then Afe_Set (Hi (J), I0, C)
           else Hi (J))])
   with Ghost => Proof_Only, Global => null;

   procedure Lemma_Afe_Lo
     (Lo, Hi : Afe_Table; I0, Im, I1 : Fac_Pos; C : Afe_Cell;
      J0, J1 : Fac_Pos; A : Bit_Vector; Cx : CE.Context)
   with Ghost => Proof_Only, Global => null,
        Pre  => CE.Context_Ok (Cx) and then Port_Ok (A, J0, J1)
                and then J1 <= Im and then Im < I1,
        Post => (if Afe_Ok (Lo, J0, J1, A, Cx) then
                   Afe_Ok (Afe_Merge (Lo, Hi, I0, Im, I1, C), J0, J1, A,
                          Cx)),
        Subprogram_Variant => (Decreases => J1 - J0);

   procedure Lemma_Afe_Hi
     (Lo, Hi : Afe_Table; I0, Im, I1 : Fac_Pos; C : Afe_Cell;
      J0, J1 : Fac_Pos; A : Bit_Vector; Cx : CE.Context)
   with Ghost => Proof_Only, Global => null,
        Pre  => CE.Context_Ok (Cx) and then Port_Ok (A, J0, J1)
                and then I0 < Im and then Im <= J0 and then J1 <= I1,
        Post => (if Afe_Ok (Hi, J0, J1, A, Cx) then
                   Afe_Ok (Afe_Merge (Lo, Hi, I0, Im, I1, C), J0, J1, A,
                          Cx)),
        Subprogram_Variant => (Decreases => J1 - J0);

   --  The cells of the merged table that the proofs read, one lemma
   --  each, in a context without the recursion: in the second half's
   --  ranges the cells are those of Hi (row I1 changes only at column
   --  I0, below them); at the node, its cell is C and its halves' cells
   --  are those of Lo and Hi.
   procedure Lemma_Afe_Hi_Cells
     (Lo, Hi : Afe_Table; I0, Im, I1 : Fac_Pos; C : Afe_Cell;
      J0, J1 : Fac_Pos; A : Bit_Vector; Cx : CE.Context)
   with Ghost => Proof_Only, Global => null,
        Pre  => CE.Context_Ok (Cx) and then Port_Ok (A, J0, J1)
                and then I0 < Im and then Im <= J0 and then J1 <= I1,
        Post =>
          (if J1 = J0 + 1 then
             Afe_Leaf_Ok (Afe_Merge (Lo, Hi, I0, Im, I1, C) (J1) (J0),
                         J0, A (J0))
             = Afe_Leaf_Ok (Hi (J1) (J0), J0, A (J0))
           else
             Afe_Node_Ok
               (Afe_Merge (Lo, Hi, I0, Im, I1, C) (J1) (J0),
                Afe_Merge (Lo, Hi, I0, Im, I1, C) (Fmid (J0, J1)) (J0),
                Afe_Merge (Lo, Hi, I0, Im, I1, C) (J1) (Fmid (J0, J1)), Cx)
             = Afe_Node_Ok (Hi (J1) (J0), Hi (Fmid (J0, J1)) (J0),
                           Hi (J1) (Fmid (J0, J1)), Cx));

   procedure Lemma_Afe_Node_Cells
     (Lo, Hi : Afe_Table; I0, Im, I1 : Fac_Pos; C : Afe_Cell;
      Cx : CE.Context)
   with Ghost => Proof_Only, Global => null,
        Pre  => CE.Context_Ok (Cx) and then I0 < Im and then Im < I1,
        Post =>
          Afe_Node_Ok
            (Afe_Merge (Lo, Hi, I0, Im, I1, C) (I1) (I0),
             Afe_Merge (Lo, Hi, I0, Im, I1, C) (Im) (I0),
             Afe_Merge (Lo, Hi, I0, Im, I1, C) (I1) (Im), Cx)
          = Afe_Node_Ok (C, Lo (Im) (I0), Hi (I1) (Im), Cx)
          and then CVG.Same_Value
                     (Afe_Merge (Lo, Hi, I0, Im, I1, C) (I1) (I0).R,
                      C.R);

   --  The table of a leaf: Tb with the cell C at (I0, I1).
   function Afe_Put
     (Tb : Afe_Table; I0, I1 : Fac_Pos; C : Afe_Cell) return Afe_Table
   is ([for J in Fac_Pos =>
          (if J = I1 then Afe_Set (Tb (J), I0, C) else Tb (J))])
   with Ghost => Proof_Only, Global => null;

   --  The templates' last steps, out of the context of Run: a leaf, and
   --  a node from its halves.
   procedure Lemma_Afe_Leaf
     (Tb : Afe_Table; I0 : Fac_Pos; C : Afe_Cell; A : Bit_Vector;
      Cx : CE.Context)
   with Ghost => Proof_Only, Global => null,
        Pre  => CE.Context_Ok (Cx) and then I0 < Fac_Pos'Last
                and then Port_Ok (A, I0, I0 + 1),
        Post => (if Afe_Leaf_Ok (C, I0, A (I0)) then
                   Afe_Ok (Afe_Put (Tb, I0, I0 + 1, C), I0, I0 + 1, A,
                          Cx))
                and then CVG.Same_Value
                           (Afe_Put (Tb, I0, I0 + 1, C) (I0 + 1) (I0).R, C.R);

   procedure Lemma_Afe_Node
     (Lo, Hi : Afe_Table; I0, Im, I1 : Fac_Pos; C : Afe_Cell;
      A : Bit_Vector; Cx : CE.Context)
   with Ghost => Proof_Only, Global => null,
        Pre  => CE.Context_Ok (Cx) and then Port_Ok (A, I0, I1)
                and then I1 > I0 + 1 and then Im = Fmid (I0, I1),
        Post => (if Afe_Ok (Lo, I0, Im, A, Cx)
                   and then Afe_Ok (Hi, Im, I1, A, Cx)
                   and then Afe_Node_Ok (C, Lo (Im) (I0), Hi (I1) (Im), Cx)
                 then
                   Afe_Ok (Afe_Merge (Lo, Hi, I0, Im, I1, C), I0, I1, A,
                          Cx))
                and then CVG.Same_Value
                           (Afe_Merge (Lo, Hi, I0, Im, I1, C) (I1) (I0).R,
                            C.R);

   -------------------------------------------------------------------
   --  add (vector), bit_adder.h 121 to 124: the product of the words'
   --  elements, by halves. A leaf is as_field_element of one word, with
   --  its table; a node is the product of the halves.
   -------------------------------------------------------------------

   --  A range of words of the list, not empty.
   function Words_Ok (L : Word_Array; I0, I1 : Red_Pos) return Boolean
   is (I0 < I1 and then I0 >= L'First and then I1 - 1 <= L'Last)
   with Ghost => Proof_Only, Global => null;

   type Add_Cell is record
      Afe  : Afe_Table;
      T    : CE.Times_Rec;
      L, H : CVG.Value;
      R    : CVG.Value;
   end record;

   No_Add_Cell : constant Add_Cell :=
     (Afe => [others => [others => No_Afe_Cell]], T => CE.No_Times,
      L | H | R => CVG.Zero_Value)
   with Ghost => Proof_Only;

   type Add_Row is array (Red_Pos) of Add_Cell;
   type Add_Table is array (Red_Pos) of Add_Row;

   function Add_Set (R : Add_Row; I : Red_Pos; C : Add_Cell) return Add_Row
   is ([for J in Red_Pos => (if J = I then C else R (J))])
   with Ghost => Proof_Only, Global => null;

   --  The cell C of the leaf of the word W.
   function Add_Leaf_Ok
     (C : Add_Cell; W : Word; Cx : CE.Context) return Boolean
   is (Afe_Ok (C.Afe, 0, 32, W, Cx)
       and then CVG.Same_Value (C.Afe (32) (0).R, C.R))
   with Ghost => Proof_Only, Global => null, Pre => CE.Context_Ok (Cx);

   --  The cell C of a node, on the cells Lo and Hi of its halves: the
   --  product of their values (And_Ok reads a product, as land).
   function Add_Node_Ok
     (C, Lo, Hi : Add_Cell; Cx : CE.Context) return Boolean
   is (CVG.Same_Value (Lo.R, C.L) and then CVG.Same_Value (Hi.R, C.H)
       and then And_Ok (C.T, C.L, C.H, C.R, Cx))
   with Ghost => Proof_Only, Global => null, Pre => CE.Context_Ok (Cx);

   function Add_Ok
     (Tb : Add_Table; I0, I1 : Red_Pos; L : Word_Array; Cx : CE.Context)
      return Boolean
   is (if I1 = I0 + 1 then
         Add_Leaf_Ok (Tb (I1) (I0), L (I0), Cx)
       else
         Add_Ok (Tb, I0, Mid (I0, I1), L, Cx)
         and then Add_Ok (Tb, Mid (I0, I1), I1, L, Cx)
         and then Add_Node_Ok (Tb (I1) (I0), Tb (Mid (I0, I1)) (I0),
                              Tb (I1) (Mid (I0, I1)), Cx))
   with Ghost => Proof_Only, Global => null,
        Pre => CE.Context_Ok (Cx) and then Words_Ok (L, I0, I1),
        Subprogram_Variant => (Decreases => I1 - I0);

   --  One step of Add_Ok. The proofs that join two halves hide the body
   --  of Add_Ok, which the provers would otherwise unfold without end,
   --  and take the steps they need from this lemma.
   procedure Lemma_Add_Step
     (Tb : Add_Table; I0, I1 : Red_Pos; L : Word_Array; Cx : CE.Context)
   with Ghost => Proof_Only, Global => null,
        Pre  => CE.Context_Ok (Cx) and then Words_Ok (L, I0, I1),
        Post =>
          Add_Ok (Tb, I0, I1, L, Cx)
          = (if I1 = I0 + 1 then
               Add_Leaf_Ok (Tb (I1) (I0), L (I0), Cx)
             else
               Add_Ok (Tb, I0, Mid (I0, I1), L, Cx)
               and then Add_Ok (Tb, Mid (I0, I1), I1, L, Cx)
               and then Add_Node_Ok (Tb (I1) (I0), Tb (Mid (I0, I1)) (I0),
                                    Tb (I1) (Mid (I0, I1)), Cx));

   --  The table of a node: the rows up to Im from the first half's
   --  table Lo, the others from the second's, Hi, with the node's cell C.
   function Add_Merge
     (Lo, Hi : Add_Table; I0, Im, I1 : Red_Pos; C : Add_Cell) return Add_Table
   is ([for J in Red_Pos =>
          (if J <= Im then Lo (J)
           elsif J = I1 then Add_Set (Hi (J), I0, C)
           else Hi (J))])
   with Ghost => Proof_Only, Global => null;

   procedure Lemma_Add_Lo
     (Lo, Hi : Add_Table; I0, Im, I1 : Red_Pos; C : Add_Cell;
      J0, J1 : Red_Pos; L : Word_Array; Cx : CE.Context)
   with Ghost => Proof_Only, Global => null,
        Pre  => CE.Context_Ok (Cx) and then Words_Ok (L, J0, J1)
                and then J1 <= Im and then Im < I1,
        Post => (if Add_Ok (Lo, J0, J1, L, Cx) then
                   Add_Ok (Add_Merge (Lo, Hi, I0, Im, I1, C), J0, J1, L,
                          Cx)),
        Subprogram_Variant => (Decreases => J1 - J0);

   procedure Lemma_Add_Hi
     (Lo, Hi : Add_Table; I0, Im, I1 : Red_Pos; C : Add_Cell;
      J0, J1 : Red_Pos; L : Word_Array; Cx : CE.Context)
   with Ghost => Proof_Only, Global => null,
        Pre  => CE.Context_Ok (Cx) and then Words_Ok (L, J0, J1)
                and then I0 < Im and then Im <= J0 and then J1 <= I1,
        Post => (if Add_Ok (Hi, J0, J1, L, Cx) then
                   Add_Ok (Add_Merge (Lo, Hi, I0, Im, I1, C), J0, J1, L,
                          Cx)),
        Subprogram_Variant => (Decreases => J1 - J0);

   --  The cells of the merged table that the proofs read, one lemma
   --  each, in a context without the recursion: in the second half's
   --  ranges the cells are those of Hi (row I1 changes only at column
   --  I0, below them); at the node, its cell is C and its halves' cells
   --  are those of Lo and Hi.
   procedure Lemma_Add_Hi_Cells
     (Lo, Hi : Add_Table; I0, Im, I1 : Red_Pos; C : Add_Cell;
      J0, J1 : Red_Pos; L : Word_Array; Cx : CE.Context)
   with Ghost => Proof_Only, Global => null,
        Pre  => CE.Context_Ok (Cx) and then Words_Ok (L, J0, J1)
                and then I0 < Im and then Im <= J0 and then J1 <= I1,
        Post =>
          (if J1 = J0 + 1 then
             Add_Leaf_Ok (Add_Merge (Lo, Hi, I0, Im, I1, C) (J1) (J0),
                         L (J0), Cx)
             = Add_Leaf_Ok (Hi (J1) (J0), L (J0), Cx)
           else
             Add_Node_Ok
               (Add_Merge (Lo, Hi, I0, Im, I1, C) (J1) (J0),
                Add_Merge (Lo, Hi, I0, Im, I1, C) (Mid (J0, J1)) (J0),
                Add_Merge (Lo, Hi, I0, Im, I1, C) (J1) (Mid (J0, J1)), Cx)
             = Add_Node_Ok (Hi (J1) (J0), Hi (Mid (J0, J1)) (J0),
                           Hi (J1) (Mid (J0, J1)), Cx));

   procedure Lemma_Add_Node_Cells
     (Lo, Hi : Add_Table; I0, Im, I1 : Red_Pos; C : Add_Cell;
      Cx : CE.Context)
   with Ghost => Proof_Only, Global => null,
        Pre  => CE.Context_Ok (Cx) and then I0 < Im and then Im < I1,
        Post =>
          Add_Node_Ok
            (Add_Merge (Lo, Hi, I0, Im, I1, C) (I1) (I0),
             Add_Merge (Lo, Hi, I0, Im, I1, C) (Im) (I0),
             Add_Merge (Lo, Hi, I0, Im, I1, C) (I1) (Im), Cx)
          = Add_Node_Ok (C, Lo (Im) (I0), Hi (I1) (Im), Cx)
          and then CVG.Same_Value
                     (Add_Merge (Lo, Hi, I0, Im, I1, C) (I1) (I0).R,
                      C.R);

   --  The table of a leaf: Tb with the cell C at (I0, I1).
   function Add_Put
     (Tb : Add_Table; I0, I1 : Red_Pos; C : Add_Cell) return Add_Table
   is ([for J in Red_Pos =>
          (if J = I1 then Add_Set (Tb (J), I0, C) else Tb (J))])
   with Ghost => Proof_Only, Global => null;

   --  The templates' last steps, out of the context of Run: a leaf, and
   --  a node from its halves.
   procedure Lemma_Add_Leaf
     (Tb : Add_Table; I0 : Red_Pos; C : Add_Cell; L : Word_Array;
      Cx : CE.Context)
   with Ghost => Proof_Only, Global => null,
        Pre  => CE.Context_Ok (Cx) and then I0 < Red_Pos'Last
                and then Words_Ok (L, I0, I0 + 1),
        Post => (if Add_Leaf_Ok (C, L (I0), Cx) then
                   Add_Ok (Add_Put (Tb, I0, I0 + 1, C), I0, I0 + 1, L,
                          Cx))
                and then CVG.Same_Value
                           (Add_Put (Tb, I0, I0 + 1, C) (I0 + 1) (I0).R, C.R);

   procedure Lemma_Add_Node
     (Lo, Hi : Add_Table; I0, Im, I1 : Red_Pos; C : Add_Cell;
      L : Word_Array; Cx : CE.Context)
   with Ghost => Proof_Only, Global => null,
        Pre  => CE.Context_Ok (Cx) and then Words_Ok (L, I0, I1)
                and then I1 > I0 + 1 and then Im = Mid (I0, I1),
        Post => (if Add_Ok (Lo, I0, Im, L, Cx)
                   and then Add_Ok (Hi, Im, I1, L, Cx)
                   and then Add_Node_Ok (C, Lo (Im) (I0), Hi (I1) (Im), Cx)
                 then
                   Add_Ok (Add_Merge (Lo, Hi, I0, Im, I1, C), I0, I1, L,
                          Cx))
                and then CVG.Same_Value
                           (Add_Merge (Lo, Hi, I0, Im, I1, C) (I1) (I0).R,
                            C.R);

   -------------------------------------------------------------------
   --  The factors of assert_eqmod, bit_adder.h 127 to 140: over I0 ..
   --  I1 - 1 the product of b - p_i aa, p_i = (x^(2^32))^i, by halves.
   --  A leaf: T = p_i aa, Ng = -1 T and R = b + Ng (Sub); a node: the
   --  product of the halves.
   -------------------------------------------------------------------

   --  A range of factors, not empty: at most 7 (Gadgets.Words).
   function Terms_Ok (I0, I1 : Red_Pos) return Boolean
   is (I0 < I1 and then I1 <= Gadgets.Words.Max_Terms)
   with Ghost => Proof_Only, Global => null;

   type Eqm_Cell is record
      T, Ng : CVG.Value;
      P     : CE.Times_Rec;
      L, H  : CVG.Value;
      R     : CVG.Value;
   end record;

   No_Eqm_Cell : constant Eqm_Cell :=
     (T | Ng | L | H | R => CVG.Zero_Value, P => CE.No_Times)
   with Ghost => Proof_Only;

   type Eqm_Row is array (Red_Pos) of Eqm_Cell;
   type Eqm_Table is array (Red_Pos) of Eqm_Row;

   function Eqm_Set (R : Eqm_Row; I : Red_Pos; C : Eqm_Cell) return Eqm_Row
   is ([for J in Red_Pos => (if J = I then C else R (J))])
   with Ghost => Proof_Only, Global => null;

   --  The cell C of the leaf of factor I, on b and aa.
   function Eqm_Leaf_Ok
     (C : Eqm_Cell; I : Red_Pos; B, AA : CVG.Value) return Boolean
   is (CVG.Model_Fits and then I < Gadgets.Words.Max_Terms
       and then CVG.Is_Scaled (C.T, Gadgets.Words.Shift (I), AA)
       and then CVG.Is_Scaled (C.Ng, SA.Neg (SA.One), C.T)
       and then CVG.Is_Sum (C.R, B, C.Ng))
   with Ghost => Proof_Only, Global => null;

   --  The cell C of a node, on the cells Lo and Hi of its halves: the
   --  product of their values (And_Ok reads a product, as land).
   function Eqm_Node_Ok
     (C, Lo, Hi : Eqm_Cell; Cx : CE.Context) return Boolean
   is (CVG.Same_Value (Lo.R, C.L) and then CVG.Same_Value (Hi.R, C.H)
       and then And_Ok (C.P, C.L, C.H, C.R, Cx))
   with Ghost => Proof_Only, Global => null, Pre => CE.Context_Ok (Cx);

   function Eqm_Ok
     (Tb : Eqm_Table; I0, I1 : Red_Pos; B, AA : CVG.Value; Cx : CE.Context)
      return Boolean
   is (if I1 = I0 + 1 then
         Eqm_Leaf_Ok (Tb (I1) (I0), I0, B, AA)
       else
         Eqm_Ok (Tb, I0, Mid (I0, I1), B, AA, Cx)
         and then Eqm_Ok (Tb, Mid (I0, I1), I1, B, AA, Cx)
         and then Eqm_Node_Ok (Tb (I1) (I0), Tb (Mid (I0, I1)) (I0),
                              Tb (I1) (Mid (I0, I1)), Cx))
   with Ghost => Proof_Only, Global => null,
        Pre => CE.Context_Ok (Cx) and then Terms_Ok (I0, I1),
        Subprogram_Variant => (Decreases => I1 - I0);

   --  One step of Eqm_Ok. The proofs that join two halves hide the body
   --  of Eqm_Ok, which the provers would otherwise unfold without end,
   --  and take the steps they need from this lemma.
   procedure Lemma_Eqm_Step
     (Tb : Eqm_Table; I0, I1 : Red_Pos; B, AA : CVG.Value; Cx : CE.Context)
   with Ghost => Proof_Only, Global => null,
        Pre  => CE.Context_Ok (Cx) and then Terms_Ok (I0, I1),
        Post =>
          Eqm_Ok (Tb, I0, I1, B, AA, Cx)
          = (if I1 = I0 + 1 then
               Eqm_Leaf_Ok (Tb (I1) (I0), I0, B, AA)
             else
               Eqm_Ok (Tb, I0, Mid (I0, I1), B, AA, Cx)
               and then Eqm_Ok (Tb, Mid (I0, I1), I1, B, AA, Cx)
               and then Eqm_Node_Ok (Tb (I1) (I0), Tb (Mid (I0, I1)) (I0),
                                    Tb (I1) (Mid (I0, I1)), Cx));

   --  The table of a node: the rows up to Im from the first half's
   --  table Lo, the others from the second's, Hi, with the node's cell C.
   function Eqm_Merge
     (Lo, Hi : Eqm_Table; I0, Im, I1 : Red_Pos; C : Eqm_Cell) return Eqm_Table
   is ([for J in Red_Pos =>
          (if J <= Im then Lo (J)
           elsif J = I1 then Eqm_Set (Hi (J), I0, C)
           else Hi (J))])
   with Ghost => Proof_Only, Global => null;

   procedure Lemma_Eqm_Lo
     (Lo, Hi : Eqm_Table; I0, Im, I1 : Red_Pos; C : Eqm_Cell;
      J0, J1 : Red_Pos; B, AA : CVG.Value; Cx : CE.Context)
   with Ghost => Proof_Only, Global => null,
        Pre  => CE.Context_Ok (Cx) and then Terms_Ok (J0, J1)
                and then J1 <= Im and then Im < I1,
        Post => (if Eqm_Ok (Lo, J0, J1, B, AA, Cx) then
                   Eqm_Ok (Eqm_Merge (Lo, Hi, I0, Im, I1, C), J0, J1, B, AA,
                          Cx)),
        Subprogram_Variant => (Decreases => J1 - J0);

   procedure Lemma_Eqm_Hi
     (Lo, Hi : Eqm_Table; I0, Im, I1 : Red_Pos; C : Eqm_Cell;
      J0, J1 : Red_Pos; B, AA : CVG.Value; Cx : CE.Context)
   with Ghost => Proof_Only, Global => null,
        Pre  => CE.Context_Ok (Cx) and then Terms_Ok (J0, J1)
                and then I0 < Im and then Im <= J0 and then J1 <= I1,
        Post => (if Eqm_Ok (Hi, J0, J1, B, AA, Cx) then
                   Eqm_Ok (Eqm_Merge (Lo, Hi, I0, Im, I1, C), J0, J1, B, AA,
                          Cx)),
        Subprogram_Variant => (Decreases => J1 - J0);

   --  The cells of the merged table that the proofs read, one lemma
   --  each, in a context without the recursion: in the second half's
   --  ranges the cells are those of Hi (row I1 changes only at column
   --  I0, below them); at the node, its cell is C and its halves' cells
   --  are those of Lo and Hi.
   procedure Lemma_Eqm_Hi_Cells
     (Lo, Hi : Eqm_Table; I0, Im, I1 : Red_Pos; C : Eqm_Cell;
      J0, J1 : Red_Pos; B, AA : CVG.Value; Cx : CE.Context)
   with Ghost => Proof_Only, Global => null,
        Pre  => CE.Context_Ok (Cx) and then Terms_Ok (J0, J1)
                and then I0 < Im and then Im <= J0 and then J1 <= I1,
        Post =>
          (if J1 = J0 + 1 then
             Eqm_Leaf_Ok (Eqm_Merge (Lo, Hi, I0, Im, I1, C) (J1) (J0),
                         J0, B, AA)
             = Eqm_Leaf_Ok (Hi (J1) (J0), J0, B, AA)
           else
             Eqm_Node_Ok
               (Eqm_Merge (Lo, Hi, I0, Im, I1, C) (J1) (J0),
                Eqm_Merge (Lo, Hi, I0, Im, I1, C) (Mid (J0, J1)) (J0),
                Eqm_Merge (Lo, Hi, I0, Im, I1, C) (J1) (Mid (J0, J1)), Cx)
             = Eqm_Node_Ok (Hi (J1) (J0), Hi (Mid (J0, J1)) (J0),
                           Hi (J1) (Mid (J0, J1)), Cx));

   procedure Lemma_Eqm_Node_Cells
     (Lo, Hi : Eqm_Table; I0, Im, I1 : Red_Pos; C : Eqm_Cell;
      Cx : CE.Context)
   with Ghost => Proof_Only, Global => null,
        Pre  => CE.Context_Ok (Cx) and then I0 < Im and then Im < I1,
        Post =>
          Eqm_Node_Ok
            (Eqm_Merge (Lo, Hi, I0, Im, I1, C) (I1) (I0),
             Eqm_Merge (Lo, Hi, I0, Im, I1, C) (Im) (I0),
             Eqm_Merge (Lo, Hi, I0, Im, I1, C) (I1) (Im), Cx)
          = Eqm_Node_Ok (C, Lo (Im) (I0), Hi (I1) (Im), Cx)
          and then CVG.Same_Value
                     (Eqm_Merge (Lo, Hi, I0, Im, I1, C) (I1) (I0).R,
                      C.R);

   --  The table of a leaf: Tb with the cell C at (I0, I1).
   function Eqm_Put
     (Tb : Eqm_Table; I0, I1 : Red_Pos; C : Eqm_Cell) return Eqm_Table
   is ([for J in Red_Pos =>
          (if J = I1 then Eqm_Set (Tb (J), I0, C) else Tb (J))])
   with Ghost => Proof_Only, Global => null;

   --  The templates' last steps, out of the context of Run: a leaf, and
   --  a node from its halves.
   procedure Lemma_Eqm_Leaf
     (Tb : Eqm_Table; I0 : Red_Pos; C : Eqm_Cell; B, AA : CVG.Value;
      Cx : CE.Context)
   with Ghost => Proof_Only, Global => null,
        Pre  => CE.Context_Ok (Cx) and then I0 < Red_Pos'Last
                and then Terms_Ok (I0, I0 + 1),
        Post => (if Eqm_Leaf_Ok (C, I0, B, AA) then
                   Eqm_Ok (Eqm_Put (Tb, I0, I0 + 1, C), I0, I0 + 1, B, AA,
                          Cx))
                and then CVG.Same_Value
                           (Eqm_Put (Tb, I0, I0 + 1, C) (I0 + 1) (I0).R, C.R);

   procedure Lemma_Eqm_Node
     (Lo, Hi : Eqm_Table; I0, Im, I1 : Red_Pos; C : Eqm_Cell;
      B, AA : CVG.Value; Cx : CE.Context)
   with Ghost => Proof_Only, Global => null,
        Pre  => CE.Context_Ok (Cx) and then Terms_Ok (I0, I1)
                and then I1 > I0 + 1 and then Im = Mid (I0, I1),
        Post => (if Eqm_Ok (Lo, I0, Im, B, AA, Cx)
                   and then Eqm_Ok (Hi, Im, I1, B, AA, Cx)
                   and then Eqm_Node_Ok (C, Lo (Im) (I0), Hi (I1) (Im), Cx)
                 then
                   Eqm_Ok (Eqm_Merge (Lo, Hi, I0, Im, I1, C), I0, I1, B, AA,
                          Cx))
                and then CVG.Same_Value
                           (Eqm_Merge (Lo, Hi, I0, Im, I1, C) (I1) (I0).R,
                            C.R);

   -------------------------------------------------------------------
   --  Products by halves and in a row. The templates multiply by halves
   --  (as_field_element, add, the factors of assert_eqmod, bit_adder.h
   --  107 to 140); the model of Gadgets.Words multiplies in a row. In a
   --  commutative ring the two are the same element.
   -------------------------------------------------------------------

   --  The product of F (I0) .. F (I1 - 1), one factor at a time.
   function Row_Prod (F : Factor_Array; I0, I1 : Fac_Pos)
     return GF2_128.Element
   is (if I1 <= I0 then GF2_128.One
       else GF2_128.Mul (Row_Prod (F, I0, I1 - 1), F (I1 - 1)))
   with Ghost => Proof_Only, Global => null,
        Subprogram_Variant => (Decreases => I1);

   --  The same product by halves, as the templates take it.
   function Tree_Prod (F : Factor_Array; I0, I1 : Fac_Pos)
     return GF2_128.Element
   is (if I1 <= I0 then GF2_128.One
       elsif I1 = I0 + 1 then F (I0)
       else GF2_128.Mul (Tree_Prod (F, I0, I0 + (I1 - I0) / 2),
                         Tree_Prod (F, I0 + (I1 - I0) / 2, I1)))
   with Ghost => Proof_Only, Global => null,
        Subprogram_Variant => (Decreases => I1 - I0);

   --  A row splits at any point between its ends.
   procedure Lemma_Row_Split (F : Factor_Array; I0, Im, I1 : Fac_Pos)
   with Ghost => Proof_Only, Global => null,
        Pre  => I0 <= Im and then Im <= I1,
        Post => SA.Same (Row_Prod (F, I0, I1),
                         GF2_128.Mul (Row_Prod (F, I0, Im),
                                      Row_Prod (F, Im, I1))),
        Subprogram_Variant => (Decreases => I1);

   --  By halves is in a row.
   procedure Lemma_Tree_Row (F : Factor_Array; I0, I1 : Fac_Pos)
   with Ghost => Proof_Only, Global => null,
        Post => SA.Same (Tree_Prod (F, I0, I1), Row_Prod (F, I0, I1)),
        Subprogram_Variant => (Decreases => I1 - I0);

   --  The values of a word's bits at V, and the factors of
   --  as_field_element on them (Gadgets.Words.Factor), 1 past bit 31.
   function Word_At (W : Bit_Vector; V : SA.Element_Array)
     return Gadgets.Word_Bits
   is ([for I in Gadgets.Bit_Index =>
          (if I in W'Range then CVG.EvalV (W (I), V) else GF2_128.Zero)])
   with Ghost => Proof_Only, Global => null,
        Pre => CVG.Model_Fits;

   function Factors_Of (Wb : Gadgets.Word_Bits) return Factor_Array
   is ([for I in Fac_Pos =>
          (if I < 32 then Gadgets.Words.Factor (I, Wb (I))
           else GF2_128.One)])
   with Ghost => Proof_Only, Global => null;

   --  The leaf of bit I at V: x^(2^I) b + (1 - b) is the factor of b.
   procedure Lemma_Afe_Leaf_At
     (C : Afe_Cell; I : Fac_Pos; B : CVG.Value; V : SA.Element_Array)
   with Ghost => Proof_Only, Global => null,
        Pre  => Afe_Leaf_Ok (C, I, B),
        Post => SA.Same (CVG.EvalV (C.R, V),
                         Gadgets.Words.Factor (I, CVG.EvalV (B, V)));

   --  A cell at V is the product by halves of the factors of its range.
   procedure Lemma_Afe_At
     (Tb : Afe_Table; I0, I1 : Fac_Pos; A : Bit_Vector; Cx : CE.Context;
      V : SA.Element_Array)
   with Ghost => Proof_Only, Global => null,
        Pre  => CE.Context_Ok (Cx) and then Port_Ok (A, I0, I1)
                and then A'First = 0 and then A'Last = 31
                and then Afe_Ok (Tb, I0, I1, A, Cx)
                and then Facts_At (Cx, V),
        Post => CVG.Model_Fits
                and then
                SA.Same (CVG.EvalV (Tb (I1) (I0).R, V),
                         Tree_Prod (Factors_Of (Word_At (A, V)), I0, I1)),
        Subprogram_Variant => (Decreases => I1 - I0);

   --  The element of the first N bits is the row of their factors.
   procedure Lemma_Encode_Row (Wb : Gadgets.Word_Bits; N : Gadgets.Bit_Count)
   with Ghost => Proof_Only, Global => null,
        Post => SA.Same (Gadgets.Words.Encode_Upto (Wb, N),
                         Row_Prod (Factors_Of (Wb), 0, N)),
        Subprogram_Variant => (Decreases => N);

   --  as_field_element of a word at V is Encode of its bits' values.
   procedure Lemma_Afe_Word
     (Tb : Afe_Table; A : Bit_Vector; Cx : CE.Context; V : SA.Element_Array)
   with Ghost => Proof_Only, Global => null,
        Pre  => CE.Context_Ok (Cx) and then A'First = 0 and then A'Last = 31
                and then Afe_Ok (Tb, 0, 32, A, Cx)
                and then Facts_At (Cx, V),
        Post => CVG.Model_Fits
                and then
                SA.Same (CVG.EvalV (Tb (32) (0).R, V),
                         Gadgets.Words.Encode (Word_At (A, V)));

   --  The elements of the words of L at V, and the words as the model
   --  takes them, in the same order.
   function Encodes_Of (L : Word_Array; V : SA.Element_Array)
     return Factor_Array
   is ([for I in Fac_Pos =>
          (if I in L'Range then Gadgets.Words.Encode (Word_At (L (I), V))
           else GF2_128.One)])
   with Ghost => Proof_Only, Global => null,
        Pre => CVG.Model_Fits;

   function List_At (L : Word_Array; V : SA.Element_Array)
     return Gadgets.Words.Word_List
   is ([for J in Gadgets.Words.Term_Index =>
          (if J in L'Range then Word_At (L (J), V)
           else [others => GF2_128.Zero])])
   with Ghost => Proof_Only, Global => null,
        Pre => CVG.Model_Fits;

   --  A cell of add at V is the product by halves of its words'
   --  elements.
   procedure Lemma_Add_At
     (Tb : Add_Table; I0, I1 : Red_Pos; L : Word_Array; Cx : CE.Context;
      V : SA.Element_Array)
   with Ghost => Proof_Only, Global => null,
        Pre  => CE.Context_Ok (Cx) and then Words_Ok (L, I0, I1)
                and then Add_Ok (Tb, I0, I1, L, Cx)
                and then Facts_At (Cx, V),
        Post => CVG.Model_Fits
                and then
                SA.Same (CVG.EvalV (Tb (I1) (I0).R, V),
                         Tree_Prod (Encodes_Of (L, V), I0, I1)),
        Subprogram_Variant => (Decreases => I1 - I0);

   --  The row of the first N words' elements is Product_Upto.
   procedure Lemma_Product_Row
     (L : Word_Array; V : SA.Element_Array; N : Gadgets.Words.Term_Upto)
   with Ghost => Proof_Only, Global => null,
        Pre  => CVG.Model_Fits and then L'First = 0
                and then N - 1 <= L'Last,
        Post => SA.Same (Gadgets.Words.Product_Upto (List_At (L, V), N),
                         Row_Prod (Encodes_Of (L, V), 0, N)),
        Subprogram_Variant => (Decreases => N);

   --  The factors b - p_i aa at V, for the values Bv of b and Av of aa;
   --  1 past the last term.
   function Diffs_Of (Bv, Av : GF2_128.Element) return Factor_Array
   is ([for I in Fac_Pos =>
          (if I < Gadgets.Words.Max_Terms then
             GF2_128.Add (Bv, GF2_128.Mul (Gadgets.Words.Shift (I), Av))
           else GF2_128.One)])
   with Ghost => Proof_Only, Global => null;

   --  The leaf of factor I at V.
   procedure Lemma_Eqm_Leaf_At
     (C : Eqm_Cell; I : Red_Pos; B, AA : CVG.Value; V : SA.Element_Array)
   with Ghost => Proof_Only, Global => null,
        Pre  => Eqm_Leaf_Ok (C, I, B, AA),
        Post => SA.Same (CVG.EvalV (C.R, V),
                         Diffs_Of (CVG.EvalV (B, V), CVG.EvalV (AA, V))
                           (I));

   --  A cell of the factors at V is their product by halves.
   procedure Lemma_Eqm_At
     (Tb : Eqm_Table; I0, I1 : Red_Pos; B, AA : CVG.Value;
      Cx : CE.Context; V : SA.Element_Array)
   with Ghost => Proof_Only, Global => null,
        Pre  => CE.Context_Ok (Cx) and then Terms_Ok (I0, I1)
                and then Eqm_Ok (Tb, I0, I1, B, AA, Cx)
                and then Facts_At (Cx, V),
        Post => CVG.Model_Fits
                and then
                SA.Same (CVG.EvalV (Tb (I1) (I0).R, V),
                         Tree_Prod (Diffs_Of (CVG.EvalV (B, V),
                                              CVG.EvalV (AA, V)),
                                    I0, I1)),
        Subprogram_Variant => (Decreases => I1 - I0);

   --  The row of the first N factors is Assertion_Upto, when b is the
   --  product of the K words of Ls and aa the element of the word A.
   procedure Lemma_Diffs_Row
     (Bv, Av : GF2_128.Element; Ls : Gadgets.Words.Word_List;
      K : Gadgets.Words.Term_Count; A : Gadgets.Word_Bits;
      N : Gadgets.Words.Term_Upto)
   with Ghost => Proof_Only, Global => null,
        Pre  => SA.Same (Bv, Gadgets.Words.Product_Upto (Ls, K))
                and then SA.Same (Av, Gadgets.Words.Encode (A)),
        Post => SA.Same (Row_Prod (Diffs_Of (Bv, Av), 0, N),
                         Gadgets.Words.Assertion_Upto (Ls, K, A, N)),
        Subprogram_Variant => (Decreases => N);

   --  What assert_eqmod (A, B, N) keeps: the table of as_field_element
   --  of A, its value AA, the factors' table, and the assertion.
   type Eqmod_Rec is record
      Afe  : Afe_Table;
      AA   : CVG.Value;
      Eqm  : Eqm_Table;
      Prod : CVG.Value;
      Ad   : CE.Assert_Done;
   end record;

   function Eqmod_Ok
     (Q : Eqmod_Rec; A : Word; B : CVG.Value; N : Gadgets.Words.Term_Count;
      Cx : CE.Context) return Boolean
   is (Afe_Ok (Q.Afe, 0, 32, A, Cx)
       and then CVG.Same_Value (Q.Afe (32) (0).R, Q.AA)
       and then Eqm_Ok (Q.Eqm, 0, N, B, Q.AA, Cx)
       and then CVG.Same_Value (Q.Eqm (N) (0).R, Q.Prod)
       and then CE.Done_Ok (Q.Ad, Q.Prod, Cx))
   with Ghost => Proof_Only, Global => null, Pre => CE.Context_Ok (Cx);

   --  assert_eqmod at V: when b is the product of the N words of Ls, in
   --  any grouping that gives the same element, the assertion is the
   --  model's, Gadgets.Words.Assertion, and it is zero.
   procedure Lemma_Eqmod_Grouping
     (Q : Eqmod_Rec; A : Word; B : CVG.Value; N : Gadgets.Words.Term_Count;
      Ls : Gadgets.Words.Word_List; Cx : CE.Context; V : SA.Element_Array)
   with Ghost => Proof_Only, Global => null,
        Pre  => CE.Context_Ok (Cx) and then Eqmod_Ok (Q, A, B, N, Cx)
                and then Facts_At (Cx, V)
                and then SA.Same (CVG.EvalV (B, V),
                                  Gadgets.Words.Product_Upto (Ls, N)),
        Post => CVG.Model_Fits
                and then
                SA.Same (Gadgets.Words.Assertion (Ls, N, Word_At (A, V)),
                         GF2_128.Zero);

   --  An evaluation of the circuit that is OK, with its inputs laid out
   --  as X followed by W: the premise of Circuit_Checker.Lemma_Accepts
   --  (ADR 0095, Evaluated_Ok), the constant one first.
   Private_Count : constant := Input_Count - Public_Count;

   --  The variables of the walk's instance (Circuit_Checker_GF2_128).
   Max_Vars : constant := 2 ** 22;

   --  Each layer of Wr holds over the one below it, as the evaluation
   --  computes it.
   function Layers_Ok (P : PC.Packed_Circuit; Wr : SA.Seg_Array)
     return Boolean
   is (for all J in 0 .. P.Last_Layer =>
         Wr (J)'Length = CK.Out_Count (P, J)
         and then SA.Layer_Holds_Seg (PC.Expand (P), Wr (J).all,
                                      Wr (J + 1).all, J)
         and then SA.Layer_Z_Seg (PC.Expand (P), Wr (J + 1).all, J))
   with Ghost => Proof_Only, Global => null,
        Pre => PC.Valid (P) and then SA.Well_Formed (PC.Expand (P))
               and then Wr'First = 0 and then Wr'Last = P.Last_Layer + 1
               and then (for all L in Wr'Range =>
                           Wr (L) /= null and then Wr (L)'First = 0);

   function Evaluated_Ok
     (P : PC.Packed_Circuit; X, W : SA.Element_Array; Wr : SA.Seg_Array)
      return Boolean
   is (X'First = 0 and then X'Length = Public_Count
       and then W'First = 0 and then W'Length = Private_Count
       and then P.Ninput = Input_Count
       and then SA.Same (X (0), SA.One)
       and then Wr'First = 0 and then Wr'Last = P.Last_Layer + 1
       and then (for all L in Wr'Range =>
                   Wr (L) /= null and then Wr (L)'First = 0)
       and then Wr (P.Last_Layer + 1)'Length = P.Ninput
       and then (for all I in 0 .. Public_Count - 1 =>
                   SA.Same (Wr (P.Last_Layer + 1) (I), X (I)))
       and then (for all I in Public_Count .. Input_Count - 1 =>
                   SA.Same (Wr (P.Last_Layer + 1) (I),
                            W (I - Public_Count)))
       and then Layers_Ok (P, Wr)
       and then (for all G in 0 .. P.Noutput - 1 =>
                   GF2_128."=" (Wr (0) (G), GF2_128.Zero)))
   with Ghost => Proof_Only, Global => null,
        Pre => PC.Valid (P) and then SA.Well_Formed (PC.Expand (P));

   -------------------------------------------------------------------
   --  The run's records (Run_Shape) and the required set
   -------------------------------------------------------------------

   type Bit_Recs is array (Bit_Var) of Is_Bit_Rec;

   No_Bit : constant Is_Bit_Rec :=
     (V | P | Ng | T => CVG.Zero_Value, VV => CE.No_Times,
      A => CE.No_Done)
   with Ghost => Proof_Only;

   --  The term kept of a value of at most one term, and the value of a
   --  term: the square and the fourth power of a trace element are kept
   --  so (Run's Pows) for the unpacks, which read them again.
   function Kept_Term (X : CVG.Value) return CPG.Term is
     (if X.N = 1 then X.T (1)
      else (M => CPG.Unit, C => GF2_128.Zero))
   with Global => null;

   function Term_Value (T : CPG.Term) return CVG.Value is
     (if GF2_128."=" (T.C, GF2_128.Zero) or else not CPG.Valid (T.M)
      then CVG.Zero_Value
      else (N => 1,
            T => [1 => T, others => (M => CPG.Unit, C => GF2_128.Zero)]))
   with Global => null, Post => CVG.Valid (Term_Value'Result);

   --  A valid value of at most one term is the value of its kept term.
   procedure Lemma_Kept_Term (X : CVG.Value)
   with Ghost => Proof_Only, Global => null,
        Pre  => CVG.Valid (X) and then X.N <= 1,
        Post => CVG.Same_Value (Term_Value (Kept_Term (X)), X);

   --  The powers of a variable: x^2 and x^4 have at most one term (a
   --  product of values of at most one term has at most one term).
   procedure Lemma_Pows_Single
     (T : Pow_Times; Xi : Pow_Values; X : CVG.Value; Cx : CE.Context)
   with Ghost => Proof_Only, Global => null,
        Pre  => CE.Context_Ok (Cx)
                and then Powers_Ok (T, Xi, X, True, Cx) and then X.N = 1,
        Post => Xi (2).N <= 1 and then Xi (4).N <= 1;

   --  G1, the first plucking of trace element El (bit_plucker.h 140 to
   --  151, the loop over the traces in Run): its powers and its four
   --  bits, each asserted a bit (logic.h 218 to 221).
   type Bit_Asserts is array (Gadgets.Bits.Pluck_Index) of Is_Bit_Rec;

   type G1_Rec is record
      E    : Elem_Rec;
      Bits : Bit_Vector (0 .. 3);
      B    : Bit_Asserts;
   end record;

   subtype Elem_Index is Natural range 0 .. Elements - 1;
   type G1_Recs is array (Elem_Index) of G1_Rec;

   --  The element's variable, after the witness's words.
   function Elem_Var (El : Elem_Index) return CVG.Value is
     (CVG.Var
        (if El < Max_Blocks * Trace_Size then Public_Count + W_Blocks + El
         else Public_Count + W_Item_Blocks + (El - Max_Blocks * Trace_Size)))
   with Global => null;

   function G1_Ok (G : G1_Rec; El : Elem_Index; Cx : CE.Context)
     return Boolean
   is (Elem_Ok (G.E, Elem_Var (El), True, Gadgets.Bits.Interpolate, G.Bits,
                Cx)
       and then
       (for all J in Gadgets.Bits.Pluck_Index =>
          CVG.Same_Value (G.B (J).V, G.Bits (J))
          and then Is_Bit_Ok (G.B (J), Cx)))
   with Ghost => Proof_Only, Global => null,
        Pre => CE.Context_Ok (Cx);

   --  The proofs that only carry it hide it; this lemma gives it.
   procedure Lemma_G1_Intro (G : G1_Rec; El : Elem_Index; Cx : CE.Context)
   with Ghost => Proof_Only, Global => null,
        Pre  => CE.Context_Ok (Cx),
        Post => (if Elem_Ok (G.E, Elem_Var (El), True,
                             Gadgets.Bits.Interpolate, G.Bits, Cx)
                   and then
                   (for all J in Gadgets.Bits.Pluck_Index =>
                      CVG.Same_Value (G.B (J).V, G.Bits (J))
                      and then Is_Bit_Ok (G.B (J), Cx))
                 then G1_Ok (G, El, Cx));

   --  The terms kept for element El are its first plucking's x^2 and
   --  x^4.
   function Kept_Ok (X2, X4 : CPG.Term; V2, V4 : CVG.Value) return Boolean
   is (CVG.Same_Value (Term_Value (X2), V2)
       and then CVG.Same_Value (Term_Value (X4), V4))
   with Ghost => Proof_Only, Global => null;

   procedure Lemma_Kept_Intro (X2, X4 : CPG.Term; V2, V4 : CVG.Value)
   with Ghost => Proof_Only, Global => null,
        Post => (if CVG.Same_Value (Term_Value (X2), V2)
                   and then CVG.Same_Value (Term_Value (X4), V4)
                 then Kept_Ok (X2, X4, V2, V4));

   No_G1 : constant G1_Rec :=
     (E    => (Xi => [others => CVG.Zero_Value],
               T  => [others => CE.No_Times],
               Q  => [others => No_Pluck_Row]),
      Bits => [others => CVG.Zero_Value],
      B    => [others => No_Bit])
   with Ghost => Proof_Only;

   --  unpack, bit_plucker.h 157 to 170: the word of the 8 elements from
   --  El, bit 4 I + J of the word bit J of element El + I, plucked
   --  again from the powers G1 kept: x^2 and x^4 are G1's, the other
   --  products this instance's (one pluck per element, ADR 0095).
   type Unpack_Elem is record
      E    : Elem_Rec;
      Bits : Bit_Vector (0 .. 3);
   end record;

   type Unpack_Rec is array (Gadgets.Bits.Packed_Index) of Unpack_Elem;

   No_Unpack : constant Unpack_Rec :=
     [others => (E => No_G1.E, Bits => [others => CVG.Zero_Value])]
   with Ghost => Proof_Only;

   --  Element El plucked again, its x^2 and x^4 those of G1's record G.
   function Unpack_Elem_Ok
     (U : Unpack_Elem; El : Elem_Index; G : G1_Rec; Cx : CE.Context)
      return Boolean
   is (Elem_Ok (U.E, Elem_Var (El), False, Gadgets.Bits.Interpolate,
                U.Bits, Cx)
       and then CVG.Same_Value (U.E.Xi (2), G.E.Xi (2))
       and then CVG.Same_Value (U.E.Xi (4), G.E.Xi (4)))
   with Ghost => Proof_Only, Global => null,
        Pre => CE.Context_Ok (Cx);

   procedure Lemma_Unpack_Elem_Intro
     (U : Unpack_Elem; El : Elem_Index; G : G1_Rec; Cx : CE.Context)
   with Ghost => Proof_Only, Global => null,
        Pre  => CE.Context_Ok (Cx),
        Post => (if Elem_Ok (U.E, Elem_Var (El), False,
                             Gadgets.Bits.Interpolate, U.Bits, Cx)
                   and then CVG.Same_Value (U.E.Xi (2), G.E.Xi (2))
                   and then CVG.Same_Value (U.E.Xi (4), G.E.Xi (4))
                 then Unpack_Elem_Ok (U, El, G, Cx));

   --  The terms kept, read.
   procedure Lemma_Kept_Open (X2, X4 : CPG.Term; V2, V4 : CVG.Value)
   with Ghost => Proof_Only, Global => null,
        Post => (if Kept_Ok (X2, X4, V2, V4) then
                   CVG.Same_Value (Term_Value (X2), V2)
                   and then CVG.Same_Value (Term_Value (X4), V4));

   --  The second plucking's x^2 and x^4, equal to the terms kept, are
   --  G1's.
   procedure Lemma_Kept_Link
     (L2, L4 : CVG.Value; X2, X4 : CPG.Term; V2, V4 : CVG.Value)
   with Ghost => Proof_Only, Global => null,
        Post => (if CVG.Same_Value (L2, Term_Value (X2))
                   and then CVG.Same_Value (L4, Term_Value (X4))
                   and then Kept_Ok (X2, X4, V2, V4)
                 then CVG.Same_Value (L2, V2)
                      and then CVG.Same_Value (L4, V4));

   subtype Word_Start is Natural range 0 .. Elements - 8;

   --  The word W unpacked from the 8 elements from El, G G1's records.
   function Word_Ok
     (U : Unpack_Rec; El : Word_Start; W : Word; G : G1_Recs;
      Cx : CE.Context) return Boolean
   is (for all I in Gadgets.Bits.Packed_Index =>
         Unpack_Elem_Ok (U (I), El + I, G (El + I), Cx)
         and then
         (for all J in Gadgets.Bits.Pluck_Index =>
            CVG.Same_Value (W (4 * I + J), U (I).Bits (J))))
   with Ghost => Proof_Only, Global => null,
        Pre => CE.Context_Ok (Cx);

   --  The packed word at V: the values of the 8 elements from El.
   function Packed_At
     (El : Word_Start; V : SA.Element_Array)
      return Gadgets.Bits.Packed_Word
   is ([for I in Gadgets.Bits.Packed_Index =>
          CVG.EvalV (Elem_Var (El + I), V)])
   with Ghost => Proof_Only, Global => null,
        Pre => CVG.Model_Fits;

   --  At V, an element plucked again gives the plucking polynomials at
   --  its value, and these are bits: G1 asserted them.
   procedure Lemma_Unpack_Elem_At
     (U : Unpack_Elem; El : Elem_Index; G : G1_Rec; Cx : CE.Context;
      V : SA.Element_Array)
   with Ghost => Proof_Only, Global => null,
        Pre  => CE.Context_Ok (Cx)
                and then Unpack_Elem_Ok (U, El, G, Cx)
                and then G1_Ok (G, El, Cx)
                and then Facts_At (Cx, V),
        Post => CVG.Model_Fits
                and then
                (for all K in Gadgets.Bits.Pluck_Index =>
                   SA.Same (CVG.EvalV (U.Bits (K), V),
                            Gadgets.Bits.Pluck
                              (Gadgets.Bits.Interpolate, K,
                               CVG.EvalV (Elem_Var (El), V)))
                   and then
                   Gadgets.Is_Bit
                     (Gadgets.Bits.Pluck
                        (Gadgets.Bits.Interpolate, K,
                         CVG.EvalV (Elem_Var (El), V))));

   --  Lemma_Unpack at V: the word is the plucker's unpacking of the 8
   --  elements' values, and its 32 outputs are bits.
   procedure Lemma_Unpack_At
     (U : Unpack_Rec; El : Word_Start; W : Word; G : G1_Recs;
      Cx : CE.Context; V : SA.Element_Array)
   with Ghost => Proof_Only, Global => null,
        Pre  => CE.Context_Ok (Cx)
                and then Word_Ok (U, El, W, G, Cx)
                and then
                (for all I in Gadgets.Bits.Packed_Index =>
                   G1_Ok (G (El + I), El + I, Cx))
                and then Facts_At (Cx, V),
        Post => CVG.Model_Fits
                and then
                (for all J in Gadgets.Bit_Index =>
                   SA.Same (CVG.EvalV (W (J), V),
                            Gadgets.Bits.Unpack
                              (Gadgets.Bits.Interpolate,
                               Packed_At (El, V)) (J))
                   and then Gadgets.Is_Bit (CVG.EvalV (W (J), V)));

   --  The words of the traces. Word K of block Bk is unpacked from the 8
   --  elements from Trace_Size Bk + 8 K (BlockWitness::input,
   --  flatsha256_circuit.h 69 to 87): the schedule words 16 to 63 at K
   --  = 0 to 47, the e and the a of round T at 48 + 2 T and 49 + 2 T,
   --  the state after the block at 176 to 183.
   Trace_Words : constant := Trace_Size / 8;
   subtype Block_Index is Natural range 0 .. Max_Blocks - 1;

   --  Every SHA-256 block of the circuit: the 40 of the message's chain
   --  (Block_Index), then the two of the item, 40 and 41.
   subtype Hash_Block is Natural range 0 .. All_Blocks - 1;

   --  The blocks that start from SHA-256's initial state: the first of
   --  the message and the first of the item.
   function Starts (Bk : Hash_Block) return Boolean is
     (Bk = 0 or else Bk = Max_Blocks);

   subtype Trace_Word is Natural range 0 .. Trace_Words - 1;
   subtype State_Word is Natural range 0 .. 7;

   function Word_El (Bk : Hash_Block; K : Trace_Word) return Word_Start is
     (Trace_Size * Bk + 8 * K);

   --  The state after block Bk, word I: the packed elements of h1
   --  (BlockWitness::h1). Block Bk's final instance asserts its word
   --  there, and block Bk + 1 reads its state there: upstream passes
   --  bw[b].h1 to the next block, which unpacks it
   --  (flatsha256_circuit.h 181, 213).
   function H1_El (Bk : Hash_Block; I : State_Word) return Word_Start is
     (Word_El (Bk, 176 + I));

   --  One unpack: its record and the word it gives.
   type Word_Rec is record
      U : Unpack_Rec;
      W : Word;
   end record;

   No_Word_Rec : constant Word_Rec :=
     (U => No_Unpack, W => [others => CVG.Zero_Value])
   with Ghost => Proof_Only;

   function Word_Rec_Ok
     (R : Word_Rec; El : Word_Start; G : G1_Recs; Cx : CE.Context)
      return Boolean
   is (Word_Ok (R.U, El, R.W, G, Cx))
   with Ghost => Proof_Only, Global => null,
        Pre => CE.Context_Ok (Cx);

   --  Word_Rec_Ok where its body is hidden.
   procedure Lemma_Word_Rec_Intro
     (R : Word_Rec; El : Word_Start; G : G1_Recs; Cx : CE.Context)
   with Ghost => Proof_Only, Global => null,
        Pre  => CE.Context_Ok (Cx),
        Post => (if Word_Ok (R.U, El, R.W, G, Cx)
                 then Word_Rec_Ok (R, El, G, Cx));

   --  The unpacks of the trace words, and those of the state before
   --  each block after the first (the state after the block before).
   type Trace_Recs is array (Hash_Block, Trace_Word) of Word_Rec;
   type H0_Recs is array (Hash_Block, State_Word) of Word_Rec;

   --  The trace words recorded: those of the blocks below Bk, and those
   --  of block Bk below K.
   function Tw_Upto
     (Tw : Trace_Recs; G : G1_Recs; Cx : CE.Context; Bk, K : Natural)
      return Boolean
   is (for all B2 in Hash_Block =>
         (for all K2 in Trace_Word =>
            (if B2 < Bk or else (B2 = Bk and then K2 < K) then
               Word_Rec_Ok (Tw (B2, K2), Word_El (B2, K2), G, Cx))))
   with Ghost => Proof_Only, Global => null,
        Pre => CE.Context_Ok (Cx);

   --  The states before the blocks recorded: those of the blocks from 1
   --  below Bk, and those of block Bk below I.
   function Hw_Upto
     (Hw : H0_Recs; G : G1_Recs; Cx : CE.Context; Bk, I : Natural)
      return Boolean
   is (for all B2 in Hash_Block =>
         (for all I2 in State_Word =>
            (if not Starts (B2)
               and then (B2 < Bk or else (B2 = Bk and then I2 < I))
             then
               Word_Rec_Ok (Hw (B2, I2), H1_El (B2 - 1, I2), G,
                            Cx))))
   with Ghost => Proof_Only, Global => null,
        Pre => CE.Context_Ok (Cx);

   --  The records with one more word. 'Update, not a delta aggregate:
   --  the arrays have two dimensions.
   function Tw_Put
     (Tw : Trace_Recs; Bk : Hash_Block; K : Trace_Word; R : Word_Rec)
      return Trace_Recs
   is (Tw'Update ((Bk, K) => R))
   with Ghost => Proof_Only, Global => null;

   function Hw_Put
     (Hw : H0_Recs; Bk : Hash_Block; I : State_Word; R : Word_Rec)
      return H0_Recs
   is (Hw'Update ((Bk, I) => R))
   with Ghost => Proof_Only, Global => null;

   --  The steps of Tw_Upto and Hw_Upto, apart from the run's body. Each
   --  is stated as an implication, so that it holds unconditionally.
   procedure Lemma_Tw_Put
     (Tw : Trace_Recs; G : G1_Recs; Cx : CE.Context; Bk : Hash_Block;
      K  : Trace_Word; R : Word_Rec)
   with Ghost => Proof_Only, Global => null,
        Pre  => CE.Context_Ok (Cx),
        Post => (if Tw_Upto (Tw, G, Cx, Bk, K)
                   and then Word_Rec_Ok (R, Word_El (Bk, K), G, Cx)
                 then Tw_Upto (Tw_Put (Tw, Bk, K, R), G, Cx, Bk, K + 1));

   procedure Lemma_Hw_Put
     (Hw : H0_Recs; G : G1_Recs; Cx : CE.Context; Bk : Hash_Block;
      I  : State_Word; R : Word_Rec)
   with Ghost => Proof_Only, Global => null,
        Pre  => CE.Context_Ok (Cx) and then not Starts (Bk),
        Post => (if Hw_Upto (Hw, G, Cx, Bk, I)
                   and then Word_Rec_Ok (R, H1_El (Bk - 1, I), G, Cx)
                 then Hw_Upto (Hw_Put (Hw, Bk, I, R), G, Cx, Bk, I + 1));

   --  Nothing is recorded yet, and block 0 has no state to record.
   procedure Lemma_Words_Start
     (Tw : Trace_Recs; Hw : H0_Recs; G : G1_Recs; Cx : CE.Context)
   with Ghost => Proof_Only, Global => null,
        Pre  => CE.Context_Ok (Cx),
        Post => Tw_Upto (Tw, G, Cx, 0, 0)
                and then (for all I in 0 .. 8 => Hw_Upto (Hw, G, Cx, 0, I));

   --  A block that starts from the initial state has no state to record.
   procedure Lemma_Hw_Skip
     (Hw : H0_Recs; G : G1_Recs; Cx : CE.Context; Bk : Hash_Block;
      I  : State_Word)
   with Ghost => Proof_Only, Global => null,
        Pre  => CE.Context_Ok (Cx) and then Starts (Bk),
        Post => (if Hw_Upto (Hw, G, Cx, Bk, I)
                 then Hw_Upto (Hw, G, Cx, Bk, I + 1));

   --  The end of a block is the start of the next.
   procedure Lemma_Words_Next
     (Tw : Trace_Recs; Hw : H0_Recs; G : G1_Recs; Cx : CE.Context;
      Bk : Hash_Block)
   with Ghost => Proof_Only, Global => null,
        Pre  => CE.Context_Ok (Cx),
        Post => (if Tw_Upto (Tw, G, Cx, Bk, Trace_Words)
                 then Tw_Upto (Tw, G, Cx, Bk + 1, 0))
                and then
                (if Hw_Upto (Hw, G, Cx, Bk, 8)
                 then Hw_Upto (Hw, G, Cx, Bk + 1, 0));

   --  The schedule, flatsha256_circuit.h 101 to 107: word I of a block,
   --  16 to 63, asserted the sum of sigma1 (w (I - 2)), w (I - 7),
   --  sigma0 (w (I - 15)) and w (I - 16). The record of one word: the
   --  operands of the two xor3, their instances, the four words added,
   --  add and its result, assert_eqmod, and the word asserted.
   subtype Sched_Index is Natural range 16 .. 63;
   subtype Terms_Array is Word_Array (0 .. 4);

   type Sched_Rec is record
      In2, In15 : Word;
      Q1, Q2    : Xor3_Rec;
      L         : Terms_Array;
      Ad        : Add_Table;
      Sm        : CVG.Value;
      Eq        : Eqmod_Rec;
      Outw      : Word;
   end record;

   No_Eqmod_Rec : constant Eqmod_Rec :=
     (Afe  => [others => [others => No_Afe_Cell]], AA => CVG.Zero_Value,
      Eqm  => [others => [others => No_Eqm_Cell]],
      Prod => CVG.Zero_Value, Ad => CE.No_Done)
   with Ghost => Proof_Only;

   No_Sched_Rec : constant Sched_Rec :=
     (In2 | In15 | Outw => [others => CVG.Zero_Value],
      Q1 | Q2 => [others => CVG.Zero_Value],
      L  => [others => [others => CVG.Zero_Value]],
      Ad => [others => [others => No_Add_Cell]],
      Sm => CVG.Zero_Value, Eq => No_Eqmod_Rec)
   with Ghost => Proof_Only;

   type Sched_Recs is array (Hash_Block, Sched_Index) of Sched_Rec;

   --  A round, flatsha256_circuit.h 109 to 138. t1 is the sum of h,
   --  Sigma1 (e), Ch (e, f, g), K_t and w_t (add of five words), t2 the
   --  product of the elements of Sigma0 (a) and Maj (a, b, c); the new e
   --  is asserted d + t1, the new a t1 + t2. The record of one round:
   --  the working variables before it, the instances in the order of the
   --  generator, the products and the two assertions with their words.
   subtype Round_Index is Natural range 0 .. 63;
   subtype State_Array is Word_Array (0 .. 7);
   type Ch_Recs is array (Gadgets.Bit_Index) of Ch_Rec;
   type Maj_Recs is array (Gadgets.Bit_Index) of Maj_Rec;

   type Round_Rec is record
      Sv       : State_Array;
      Q1       : Xor3_Rec;
      Chs      : Ch_Recs;
      L        : Terms_Array;
      Ad       : Add_Table;
      T1       : CVG.Value;
      Q0       : Xor3_Rec;
      S0       : Word;
      Af0      : Afe_Table;
      V0       : CVG.Value;
      Mjs      : Maj_Recs;
      Mj       : Word;
      Afm      : Afe_Table;
      Vm       : CVG.Value;
      Tm2      : CE.Times_Rec;
      T2       : CVG.Value;
      Afd      : Afe_Table;
      Vd       : CVG.Value;
      Tme, Tma : CE.Times_Rec;
      Pe, Pa   : CVG.Value;
      Eqe, Eqa : Eqmod_Rec;
      Oe, Oa   : Word;
   end record;

   No_Ch_Rec : constant Ch_Rec :=
     (XY | T => CE.No_Times, NX => No_Not,
      VXY | VNX | VT => CVG.Zero_Value)
   with Ghost => Proof_Only;

   No_Maj_Rec : constant Maj_Rec :=
     (G | T => CE.No_Times, VP | VG | VT => CVG.Zero_Value)
   with Ghost => Proof_Only;

   No_Round_Rec : constant Round_Rec :=
     (Sv  => [others => [others => CVG.Zero_Value]],
      Q1 | Q0 => [others => CVG.Zero_Value],
      Chs => [others => No_Ch_Rec],
      L   => [others => [others => CVG.Zero_Value]],
      Ad  => [others => [others => No_Add_Cell]],
      S0 | Mj | Oe | Oa => [others => CVG.Zero_Value],
      Af0 | Afm | Afd => [others => [others => No_Afe_Cell]],
      Mjs => [others => No_Maj_Rec],
      Tm2 | Tme | Tma => CE.No_Times,
      T1 | V0 | Vm | T2 | Vd | Pe | Pa => CVG.Zero_Value,
      Eqe | Eqa => No_Eqmod_Rec)
   with Ghost => Proof_Only;

   type Round_Recs is array (Hash_Block, Round_Index) of Round_Rec;

   --  A word of the new state, 142 to 149: h1_i asserted h0_i + the
   --  working variable i after the last round. The record: the two
   --  words, their as_field_element, the product, the assertion and the
   --  word asserted, kept at H1_El.
   type Final_Rec is record
      Hi, Si   : Word;
      AfH, AfS : Afe_Table;
      Vh, Vs   : CVG.Value;
      Tm       : CE.Times_Rec;
      P        : CVG.Value;
      Eq       : Eqmod_Rec;
      Outw     : Word;
   end record;

   No_Final_Rec : constant Final_Rec :=
     (Hi | Si | Outw => [others => CVG.Zero_Value],
      AfH | AfS => [others => [others => No_Afe_Cell]],
      Vh | Vs | P => CVG.Zero_Value, Tm => CE.No_Times,
      Eq => No_Eqmod_Rec)
   with Ghost => Proof_Only;

   type Final_Recs is array (Hash_Block, State_Word) of Final_Rec;

   --  The end of the run, after the blocks: assert_hash,
   --  assert_zero_padding, find_len and the checks of extract_vind. A
   --  record per instance, so that the clauses Chain, Zero_Tail and
   --  Length can be read from the facts at V (Catalogue_Hash.Chain,
   --  Catalogue_Hash.Tail).

   --  Chain, assert_hash (flatsha256_circuit.h 236 to 262). For block
   --  Bk, the selector Bt, veq (nb, Bk + 1).
   type Sel_Bk_Rec is record
      Q  : Veq_Rec;
      Bt : CVG.Value;
   end record;

   --  Element P of the selected state (word P / 8, its element P mod 8)
   --  after block Bk: the selector (Bt) times the element of block Bk's
   --  h1 (Tm, the product M), added to the sum after the block before
   --  (Pv), giving S. For block 0, S is M. Each record keeps the values
   --  its instance read, the same values as its ports (Same_Value).
   subtype Sel_Index is Natural range 0 .. 63;

   type Sel_Rec is record
      Tm           : CE.Times_Rec;
      Bt, M, Pv, S : CVG.Value;
   end record;

   --  The selected element P (X) plucked, and its four bits.
   type Sel_Pluck is record
      X    : CVG.Value;
      E    : Elem_Rec;
      Bits : Bit_Vector (0 .. 3);
   end record;

   type Sel_Bk_Recs is array (Block_Index) of Sel_Bk_Rec;
   type Sel_Recs is array (Block_Index, Sel_Index) of Sel_Rec;
   type Sel_Plucks is array (Sel_Index) of Sel_Pluck;

   --  Bit Q of word J of the selected state (Hb) asserted equal to bit
   --  32 (7 - J) + Q of e: the state in reverse byte order (259).
   type E_Eq_Rec is record
      Hb : CVG.Value;
      Eq : AEq_Rec;
   end record;

   type E_Eqs is array (State_Word, Gadgets.Bit_Index) of E_Eq_Rec;

   type Hash_Recs is record
      Bk : Sel_Bk_Recs;
      Sl : Sel_Recs;
      Pl : Sel_Plucks;
      Eq : E_Eqs;
   end record;

   --  Zero_Tail, assert_zero_padding (267 to 278). For block I, Want,
   --  vleq (nb, I); for byte J of the block, its bits A, Zr, veq (A, 0),
   --  and assert_implies (W, Zr), W the block's Want.
   type Pad_Bk_Rec is record
      Q    : Vleq_Rec;
      Want : CVG.Value;
   end record;

   subtype Block_Byte is Natural range 0 .. 63;

   type Pad_Rec is record
      A     : Bit8;
      Z     : Veq_Rec;
      W, Zr : CVG.Value;
      Im    : Imp_Rec;
   end record;

   type Pad_Bk_Recs is array (Block_Index) of Pad_Bk_Rec;
   type Pad_Recs is array (Block_Index, Block_Byte) of Pad_Rec;

   type Zero_Recs is record
      Bk : Pad_Bk_Recs;
      Pd : Pad_Recs;
   end record;

   --  Length, find_len (282 to 296). For block I, Isblk, veq (nb,
   --  I + 1); for bit J of the length, bit J mod 8 of the block's byte
   --  63 - J / 8 (Bv), times the block's Isblk (Ib) (Tm, the product T),
   --  added to the bit after the block before (Pv), giving S.
   type Len_Bk_Rec is record
      Q     : Veq_Rec;
      Isblk : CVG.Value;
   end record;

   subtype Len_Bit is Natural range 0 .. 63;

   type Len_Rec is record
      Ib, Bv   : CVG.Value;
      Tm       : CE.Times_Rec;
      T, Pv, S : CVG.Value;
   end record;

   type Len_Bk_Recs is array (Block_Index) of Len_Bk_Rec;
   type Len_Recs is array (Block_Index, Len_Bit) of Len_Rec;

   --  extract_vind (mdoc_hash.h 299 to 312): bits 0 to 2 and 15 to 63 of
   --  the length (X) asserted zero.
   type Vind_Rec is record
      X : CVG.Value;
      A : CE.Assert_Done;
   end record;

   type Vind_Recs is array (Len_Bit) of Vind_Rec;

   type Length_Recs is record
      Bk : Len_Bk_Recs;
      Ln : Len_Recs;
      Vd : Vind_Recs;
   end record;

   --  Bits 3 to 14 of the length, the ones extract_vind does not assert
   --  zero (mdoc_hash.h 299 to 312), as Run hands them out.
   subtype Len_Value_Bit is Len_Bit range 3 .. 14;
   type Len_Values is array (Len_Value_Bit) of CVG.Value;

   type Shape_State is record
      Bits : Bit_Recs;
      G1   : G1_Recs;
      Tw   : Trace_Recs;
      Hw   : H0_Recs;
      Sc   : Sched_Recs;
      Rd   : Round_Recs;
      Fn   : Final_Recs;
      Nb   : Bit8;         --  the bits of nb, as the run reads them
      Hs   : Hash_Recs;
      Zt   : Zero_Recs;
      Lg   : Length_Recs;
   end record;

   --  The ports of a block's words, fixed by the layout: the word of 32
   --  values given by each.
   function Same_Word (A, B : Word) return Boolean
   is (for all J in Gadgets.Bit_Index => CVG.Same_Value (A (J), B (J)))
   with Ghost => Proof_Only, Global => null;

   --  Same_Word where its body is hidden.
   procedure Lemma_Same_Word_Refl (A : Word)
   with Ghost => Proof_Only, Global => null, Post => Same_Word (A, A);

   procedure Lemma_Same_Word_Intro (A, B : Word)
   with Ghost => Proof_Only, Global => null,
        Post => (if (for all J in Gadgets.Bit_Index =>
                       CVG.Same_Value (A (J), B (J)))
                 then Same_Word (A, B));

   --  Bit T of byte P of block Bk's message: the preimage's, or the
   --  item's inputs.
   function Block_Byte_Val (Bk : Hash_Block; P, T : Natural)
     return CVG.Value
   is (if Bk < Max_Blocks then Byte_Val (64 * Bk + P, T)
       else CVG.Var (Public_Count + W_Item
                     + 8 * (64 * (Bk - Max_Blocks) + P) + T))
   with Ghost => Proof_Only, Global => null, Pre => P < 64 and then T < 8;

   --  Message word I of block Bk: big-endian, bit 8 q + t of the word is
   --  bit t of byte 64 Bk + 4 I + 3 - q of the preimage
   --  (flatsha256_circuit.h 200 to 210).
   function Msg_Port (Bk : Hash_Block; I : Natural) return Word
   is ([for J in Gadgets.Bit_Index =>
          Block_Byte_Val (Bk, 4 * I + 3 - J / 8, J mod 8)])
   with Ghost => Proof_Only, Global => null, Pre => I < 16;

   --  The state before block Bk: SHA-256's initial state for the first,
   --  then the unpack of the state after the block before. The ports
   --  read the records' arrays, not the whole Shape, so that a store into
   --  one array leaves the ports of the others as they are.
   function H0_Port (Hw : H0_Recs; Bk : Hash_Block; I : State_Word)
     return Word
   is (if Starts (Bk) then
         [for J in Gadgets.Bit_Index =>
            VBit_Of (Interfaces.Unsigned_64
                       (Sha256.Initial_State (Sha256.Word_Index (I))), J)]
       else Hw (Bk, I).W)
   with Ghost => Proof_Only, Global => null;

   --  Schedule word I: a message word, or the unpack of word I - 16.
   function W_Port (Tw : Trace_Recs; Bk : Hash_Block; I : Natural)
     return Word
   is (if I < 16 then Msg_Port (Bk, I) else Tw (Bk, I - 16).W)
   with Ghost => Proof_Only, Global => null, Pre => I < 64;

   --  Working variable P (a to h as 0 to 7) before round T, as Var_Bits
   --  of Sha256.Trace.Netlist.Gadget: the a or the e of an earlier
   --  round, or the state before the block.
   function S_Port
     (Tw : Trace_Recs; Hw : H0_Recs; Bk : Hash_Block; T : Natural;
      P  : State_Word) return Word
   is (if P <= 3 then
         (if T > P then Tw (Bk, 49 + 2 * (T - 1 - P)).W
          else H0_Port (Hw, Bk, P - T))
       else
         (if T > P - 4 then Tw (Bk, 48 + 2 * (T - 1 - (P - 4))).W
          else H0_Port (Hw, Bk, 4 + (P - 4) - T)))
   with Ghost => Proof_Only, Global => null, Pre => T <= 64;

   --  The block's words at their ports: the schedule words below N, the
   --  state before the block, and the working variables before round T.
   --  They are declared here, over the records' arrays, rather than
   --  inside Run: inside Run, gnat2why took hours to translate each of
   --  them (runs 80 and 81).
   function W_Ports
     (W : Word_Array; Tw : Trace_Recs; Bk : Hash_Block; N : Natural)
      return Boolean
   is (for all I in 0 .. 63 =>
         (if I < N then Same_Word (W (I), W_Port (Tw, Bk, I))))
   with Ghost => Proof_Only, Global => null,
        Pre => W'First = 0 and then W'Last = 63;

   function H0_Ports (H : Word_Array; Hw : H0_Recs; Bk : Hash_Block)
     return Boolean
   is (for all I in State_Word => Same_Word (H (I), H0_Port (Hw, Bk, I)))
   with Ghost => Proof_Only, Global => null,
        Pre => H'First = 0 and then H'Last = 7;

   function S_Ports
     (S : Word_Array; Tw : Trace_Recs; Hw : H0_Recs; Bk : Hash_Block;
      T : Natural) return Boolean
   is (for all P in State_Word =>
         Same_Word (S (P), S_Port (Tw, Hw, Bk, T, P)))
   with Ghost => Proof_Only, Global => null,
        Pre => S'First = 0 and then S'Last = 7 and then T <= 64;

   --  The ports of the state kept across a store into Hw, apart from the
   --  run's body.
   procedure Lemma_H0_Port_Put
     (H : Word_Array; Hw : H0_Recs; Bk : Hash_Block; I : State_Word;
      R : Word_Rec)
   with Ghost => Proof_Only, Global => null,
        Pre  => H'First = 0 and then H'Last = 7 and then not Starts (Bk),
        Post => (if (for all I2 in 0 .. I - 1 =>
                       Same_Word (H (I2), H0_Port (Hw, Bk, I2)))
                   and then Same_Word (H (I), R.W)
                 then (for all I2 in 0 .. I =>
                         Same_Word
                           (H (I2), H0_Port (Hw_Put (Hw, Bk, I, R), Bk, I2))));

   --  A schedule record: its instances, and its ports, fixed by the
   --  layout (W_Port).
   function Sched_Inst (R : Sched_Rec; Cx : CE.Context) return Boolean
   is (Xor3_Ok (R.Q1, R.In2, 17, 19, 10, True, R.L (0))
       and then Xor3_Ok (R.Q2, R.In15, 7, 18, 3, True, R.L (2))
       and then Add_Ok (R.Ad, 0, 4, R.L, Cx)
       and then CVG.Same_Value (R.Ad (4) (0).R, R.Sm)
       and then Eqmod_Ok (R.Eq, R.Outw, R.Sm, 4, Cx))
   with Ghost => Proof_Only, Global => null,
        Pre => CE.Context_Ok (Cx);

   function Sched_Ports
     (R : Sched_Rec; Tw : Trace_Recs; Bk : Hash_Block; I : Sched_Index)
      return Boolean
   is (Same_Word (R.In2, W_Port (Tw, Bk, I - 2))
       and then Same_Word (R.L (1), W_Port (Tw, Bk, I - 7))
       and then Same_Word (R.In15, W_Port (Tw, Bk, I - 15))
       and then Same_Word (R.L (3), W_Port (Tw, Bk, I - 16))
       and then Same_Word (R.Outw, W_Port (Tw, Bk, I)))
   with Ghost => Proof_Only, Global => null;

   function Sched_Ok
     (R  : Sched_Rec; Tw : Trace_Recs; Bk : Hash_Block; I : Sched_Index;
      Cx : CE.Context) return Boolean
   is (Sched_Inst (R, Cx) and then Sched_Ports (R, Tw, Bk, I))
   with Ghost => Proof_Only, Global => null,
        Pre => CE.Context_Ok (Cx);

   --  Sched_Ok where its body is hidden.
   procedure Lemma_Sched_Intro
     (R  : Sched_Rec; Tw : Trace_Recs; Bk : Hash_Block; I : Sched_Index;
      Cx : CE.Context)
   with Ghost => Proof_Only, Global => null,
        Pre  => CE.Context_Ok (Cx),
        Post => (if Sched_Inst (R, Cx) and then Sched_Ports (R, Tw, Bk, I)
                 then Sched_Ok (R, Tw, Bk, I, Cx));

   --  The schedule records kept: those of the blocks below Bk, and those
   --  of block Bk below N.
   function Sc_Upto
     (Sc : Sched_Recs; Tw : Trace_Recs; Cx : CE.Context; Bk, N : Natural)
      return Boolean
   is (for all B2 in Hash_Block =>
         (for all I2 in Sched_Index =>
            (if B2 < Bk or else (B2 = Bk and then I2 < N) then
               Sched_Ok (Sc (B2, I2), Tw, B2, I2, Cx))))
   with Ghost => Proof_Only, Global => null,
        Pre => CE.Context_Ok (Cx);

   function Sc_Put
     (Sc : Sched_Recs; Bk : Hash_Block; I : Sched_Index; R : Sched_Rec)
      return Sched_Recs
   is (Sc'Update ((Bk, I) => R))
   with Ghost => Proof_Only, Global => null;

   --  The steps of Sc_Upto, apart from the run's body.
   procedure Lemma_Sc_Put
     (Sc : Sched_Recs; Tw : Trace_Recs; Cx : CE.Context; Bk : Hash_Block;
      I  : Sched_Index; R : Sched_Rec)
   with Ghost => Proof_Only, Global => null,
        Pre  => CE.Context_Ok (Cx),
        Post => (if Sc_Upto (Sc, Tw, Cx, Bk, I)
                   and then Sched_Ok (R, Tw, Bk, I, Cx)
                 then Sc_Upto (Sc_Put (Sc, Bk, I, R), Tw, Cx, Bk, I + 1));

   --  A word stored at K of block Bk is read by no schedule record below
   --  N when K + 16 >= N: the records read the words before their own.
   procedure Lemma_Sc_Tw_Put
     (Sc : Sched_Recs; Tw : Trace_Recs; Cx : CE.Context; Bk : Hash_Block;
      N  : Natural; K : Trace_Word; R : Word_Rec)
   with Ghost => Proof_Only, Global => null,
        Pre  => CE.Context_Ok (Cx) and then K + 16 >= N,
        Post => (if Sc_Upto (Sc, Tw, Cx, Bk, N)
                 then Sc_Upto (Sc, Tw_Put (Tw, Bk, K, R), Cx, Bk, N));

   procedure Lemma_Sc_Start (Sc : Sched_Recs; Tw : Trace_Recs; Cx : CE.Context)
   with Ghost => Proof_Only, Global => null,
        Pre  => CE.Context_Ok (Cx),
        Post => Sc_Upto (Sc, Tw, Cx, 0, 16);

   procedure Lemma_Sc_Next
     (Sc : Sched_Recs; Tw : Trace_Recs; Cx : CE.Context; Bk : Hash_Block)
   with Ghost => Proof_Only, Global => null,
        Pre  => CE.Context_Ok (Cx),
        Post => (if Sc_Upto (Sc, Tw, Cx, Bk, 64)
                 then Sc_Upto (Sc, Tw, Cx, Bk + 1, 16));

   --  The round constant K_t, the bits of a constant.
   function K_Port (T : Round_Index) return Word
   is ([for J in Gadgets.Bit_Index =>
          VBit_Of (Interfaces.Unsigned_64 (Sha256.Round_Constant (T)), J)])
   with Ghost => Proof_Only, Global => null;

   --  A round record: its instances, and its ports (S_Port as Var_Bits,
   --  K_Port, W_Port, and the words of the new e and a).
   function Round_Inst (R : Round_Rec; Cx : CE.Context) return Boolean
   is (Xor3_Ok (R.Q1, R.Sv (4), 6, 11, 25, False, R.L (1))
       and then
       (for all I in Gadgets.Bit_Index =>
          Ch_Ok (R.Chs (I), R.Sv (4) (I), R.Sv (5) (I), R.Sv (6) (I),
                 R.L (2) (I), Cx))
       and then Add_Ok (R.Ad, 0, 5, R.L, Cx)
       and then CVG.Same_Value (R.Ad (5) (0).R, R.T1)
       and then Xor3_Ok (R.Q0, R.Sv (0), 2, 13, 22, False, R.S0)
       and then Afe_Ok (R.Af0, 0, 32, R.S0, Cx)
       and then CVG.Same_Value (R.Af0 (32) (0).R, R.V0)
       and then
       (for all I in Gadgets.Bit_Index =>
          Maj_Ok (R.Mjs (I), R.Sv (0) (I), R.Sv (1) (I), R.Sv (2) (I),
                  R.Mj (I), Cx))
       and then Afe_Ok (R.Afm, 0, 32, R.Mj, Cx)
       and then CVG.Same_Value (R.Afm (32) (0).R, R.Vm)
       and then CE.Times_Ok (R.Tm2, Cx)
       and then CVG.Same_Value (R.Tm2.X, R.V0)
       and then CVG.Same_Value (R.Tm2.Y, R.Vm)
       and then CVG.Same_Value (R.Tm2.R, R.T2)
       and then Afe_Ok (R.Afd, 0, 32, R.Sv (3), Cx)
       and then CVG.Same_Value (R.Afd (32) (0).R, R.Vd)
       and then CE.Times_Ok (R.Tme, Cx)
       and then CVG.Same_Value (R.Tme.X, R.T1)
       and then CVG.Same_Value (R.Tme.Y, R.Vd)
       and then CVG.Same_Value (R.Tme.R, R.Pe)
       and then Eqmod_Ok (R.Eqe, R.Oe, R.Pe, 6, Cx)
       and then CE.Times_Ok (R.Tma, Cx)
       and then CVG.Same_Value (R.Tma.X, R.T1)
       and then CVG.Same_Value (R.Tma.Y, R.T2)
       and then CVG.Same_Value (R.Tma.R, R.Pa)
       and then Eqmod_Ok (R.Eqa, R.Oa, R.Pa, 7, Cx))
   with Ghost => Proof_Only, Global => null,
        Pre => CE.Context_Ok (Cx);

   function Round_Ports
     (R  : Round_Rec; Tw : Trace_Recs; Hw : H0_Recs; Bk : Hash_Block;
      T  : Round_Index) return Boolean
   is ((for all P in State_Word =>
          Same_Word (R.Sv (P), S_Port (Tw, Hw, Bk, T, P)))
       and then Same_Word (R.L (0), S_Port (Tw, Hw, Bk, T, 7))
       and then Same_Word (R.L (3), K_Port (T))
       and then Same_Word (R.L (4), W_Port (Tw, Bk, T))
       and then Same_Word (R.Oe, Tw (Bk, 48 + 2 * T).W)
       and then Same_Word (R.Oa, Tw (Bk, 49 + 2 * T).W))
   with Ghost => Proof_Only, Global => null;

   function Round_Ok
     (R  : Round_Rec; Tw : Trace_Recs; Hw : H0_Recs; Bk : Hash_Block;
      T  : Round_Index; Cx : CE.Context) return Boolean
   is (Round_Inst (R, Cx) and then Round_Ports (R, Tw, Hw, Bk, T))
   with Ghost => Proof_Only, Global => null,
        Pre => CE.Context_Ok (Cx);

   procedure Lemma_Round_Intro
     (R  : Round_Rec; Tw : Trace_Recs; Hw : H0_Recs; Bk : Hash_Block;
      T  : Round_Index; Cx : CE.Context)
   with Ghost => Proof_Only, Global => null,
        Pre  => CE.Context_Ok (Cx),
        Post => (if Round_Inst (R, Cx)
                   and then Round_Ports (R, Tw, Hw, Bk, T)
                 then Round_Ok (R, Tw, Hw, Bk, T, Cx));

   --  The round records kept: those of the blocks below Bk, and those of
   --  block Bk below N.
   function Rd_Upto
     (Rd : Round_Recs; Tw : Trace_Recs; Hw : H0_Recs; Cx : CE.Context;
      Bk, N : Natural) return Boolean
   is (for all B2 in Hash_Block =>
         (for all T2 in Round_Index =>
            (if B2 < Bk or else (B2 = Bk and then T2 < N) then
               Round_Ok (Rd (B2, T2), Tw, Hw, B2, T2, Cx))))
   with Ghost => Proof_Only, Global => null,
        Pre => CE.Context_Ok (Cx);

   function Rd_Put
     (Rd : Round_Recs; Bk : Hash_Block; T : Round_Index; R : Round_Rec)
      return Round_Recs
   is (Rd'Update ((Bk, T) => R))
   with Ghost => Proof_Only, Global => null;

   procedure Lemma_Rd_Put
     (Rd : Round_Recs; Tw : Trace_Recs; Hw : H0_Recs; Cx : CE.Context;
      Bk : Hash_Block; T : Round_Index; R : Round_Rec)
   with Ghost => Proof_Only, Global => null,
        Pre  => CE.Context_Ok (Cx),
        Post => (if Rd_Upto (Rd, Tw, Hw, Cx, Bk, T)
                   and then Round_Ok (R, Tw, Hw, Bk, T, Cx)
                 then Rd_Upto (Rd_Put (Rd, Bk, T, R), Tw, Hw, Cx, Bk, T + 1));

   --  A round record reads the words of block Bk up to its own a: a word
   --  stored at K >= 48 + 2 N is read by none below N.
   procedure Lemma_Rd_Tw_Put
     (Rd : Round_Recs; Tw : Trace_Recs; Hw : H0_Recs; Cx : CE.Context;
      Bk : Hash_Block; N : Natural; K : Trace_Word; R : Word_Rec)
   with Ghost => Proof_Only, Global => null,
        Pre  => CE.Context_Ok (Cx) and then N <= 64
                and then (if N > 0 then K >= 48 + 2 * N),
        Post => (if Rd_Upto (Rd, Tw, Hw, Cx, Bk, N)
                 then Rd_Upto (Rd, Tw_Put (Tw, Bk, K, R), Hw, Cx, Bk, N));

   --  The state of block Bk is read by no round of the blocks before.
   procedure Lemma_Rd_Hw_Put
     (Rd : Round_Recs; Tw : Trace_Recs; Hw : H0_Recs; Cx : CE.Context;
      Bk : Hash_Block; I : State_Word; R : Word_Rec)
   with Ghost => Proof_Only, Global => null,
        Pre  => CE.Context_Ok (Cx),
        Post => (if Rd_Upto (Rd, Tw, Hw, Cx, Bk, 0)
                 then Rd_Upto (Rd, Tw, Hw_Put (Hw, Bk, I, R), Cx, Bk, 0));

   procedure Lemma_Rd_Start
     (Rd : Round_Recs; Tw : Trace_Recs; Hw : H0_Recs; Cx : CE.Context)
   with Ghost => Proof_Only, Global => null,
        Pre  => CE.Context_Ok (Cx),
        Post => Rd_Upto (Rd, Tw, Hw, Cx, 0, 0);

   procedure Lemma_Rd_Next
     (Rd : Round_Recs; Tw : Trace_Recs; Hw : H0_Recs; Cx : CE.Context;
      Bk : Hash_Block)
   with Ghost => Proof_Only, Global => null,
        Pre  => CE.Context_Ok (Cx),
        Post => (if Rd_Upto (Rd, Tw, Hw, Cx, Bk, 64)
                 then Rd_Upto (Rd, Tw, Hw, Cx, Bk + 1, 0));

   --  A record of the new state: its instances, and its ports: the
   --  state before the block, the working variable after the last round,
   --  and the word of h1, the unpack kept at H1_El.
   function Final_Inst (R : Final_Rec; Cx : CE.Context) return Boolean
   is (Afe_Ok (R.AfH, 0, 32, R.Hi, Cx)
       and then CVG.Same_Value (R.AfH (32) (0).R, R.Vh)
       and then Afe_Ok (R.AfS, 0, 32, R.Si, Cx)
       and then CVG.Same_Value (R.AfS (32) (0).R, R.Vs)
       and then CE.Times_Ok (R.Tm, Cx)
       and then CVG.Same_Value (R.Tm.X, R.Vh)
       and then CVG.Same_Value (R.Tm.Y, R.Vs)
       and then CVG.Same_Value (R.Tm.R, R.P)
       and then Eqmod_Ok (R.Eq, R.Outw, R.P, 2, Cx))
   with Ghost => Proof_Only, Global => null,
        Pre => CE.Context_Ok (Cx);

   function Final_Ports
     (R  : Final_Rec; Tw : Trace_Recs; Hw : H0_Recs; Bk : Hash_Block;
      I  : State_Word) return Boolean
   is (Same_Word (R.Hi, H0_Port (Hw, Bk, I))
       and then Same_Word (R.Si, S_Port (Tw, Hw, Bk, 64, I))
       and then Same_Word (R.Outw, Tw (Bk, 176 + I).W))
   with Ghost => Proof_Only, Global => null;

   function Final_Ok
     (R  : Final_Rec; Tw : Trace_Recs; Hw : H0_Recs; Bk : Hash_Block;
      I  : State_Word; Cx : CE.Context) return Boolean
   is (Final_Inst (R, Cx) and then Final_Ports (R, Tw, Hw, Bk, I))
   with Ghost => Proof_Only, Global => null,
        Pre => CE.Context_Ok (Cx);

   procedure Lemma_Final_Intro
     (R  : Final_Rec; Tw : Trace_Recs; Hw : H0_Recs; Bk : Hash_Block;
      I  : State_Word; Cx : CE.Context)
   with Ghost => Proof_Only, Global => null,
        Pre  => CE.Context_Ok (Cx),
        Post => (if Final_Inst (R, Cx)
                   and then Final_Ports (R, Tw, Hw, Bk, I)
                 then Final_Ok (R, Tw, Hw, Bk, I, Cx));

   function Fn_Upto
     (Fn : Final_Recs; Tw : Trace_Recs; Hw : H0_Recs; Cx : CE.Context;
      Bk, N : Natural) return Boolean
   is (for all B2 in Hash_Block =>
         (for all I2 in State_Word =>
            (if B2 < Bk or else (B2 = Bk and then I2 < N) then
               Final_Ok (Fn (B2, I2), Tw, Hw, B2, I2, Cx))))
   with Ghost => Proof_Only, Global => null,
        Pre => CE.Context_Ok (Cx);

   function Fn_Put
     (Fn : Final_Recs; Bk : Hash_Block; I : State_Word; R : Final_Rec)
      return Final_Recs
   is (Fn'Update ((Bk, I) => R))
   with Ghost => Proof_Only, Global => null;

   procedure Lemma_Fn_Put
     (Fn : Final_Recs; Tw : Trace_Recs; Hw : H0_Recs; Cx : CE.Context;
      Bk : Hash_Block; I : State_Word; R : Final_Rec)
   with Ghost => Proof_Only, Global => null,
        Pre  => CE.Context_Ok (Cx),
        Post => (if Fn_Upto (Fn, Tw, Hw, Cx, Bk, I)
                   and then Final_Ok (R, Tw, Hw, Bk, I, Cx)
                 then Fn_Upto (Fn_Put (Fn, Bk, I, R), Tw, Hw, Cx, Bk, I + 1));

   --  A final record reads the words of block Bk up to its own: a word
   --  stored at K >= 176 + N is read by none below N.
   procedure Lemma_Fn_Tw_Put
     (Fn : Final_Recs; Tw : Trace_Recs; Hw : H0_Recs; Cx : CE.Context;
      Bk : Hash_Block; N : Natural; K : Trace_Word; R : Word_Rec)
   with Ghost => Proof_Only, Global => null,
        Pre  => CE.Context_Ok (Cx) and then N <= 64
                and then (if N > 0 then K >= 176 + N),
        Post => (if Fn_Upto (Fn, Tw, Hw, Cx, Bk, N)
                 then Fn_Upto (Fn, Tw_Put (Tw, Bk, K, R), Hw, Cx, Bk, N));

   procedure Lemma_Fn_Hw_Put
     (Fn : Final_Recs; Tw : Trace_Recs; Hw : H0_Recs; Cx : CE.Context;
      Bk : Hash_Block; I : State_Word; R : Word_Rec)
   with Ghost => Proof_Only, Global => null,
        Pre  => CE.Context_Ok (Cx),
        Post => (if Fn_Upto (Fn, Tw, Hw, Cx, Bk, 0)
                 then Fn_Upto (Fn, Tw, Hw_Put (Hw, Bk, I, R), Cx, Bk, 0));

   procedure Lemma_Fn_Start
     (Fn : Final_Recs; Tw : Trace_Recs; Hw : H0_Recs; Cx : CE.Context)
   with Ghost => Proof_Only, Global => null,
        Pre  => CE.Context_Ok (Cx),
        Post => Fn_Upto (Fn, Tw, Hw, Cx, 0, 0);

   procedure Lemma_Fn_Next
     (Fn : Final_Recs; Tw : Trace_Recs; Hw : H0_Recs; Cx : CE.Context;
      Bk : Hash_Block)
   with Ghost => Proof_Only, Global => null,
        Pre  => CE.Context_Ok (Cx),
        Post => (if Fn_Upto (Fn, Tw, Hw, Cx, Bk, 8)
                 then Fn_Upto (Fn, Tw, Hw, Cx, Bk + 1, 0));

   --  The records the run keeps (ghost state at the level Proof_Only).
   Shape : Shape_State :=
     (Bits => [others => No_Bit], G1 => [others => No_G1],
      Tw   => [others => [others => No_Word_Rec]],
      Hw   => [others => [others => No_Word_Rec]],
      Sc   => [others => [others => No_Sched_Rec]],
      Rd   => [others => [others => No_Round_Rec]],
      Fn   => [others => [others => No_Final_Rec]],
      Nb   => [others => CVG.Zero_Value],
      Hs   =>
        (Bk => [others => (Q => No_Veq, Bt => CVG.Zero_Value)],
         Sl => [others => [others =>
                  (Tm => CE.No_Times, Bt | M | Pv | S => CVG.Zero_Value)]],
         Pl => [others =>
                  (X    => CVG.Zero_Value, E => No_G1.E,
                   Bits => [others => CVG.Zero_Value])],
         Eq => [others => [others =>
                  (Hb => CVG.Zero_Value,
                   Eq => (VT => CVG.Zero_Value, A => CE.No_Done))]]),
      Zt   =>
        (Bk => [others =>
                  (Q    => No_Vleq, Want => CVG.Zero_Value)],
         Pd => [others => [others =>
                  (A  => [others => CVG.Zero_Value], Z => No_Veq,
                   W | Zr => CVG.Zero_Value,
                   Im => (NA => No_Not, O => No_Or, A1 => No_A1,
                          VNA | VT => CVG.Zero_Value))]]),
      Lg   =>
        (Bk => [others => (Q => No_Veq, Isblk => CVG.Zero_Value)],
         Ln => [others => [others =>
                  (Tm => CE.No_Times,
                   Ib | Bv | T | Pv | S => CVG.Zero_Value)]],
         Vd => [others => (X => CVG.Zero_Value, A => CE.No_Done)]))
   with Ghost => Proof_Only;

   --  Bits: each bit input asserted a bit (Logic::input, logic.h 976
   --  to 980), the port V the input's variable.
   function Shape_Bits (Sh : Shape_State; Cx : CE.Context) return Boolean
   is (for all I in Bit_Var =>
         (if Is_Bit_Input (I) then
            CVG.Same_Value (Sh.Bits (I).V, CVG.Var (I))
            and then Is_Bit_Ok (Sh.Bits (I), Cx)))
   with Ghost => Proof_Only, Global => null,
        Pre => CE.Context_Ok (Cx);

   --  G1: every element of the traces plucked once, its bits asserted
   --  bits.
   function Shape_G1 (Sh : Shape_State; Cx : CE.Context) return Boolean
   is (for all El in Elem_Index => G1_Ok (Sh.G1 (El), El, Cx))
   with Ghost => Proof_Only, Global => null,
        Pre => CE.Context_Ok (Cx);

   --  The words: every word of every trace unpacked, and the state
   --  before each block after the first unpacked from the state after
   --  the block before.
   function Shape_Words (Sh : Shape_State; Cx : CE.Context) return Boolean
   is ((for all Bk in Hash_Block =>
          (for all K in Trace_Word =>
             Word_Rec_Ok (Sh.Tw (Bk, K), Word_El (Bk, K), Sh.G1, Cx)))
       and then
       (for all Bk in Hash_Block =>
          (if not Starts (Bk) then
             (for all I in State_Word =>
                Word_Rec_Ok (Sh.Hw (Bk, I), H1_El (Bk - 1, I), Sh.G1,
                             Cx)))))
   with Ghost => Proof_Only, Global => null,
        Pre => CE.Context_Ok (Cx);

   --  The schedule of every block, each word's record at its place.
   function Shape_Sched (Sh : Shape_State; Cx : CE.Context) return Boolean
   is (for all Bk in Hash_Block =>
         (for all I in Sched_Index =>
            Sched_Ok (Sh.Sc (Bk, I), Sh.Tw, Bk, I, Cx)))
   with Ghost => Proof_Only, Global => null,
        Pre => CE.Context_Ok (Cx);

   --  The rounds and the new state of every block.
   function Shape_Rounds (Sh : Shape_State; Cx : CE.Context) return Boolean
   is (for all Bk in Hash_Block =>
         (for all T in Round_Index =>
            Round_Ok (Sh.Rd (Bk, T), Sh.Tw, Sh.Hw, Bk, T, Cx)))
   with Ghost => Proof_Only, Global => null,
        Pre => CE.Context_Ok (Cx);

   function Shape_Final (Sh : Shape_State; Cx : CE.Context) return Boolean
   is (for all Bk in Hash_Block =>
         (for all I in State_Word =>
            Final_Ok (Sh.Fn (Bk, I), Sh.Tw, Sh.Hw, Bk, I, Cx)))
   with Ghost => Proof_Only, Global => null,
        Pre => CE.Context_Ok (Cx);

   --  The end of the run. nb's bits are its inputs.
   function Nb_Ok (Nb : Bit8) return Boolean
   is (for all T in 0 .. 7 =>
         CVG.Same_Value (Nb (T), CVG.Var (Public_Count + W_Count + T)))
   with Ghost => Proof_Only, Global => null;

   --  Chain: the selectors, the sums, the plucks and the assertions.
   function Sel_Bk_Ok
     (R : Sel_Bk_Rec; Nb : Bit8; Bk : Block_Index; Cx : CE.Context)
      return Boolean
   is (Veq_Ok (R.Q, Nb, Interfaces.Unsigned_64 (Bk + 1), R.Bt, Cx))
   with Ghost => Proof_Only, Global => null,
        Pre => CE.Context_Ok (Cx);

   function Sel_Ok
     (R  : Sel_Rec; Bt, Prev : CVG.Value; Bk : Block_Index;
      P  : Sel_Index; Cx : CE.Context) return Boolean
   is (CVG.Same_Value (R.Bt, Bt)
       and then
       And_Ok (R.Tm, R.Bt, Elem_Var (H1_El (Bk, P / 8) + P mod 8), R.M, Cx)
       and then
       (if Bk = 0 then CVG.Same_Value (R.S, R.M)
        else CVG.Model_Fits and then CVG.Same_Value (R.Pv, Prev)
             and then CVG.Is_Sum (R.S, R.Pv, R.M)))
   with Ghost => Proof_Only, Global => null,
        Pre => CE.Context_Ok (Cx);

   function Sel_Pluck_Ok
     (R : Sel_Pluck; S : CVG.Value; Cx : CE.Context) return Boolean
   is (CVG.Same_Value (R.X, S)
       and then
       Elem_Ok (R.E, R.X, True, Gadgets.Bits.Interpolate, R.Bits, Cx))
   with Ghost => Proof_Only, Global => null,
        Pre => CE.Context_Ok (Cx);

   function E_Eq_Ok
     (R : E_Eq_Rec; Pl : Sel_Plucks; J : State_Word;
      Q : Gadgets.Bit_Index; Cx : CE.Context) return Boolean
   is (CVG.Same_Value (R.Hb, Pl (8 * J + Q / 4).Bits (Q mod 4))
       and then
       AEq_Ok (R.Eq, R.Hb, CVG.Var (Public_Count + W_E + 32 * (7 - J) + Q),
               Cx))
   with Ghost => Proof_Only, Global => null,
        Pre => CE.Context_Ok (Cx);

   function Shape_Chain (Sh : Shape_State; Cx : CE.Context) return Boolean
   is (Nb_Ok (Sh.Nb)
       and then
       (for all Bk in Block_Index => Sel_Bk_Ok (Sh.Hs.Bk (Bk), Sh.Nb, Bk, Cx))
       and then
       (for all Bk in Block_Index =>
          (for all P in Sel_Index =>
             Sel_Ok (Sh.Hs.Sl (Bk, P), Sh.Hs.Bk (Bk).Bt,
                     (if Bk = 0 then CVG.Zero_Value
                      else Sh.Hs.Sl (Bk - 1, P).S),
                     Bk, P, Cx)))
       and then
       (for all P in Sel_Index =>
          Sel_Pluck_Ok (Sh.Hs.Pl (P), Sh.Hs.Sl (Max_Blocks - 1, P).S, Cx))
       and then
       (for all J in State_Word =>
          (for all Q in Gadgets.Bit_Index =>
             E_Eq_Ok (Sh.Hs.Eq (J, Q), Sh.Hs.Pl, J, Q, Cx))))
   with Ghost => Proof_Only, Global => null,
        Pre => CE.Context_Ok (Cx);

   --  Zero_Tail: for each block, nb <= I, and for each of its bytes, the
   --  byte zero and the implication.
   function Pad_Ok
     (R : Pad_Rec; Want : CVG.Value; I : Block_Index; J : Block_Byte;
      Cx : CE.Context) return Boolean
   is ((for all T in 0 .. 7 =>
          CVG.Same_Value (R.A (T), Byte_Val (64 * I + J, T)))
       and then Veq_Ok (R.Z, R.A, 0, R.Zr, Cx)
       and then CVG.Same_Value (R.W, Want)
       and then Imp_Ok (R.Im, R.W, R.Zr, Cx))
   with Ghost => Proof_Only, Global => null,
        Pre => CE.Context_Ok (Cx);

   function Shape_Zero (Sh : Shape_State; Cx : CE.Context) return Boolean
   is (Nb_Ok (Sh.Nb)
       and then
       (for all I in Block_Index =>
          Vleq_Ok (Sh.Zt.Bk (I).Q, Sh.Nb, Interfaces.Unsigned_64 (I),
                   Sh.Zt.Bk (I).Want, Cx))
       and then
       (for all I in Block_Index =>
          (for all J in Block_Byte =>
             Pad_Ok (Sh.Zt.Pd (I, J), Sh.Zt.Bk (I).Want, I, J, Cx))))
   with Ghost => Proof_Only, Global => null,
        Pre => CE.Context_Ok (Cx);

   --  Length: for each block, whether it is block nb, and each bit of
   --  the length added in; then the bits extract_vind asserts zero.
   function Len_Ok
     (R : Len_Rec; Isblk, Prev : CVG.Value; I : Block_Index; J : Len_Bit;
      Cx : CE.Context) return Boolean
   is (CVG.Same_Value (R.Bv, Byte_Val (64 * I + 63 - J / 8, J mod 8))
       and then CVG.Same_Value (R.Ib, Isblk)
       and then And_Ok (R.Tm, R.Ib, R.Bv, R.T, Cx)
       and then CVG.Same_Value (R.Pv, Prev)
       and then Xor_Ok (R.Pv, R.T, R.S))
   with Ghost => Proof_Only, Global => null,
        Pre => CE.Context_Ok (Cx);

   function Shape_Length (Sh : Shape_State; Cx : CE.Context) return Boolean
   is (Nb_Ok (Sh.Nb)
       and then
       (for all I in Block_Index =>
          Veq_Ok (Sh.Lg.Bk (I).Q, Sh.Nb, Interfaces.Unsigned_64 (I + 1),
                  Sh.Lg.Bk (I).Isblk, Cx))
       and then
       (for all I in Block_Index =>
          (for all J in Len_Bit =>
             Len_Ok (Sh.Lg.Ln (I, J), Sh.Lg.Bk (I).Isblk,
                     (if I = 0 then CVG.Zero_Value
                      else Sh.Lg.Ln (I - 1, J).S),
                     I, J, Cx)))
       and then
       (for all J in Len_Bit =>
          (if J < 3 or else J >= 15 then
             CVG.Same_Value (Sh.Lg.Vd (J).X, Sh.Lg.Ln (Max_Blocks - 1, J).S)
             and then CE.Done_Ok (Sh.Lg.Vd (J).A, Sh.Lg.Vd (J).X, Cx))))
   with Ghost => Proof_Only, Global => null,
        Pre => CE.Context_Ok (Cx);

   function Run_Shape (Sh : Shape_State; Cx : CE.Context) return Boolean
   is (Shape_Bits (Sh, Cx) and then Shape_G1 (Sh, Cx)
       and then Shape_Words (Sh, Cx) and then Shape_Sched (Sh, Cx)
       and then Shape_Rounds (Sh, Cx) and then Shape_Final (Sh, Cx)
       and then Shape_Chain (Sh, Cx) and then Shape_Zero (Sh, Cx)
       and then Shape_Length (Sh, Cx))
   with Ghost => Proof_Only, Global => null,
        Pre => CE.Context_Ok (Cx);

   --  The values Run hands out are the length's bits 3 to 14 after the
   --  last block of the message, as Shape_Length records them.
   function Lengths_Are (Lb : Len_Values; Sh : Shape_State) return Boolean
   is (for all J in Len_Value_Bit =>
         CVG.Same_Value (Lb (J), Sh.Lg.Ln (Max_Blocks - 1, J).S))
   with Ghost => Proof_Only, Global => null;

   --  Every word recorded gives Shape_Words; every schedule record,
   --  Shape_Sched; every round and final record, Shape_Rounds and
   --  Shape_Final.
   procedure Lemma_Words_Done (Sh : Shape_State; Cx : CE.Context)
   with Ghost => Proof_Only, Global => null,
        Pre  => CE.Context_Ok (Cx),
        Post => (if Tw_Upto (Sh.Tw, Sh.G1, Cx, All_Blocks, 0)
                   and then Hw_Upto (Sh.Hw, Sh.G1, Cx, All_Blocks, 0)
                 then Shape_Words (Sh, Cx))
                and then
                (if Sc_Upto (Sh.Sc, Sh.Tw, Cx, All_Blocks, 16)
                 then Shape_Sched (Sh, Cx))
                and then
                (if Rd_Upto (Sh.Rd, Sh.Tw, Sh.Hw, Cx, All_Blocks, 0)
                 then Shape_Rounds (Sh, Cx))
                and then
                (if Fn_Upto (Sh.Fn, Sh.Tw, Sh.Hw, Cx, All_Blocks, 0)
                 then Shape_Final (Sh, Cx));

   --  The required set, run on the engine. The values handed out in Lb
   --  are valid. When the run is not refused, the records of its
   --  instances are those of Run_Shape, and Lb holds bits 3 to 14 of the
   --  length, for a second run on the same engine.
   procedure Run
     (Cx : CE.Context;
      K  : CC.Certificate;
      E  : in out CE.Engine;
      Lb : out Len_Values)
   with
     Global => (In_Out => (CE.Run, CE.Last_Times, CE.Last_Assert, Shape)),
     Pre    =>
       (Proof_Only =>
          CE.Engine_Ok (E, K) and then CE.Context_Ok (Cx)
          and then CE.Run_Ok (CE.Run, E, Cx, K)),
     Post   =>
       (Proof_Only =>
          CE.Engine_Ok (E, K) and then CE.Run_Ok (CE.Run, E, Cx, K)
          and then (for all J in Lb'Range => CVG.Valid (Lb (J)))
          and then
          (if E.St = CE.Running then
             Run_Shape (Shape, Cx) and then Lengths_Are (Lb, Shape)));

   --  What an acceptance gives (ADR 0095, the theorem): the forms and
   --  the assertion table are Build's; every binding and every term of
   --  the section was read, each bound point and each required
   --  assertion closing under the forms; and the plucker's constant
   --  terms are not 0 or 1. No quantifier over the values V.
   function Witness_Valid
     (P  : PC.Packed_Circuit; K : CC.Certificate; Cx : CE.Context;
      Wt : CE.Witness; Sh : Shape_State) return Boolean
   is (Forms_Of (P, K, Cx)
       and then CE.Points_Valid (Wt, Cx, K)
       and then CE.Asserts_Valid (Wt, Cx, K)
       and then Run_Shape (Sh, Cx)
       and then Plucker_Ok (Gadgets.Bits.Interpolate))
   with Ghost => Proof_Only, Global => null,
        Pre => CE.Context_Ok (Cx);

   --  A valid witness, at values V where the facts of the walk hold
   --  and the constant is one, gives each bound point's equality, the
   --  bound variable has the value of the template's expression there,
   --  and each required assertion's zero.
   procedure Lemma_Witness_At
     (P  : PC.Packed_Circuit; K : CC.Certificate; Cx : CE.Context;
      Wt : CE.Witness; Sh : Shape_State; V : SA.Element_Array)
   with
     Ghost  => Proof_Only,
     Global => null,
     Pre    =>
       PC.Valid (P) and then SA.Well_Formed (PC.Expand (P))
       and then CK.Accepts (P, K)
       and then CE.Context_Ok (Cx)
       and then Witness_Valid (P, K, Cx, Wt, Sh)
       and then CK.Facts_Hold (P, K, V)
       and then SA.Same (CPG.V_At (V, 0), SA.One),
     Post   =>
       (for all I in 1 .. Wt.NB =>
          (if Wt.Points (I).Var /= 0 then
             CVG.Model_Fits
             and then
             SA.Same (CPG.V_At (V, Wt.Points (I).Var),
                      CVG.EvalV (Wt.Points (I).Expr, V))))
       and then
       (for all I in 1 .. Wt.NA =>
          CVG.Model_Fits
          and then SA.Same (CVG.EvalV (Wt.Asserts (I).X, V), SA.Zero));

   --  The clause Bits of the theorem (ADR 0095): with a valid witness,
   --  every bit input of an evaluation that is OK is 0 or 1.
   procedure Lemma_Hash_Bits
     (P  : PC.Packed_Circuit; K : CC.Certificate; Cx : CE.Context;
      Wt : CE.Witness; Sh : Shape_State;
      X, W : SA.Element_Array; Wr : SA.Seg_Array;
      V  : out SA.Element_Array)
   with
     Ghost  => Proof_Only,
     Global => null,
     Pre    =>
       PC.Valid (P) and then SA.Well_Formed (PC.Expand (P))
       and then CK.Accepts (P, K)
       and then CE.Context_Ok (Cx)
       and then Witness_Valid (P, K, Cx, Wt, Sh)
       and then Evaluated_Ok (P, X, W, Wr)
       and then V'First = 0 and then V'Length = Max_Vars,
     Post   =>
       Mdoc_Relation.Hash.Shape_Ok (X, W)
       and then Mdoc_Relation.Hash.Bits (X, W);

   --  The check of a circuit the walk accepts, with the forms and the
   --  assertion table that Catalogue_Forms.Build gives for it.
   procedure Check
     (P  : PC.Packed_Circuit;
      K  : CC.Certificate;
      Cx : CE.Context;
      St : out Status)
   with
     Global => (In_Out => (CE.Run, CE.Last_Times, CE.Last_Assert, Shape)),
     Pre    =>
       (Runtime    =>
          PC.Indices_Ok (P) and then PC.Layers_Ok (P)
          and then CC.Spans_Ok (K) and then K.NL = P.Last_Layer + 1
          and then P.Ninput in 1 .. 2 ** 22,
        Proof_Only =>
          PC.Valid (P) and then SA.Well_Formed (PC.Expand (P))
          and then CK.Accepts (P, K)
          and then K.NB <= CC.Max_Bindings and then K.NA <= CC.Max_Required
          and then CE.Context_Ok (Cx) and then Forms_Of (P, K, Cx)),
     Post   =>
       (Proof_Only =>
          (if St = Accepted then Witness_Valid (P, K, Cx, CE.Run, Shape)));

   --  The two checks on two files, as longfellow_check_circuit runs
   --  them: the walk (Circuit_Check), then, when it accepts and the
   --  circuit's header declares the relation's layout of the inputs
   --  (Input_Count inputs, Public_Count of them public), the catalogue's
   --  check. Catalogue_Run says whether the second ran.
   type File_Result is record
      Walk          : Circuit_Check_GF2_128.Result;
      Catalogue_Run : Boolean;
      Catalogue     : Status;
   end record;

   procedure Check_Files
     (Circuit_File     : Bytes.Byte_Array;
      Certificate_File : Bytes.Byte_Array;
      R                : out File_Result)
   with
     Global => (In_Out => (CE.Run, CE.Last_Times, CE.Last_Assert, Shape)),
     Pre    => Circuit_File'First = 0 and then Certificate_File'First = 0;

end Catalogue_Hash;
