--  The catalogue's check of the registered signature circuit (block 6):
--  the templates of upstream's gadget code at 0d92f80c over the base
--  field of P-256, on the P-256 instances of the engine and the values.
--
--  This first part holds the logic of bits over a prime field
--  (lib/circuits/logic/logic.h): a bit is its value 0 or 1; not is
--  1 - x, and is the product; xor is lxor_aux for a prime field
--  (logic.h 1071 to 1081), which maps each bit to 1 - 2 x, multiplies,
--  and maps back by 1/2 - 1/2 p. Each operation has a record of how
--  the engine ran it and a lemma that reads the record at values V
--  where the forms hold: bits in, the Boolean operation out. The
--  assertions (assert1, assert_eq, assert_is_bit) have records and
--  lemmas of the same kind.
--
--  The children:
--  - Templates: the gadgets as upstream's code runs them;
--  - Lt_Cells, Par_Cells, Pluck_Cells: the records of lt_reduce, of
--    parity and of the plucker of two bits, as private types;
--  - Compare: the tables of lt_reduce and parity, and their meaning.
--
--  The records are opaque to the proofs that only carry them: an
--  expression function's body is hidden (Hide_Info), and a record
--  that holds other records is a private type in a unit of its own,
--  its private part hidden from clients. The provers ran out of memory
--  when such records were visible (chapter 10, Section 4.5).
--
--  Nothing here is trusted. The records and the lemmas are ghost.
--
--  Proof status: the lemmas are Gold. Partition catalogue-sig.

pragma SPARK_Mode (On);

with Circuit_Certificates;
with Catalogue_Engine_P256;
with Catalogue_Forms_P256;
with Catalogue_Unfolding_P256;
with Catalogue_Polynomials_P256;
with Catalogue_Values_P256;
with Catalogue_Values_P256_Narrow;
with Sumcheck_Algebra_P256;
with Field_P256;
with Proof_Levels;

package Catalogue_Sig is

   package CC renames Circuit_Certificates;
   package CE renames Catalogue_Engine_P256;
   package CF renames Catalogue_Forms_P256;
   package CU renames Catalogue_Unfolding_P256;
   package CP renames Catalogue_Polynomials_P256;
   package CV renames Catalogue_Values_P256;
   package CN renames Catalogue_Values_P256_Narrow;
   package SA renames Sumcheck_Algebra_P256;
   use type CE.Status;

   subtype Element is SA.Element;

   --  The constants of lxor_aux: -2, 1/2 and -1/2.
   M_Two  : constant Element := SA.Neg (SA.P2);
   Half   : constant Element := Field_P256.Half;
   M_Half : constant Element := SA.Neg (Field_P256.Half);

   --  The facts at V: the forms hold, V (0) is one, and each entry of
   --  the assertion table has the product zero.
   function Facts_At (Cx : CE.Context; V : SA.Element_Array)
     return Boolean
   is (CU.Forms_Hold (Cx.Pool.all, Cx.Start.all, Cx.First, V)
       and then SA.Same (CP.V_At (V, 0), SA.One)
       and then
       (for all I in Cx.Asserts'Range =>
          SA.Same (SA."*" (CF.Meaning_At (Cx.Asserts (I).A, V),
                           CF.Meaning_At (Cx.Asserts (I).B, V)),
                   SA.Zero)))
   with Ghost => Proof_Only, Global => null,
        Pre => CE.Context_Ok (Cx);

   --  A bit at V: Same as zero or one; read as a Boolean.
   function Is_B (X : Element) return Boolean is
     (SA.Same (X, SA.Zero) or else SA.Same (X, SA.One))
   with Ghost => Proof_Only, Global => null;

   function B_Of (X : Element) return Boolean is (SA.Same (X, SA.One))
   with Ghost => Proof_Only, Global => null;

   --  On bits: 1 - a is not a, a b is a and b, and lxor_aux's
   --  1/2 - 1/2 (1 - 2 a) (1 - 2 b) is a xor b.
   procedure Lemma_Not_B (A, R : Element)
   with Ghost => Proof_Only, Global => null,
        Pre  => Is_B (A)
                and then SA.Same (R, SA."+" (SA.One,
                                             SA."*" (SA.Neg (SA.One), A))),
        Post => Is_B (R) and then B_Of (R) = not B_Of (A);

   procedure Lemma_And_B (A, B, R : Element)
   with Ghost => Proof_Only, Global => null,
        Pre  => Is_B (A) and then Is_B (B)
                and then SA.Same (R, SA."*" (A, B)),
        Post => Is_B (R) and then B_Of (R) = (B_Of (A) and then B_Of (B));

   --  lxor_aux's value on elements A and B.
   function Xor_P (A, B : Element) return Element is
     (SA."+" (Half,
              SA."*" (M_Half,
                      SA."*" (SA."+" (SA.One, SA."*" (M_Two, A)),
                              SA."+" (SA.One, SA."*" (M_Two, B))))))
   with Ghost => Proof_Only, Global => null;

   procedure Lemma_Xor_B (A, B, R : Element)
   with Ghost => Proof_Only, Global => null,
        Pre  => Is_B (A) and then Is_B (B)
                and then SA.Same (R, Xor_P (A, B)),
        Post => Is_B (R) and then B_Of (R) = (B_Of (A) xor B_Of (B));

   --  lnot, logic.h 236 to 242: 1 - x, as Sub writes it (Ng = -1 x).
   type Not_Rec is record
      Ng : CV.Value;
   end record;

   No_Not : constant Not_Rec := (Ng => CV.Zero_Value)
   with Ghost => Proof_Only;

   function Not_Ok (N : Not_Rec; X, R : CV.Value) return Boolean is
     (CV.Model_Fits
      and then CV.Is_Scaled (N.Ng, SA.Neg (SA.One), X)
      and then CV.Is_Sum (R, CV.Const (SA.One), N.Ng))
   with Ghost => Proof_Only, Global => null;

   procedure Lemma_Not_At (N : Not_Rec; X, R : CV.Value;
                           V : SA.Element_Array)
   with Ghost => Proof_Only, Global => null,
        Pre  => Not_Ok (N, X, R) and then Is_B (CV.EvalV (X, V)),
        Post => CV.Model_Fits and then Is_B (CV.EvalV (R, V))
                and then B_Of (CV.EvalV (R, V))
                         = not B_Of (CV.EvalV (X, V));

   --  land, logic.h 244 to 247: the product, as Times ran it.
   function And_Ok
     (T : CE.Times_Rec; X, Y, R : CV.Value; Cx : CE.Context)
      return Boolean
   is (CE.Times_Ok (T, Cx)
       and then CV.Same_Value (T.X, X) and then CV.Same_Value (T.Y, Y)
       and then CV.Same_Value (T.R, R))
   with Ghost => Proof_Only, Global => null,
        Pre => CE.Context_Ok (Cx);

   procedure Lemma_And_At
     (T : CE.Times_Rec; X, Y, R : CV.Value; Cx : CE.Context;
      V : SA.Element_Array)
   with Ghost => Proof_Only, Global => null,
        Pre  => CE.Context_Ok (Cx) and then And_Ok (T, X, Y, R, Cx)
                and then Facts_At (Cx, V)
                and then Is_B (CV.EvalV (X, V))
                and then Is_B (CV.EvalV (Y, V)),
        Post => CV.Model_Fits and then Is_B (CV.EvalV (R, V))
                and then B_Of (CV.EvalV (R, V))
                         = (B_Of (CV.EvalV (X, V))
                            and then B_Of (CV.EvalV (Y, V)));

   --  lxor, logic.h 258 to 263, over a prime field (lxor_aux, 1071 to
   --  1081): A1 = 1 + (-2) a and B1 = 1 + (-2) b (rebase, the scaled
   --  terms SA1 and SB1), their product P as Times ran it, then
   --  R = 1/2 + (-1/2) P (the scaled term SP).
   type Xor_Rec is record
      SA1, A1, SB1, B1, P, SP : CV.Value;
      T                       : CE.Times_Rec;
   end record;

   No_Xor : constant Xor_Rec :=
     (SA1 | A1 | SB1 | B1 | P | SP => CV.Zero_Value, T => CE.No_Times)
   with Ghost => Proof_Only;

   function Xor_Ok
     (Xr : Xor_Rec; X, Y, R : CV.Value; Cx : CE.Context) return Boolean
   is (CV.Model_Fits
       and then CV.Is_Scaled (Xr.SA1, M_Two, X)
       and then CV.Is_Sum (Xr.A1, CV.Const (SA.One), Xr.SA1)
       and then CV.Is_Scaled (Xr.SB1, M_Two, Y)
       and then CV.Is_Sum (Xr.B1, CV.Const (SA.One), Xr.SB1)
       and then And_Ok (Xr.T, Xr.A1, Xr.B1, Xr.P, Cx)
       and then CV.Is_Scaled (Xr.SP, M_Half, Xr.P)
       and then CV.Is_Sum (R, CV.Const (Half), Xr.SP))
   with Ghost => Proof_Only, Global => null,
        Pre => CE.Context_Ok (Cx),
        Annotate => (GNATprove, Hide_Info, "Expression_Function_Body");

   --  Xor_Ok's body is hidden: the templates that hold a record of an
   --  xor carry it as one fact. Lemma_Xor_Intro states it from its
   --  conjuncts; Lemma_Xor_At reads it.
   procedure Lemma_Xor_Intro
     (Xr : Xor_Rec; X, Y, R : CV.Value; Cx : CE.Context)
   with Ghost => Proof_Only, Global => null,
        Pre  => CE.Context_Ok (Cx)
                and then CV.Model_Fits
                and then CV.Is_Scaled (Xr.SA1, M_Two, X)
                and then CV.Is_Sum (Xr.A1, CV.Const (SA.One), Xr.SA1)
                and then CV.Is_Scaled (Xr.SB1, M_Two, Y)
                and then CV.Is_Sum (Xr.B1, CV.Const (SA.One), Xr.SB1)
                and then And_Ok (Xr.T, Xr.A1, Xr.B1, Xr.P, Cx)
                and then CV.Is_Scaled (Xr.SP, M_Half, Xr.P)
                and then CV.Is_Sum (R, CV.Const (Half), Xr.SP),
        Post => Xor_Ok (Xr, X, Y, R, Cx);

   procedure Lemma_Xor_At
     (Xr : Xor_Rec; X, Y, R : CV.Value; Cx : CE.Context;
      V : SA.Element_Array)
   with Ghost => Proof_Only, Global => null,
        Pre  => CE.Context_Ok (Cx) and then Xor_Ok (Xr, X, Y, R, Cx)
                and then Facts_At (Cx, V)
                and then Is_B (CV.EvalV (X, V))
                and then Is_B (CV.EvalV (Y, V)),
        Post => CV.Model_Fits and then Is_B (CV.EvalV (R, V))
                and then B_Of (CV.EvalV (R, V))
                         = (B_Of (CV.EvalV (X, V))
                            xor B_Of (CV.EvalV (Y, V)));

   --  assert_eq_bit: the xor of A and B (VT, its record X), asserted
   --  zero (A0). At values V where the facts hold, two bits so
   --  asserted are equal.
   type Eqb_Rec is record
      X  : Xor_Rec;
      VT : CV.Value;
      A0 : CE.Assert_Done;
   end record;

   No_Eqb : constant Eqb_Rec :=
     (X => No_Xor, VT => CV.Zero_Value, A0 => CE.No_Done)
   with Ghost => Proof_Only;

   function Eqb_Ok
     (Q : Eqb_Rec; X, Y : CV.Value; Cx : CE.Context) return Boolean
   is (Xor_Ok (Q.X, X, Y, Q.VT, Cx) and then CE.Done_Ok (Q.A0, Q.VT, Cx))
   with Ghost => Proof_Only, Global => null,
        Pre => CE.Context_Ok (Cx);

   procedure Lemma_Eqb_At
     (Q : Eqb_Rec; X, Y : CV.Value; Cx : CE.Context;
      V : SA.Element_Array)
   with Ghost => Proof_Only, Global => null,
        Pre  => CE.Context_Ok (Cx) and then Eqb_Ok (Q, X, Y, Cx)
                and then Facts_At (Cx, V)
                and then Is_B (CV.EvalV (X, V))
                and then Is_B (CV.EvalV (Y, V)),
        Post => B_Of (CV.EvalV (X, V)) = B_Of (CV.EvalV (Y, V));

   ----------------------------------------------------------------
   --  Narrow values: the entries of vectors of bits
   ----------------------------------------------------------------

   --  A narrow value as a value of the engine: the same terms.
   function Widen (A : CN.Value) return CV.Value is
     (N => A.N,
      T => [for I in CV.Value_Index =>
              (if I <= A.N then A.T (I) else CV.Blank)])
   with Global => null,
        Post => (if CN.Valid (A) then CV.Valid (Widen'Result));

   --  The same polynomial, so the same value at V.
   procedure Lemma_Widen (A : CN.Value; V : SA.Element_Array)
   with Ghost => Proof_Only, Global => null,
        Post => CV.Model_Fits and then CN.Model_Fits
                and then SA.Same (CV.EvalV (Widen (A), V),
                                  CN.EvalV (A, V));

   --  The bits of a vector, narrow values.
   type Bit_Vector is array (Natural range <>) of CN.Value;

   function All_Valid (A : Bit_Vector) return Boolean is
     (for all I in A'Range => CN.Valid (A (I)))
   with Global => null;

   ----------------------------------------------------------------
   --  lor_exclusive and the assertions, logic.h 192 to 221 and 278
   ----------------------------------------------------------------

   --  lor_exclusive, 278: a + b, for bits that are not both one.
   function Orx_Ok (X, Y, R : CV.Value) return Boolean is
     (CV.Model_Fits and then CV.Is_Sum (R, X, Y))
   with Ghost => Proof_Only, Global => null;

   procedure Lemma_Orx_B (A, B, R : Element)
   with Ghost => Proof_Only, Global => null,
        Pre  => Is_B (A) and then Is_B (B)
                and then not (B_Of (A) and then B_Of (B))
                and then SA.Same (R, SA."+" (A, B)),
        Post => Is_B (R) and then B_Of (R) = (B_Of (A) or else B_Of (B));

   procedure Lemma_Orx_At (X, Y, R : CV.Value; V : SA.Element_Array)
   with Ghost => Proof_Only, Global => null,
        Pre  => Orx_Ok (X, Y, R)
                and then Is_B (CV.EvalV (X, V))
                and then Is_B (CV.EvalV (Y, V))
                and then not (B_Of (CV.EvalV (X, V))
                              and then B_Of (CV.EvalV (Y, V))),
        Post => Is_B (CV.EvalV (R, V))
                and then B_Of (CV.EvalV (R, V))
                         = (B_Of (CV.EvalV (X, V))
                            or else B_Of (CV.EvalV (Y, V)));

   --  assert1, 192 to 195: lnot of the bit (VT, its record N),
   --  asserted zero (A).
   type A1_Rec is record
      N  : Not_Rec;
      VT : CV.Value;
      A  : CE.Assert_Done;
   end record;

   No_A1 : constant A1_Rec :=
     (N => No_Not, VT => CV.Zero_Value, A => CE.No_Done)
   with Ghost => Proof_Only;

   function A1_Ok (Q : A1_Rec; X : CV.Value; Cx : CE.Context)
     return Boolean
   is (Not_Ok (Q.N, X, Q.VT) and then CE.Done_Ok (Q.A, Q.VT, Cx))
   with Ghost => Proof_Only, Global => null,
        Pre => CE.Context_Ok (Cx);

   procedure Lemma_A1_At
     (Q : A1_Rec; X : CV.Value; Cx : CE.Context; V : SA.Element_Array)
   with Ghost => Proof_Only, Global => null,
        Pre  => CE.Context_Ok (Cx) and then A1_Ok (Q, X, Cx)
                and then Facts_At (Cx, V)
                and then Is_B (CV.EvalV (X, V)),
        Post => B_Of (CV.EvalV (X, V));

   --  assert_eq of two elements, 197 to 199: sub (a, b), as Sub
   --  writes it (Ng = -1 b, D = a + Ng), asserted zero (A).
   type AEq_Rec is record
      Ng, D : CV.Value;
      A     : CE.Assert_Done;
   end record;

   No_AEq : constant AEq_Rec :=
     (Ng | D => CV.Zero_Value, A => CE.No_Done)
   with Ghost => Proof_Only;

   function AEq_Ok (Q : AEq_Rec; X, Y : CV.Value; Cx : CE.Context)
     return Boolean
   is (CV.Model_Fits
       and then CV.Is_Scaled (Q.Ng, SA.Neg (SA.One), Y)
       and then CV.Is_Sum (Q.D, X, Q.Ng)
       and then CE.Done_Ok (Q.A, Q.D, Cx))
   with Ghost => Proof_Only, Global => null,
        Pre => CE.Context_Ok (Cx);

   procedure Lemma_AEq_At
     (Q : AEq_Rec; X, Y : CV.Value; Cx : CE.Context; V : SA.Element_Array)
   with Ghost => Proof_Only, Global => null,
        Pre  => CE.Context_Ok (Cx) and then AEq_Ok (Q, X, Y, Cx)
                and then Facts_At (Cx, V),
        Post => CV.Model_Fits
                and then SA.Same (CV.EvalV (X, V), CV.EvalV (Y, V));

   --  assert_is_bit, 218 to 221: v - v v (the product T, VV its value,
   --  then Sub's Ng and D), asserted zero (A). At V it gives v v = v;
   --  that v is then 0 or 1 needs a field without zero divisors, which
   --  the clause of the bits states.
   type Bit_Rec is record
      T     : CE.Times_Rec;
      VV    : CV.Value;
      Ng, D : CV.Value;
      A     : CE.Assert_Done;
   end record;

   No_Bit : constant Bit_Rec :=
     (T => CE.No_Times, VV | Ng | D => CV.Zero_Value, A => CE.No_Done)
   with Ghost => Proof_Only;

   function Bit_Ok (Q : Bit_Rec; X : CV.Value; Cx : CE.Context)
     return Boolean
   is (And_Ok (Q.T, X, X, Q.VV, Cx)
       and then AEq_Ok ((Q.Ng, Q.D, Q.A), X, Q.VV, Cx))
   with Ghost => Proof_Only, Global => null,
        Pre => CE.Context_Ok (Cx);

   procedure Lemma_Bit_At
     (Q : Bit_Rec; X : CV.Value; Cx : CE.Context; V : SA.Element_Array)
   with Ghost => Proof_Only, Global => null,
        Pre  => CE.Context_Ok (Cx) and then Bit_Ok (Q, X, Cx)
                and then Facts_At (Cx, V),
        Post => CV.Model_Fits
                and then SA.Same (SA."*" (CV.EvalV (X, V), CV.EvalV (X, V)),
                                  CV.EvalV (X, V));

   --  The coefficients of the plucker's polynomial of one bit, of x^0
   --  to x^3 (bit_plucker.h 131 to 137, a Poly of 4 coefficients), and
   --  those of the plucker of two bits.
   subtype Pow_Index is Natural range 0 .. 3;
   type Pluck_Coefs is array (Pow_Index) of Element;
   type Pluck_Table is array (0 .. 1) of Pluck_Coefs;

   --  An instance of the templates on a run's engine, so that each
   --  template is proved, until the check of the circuit instantiates
   --  them: one xor of two bits, then the assertion that they are equal
   --  (assert_eq_bit's form, lxor then assert0).
   procedure Templates_Instance
     (E  : in out CE.Engine;
      Cx : CE.Context;
      K  : CC.Certificate;
      A, B : CV.Value;
      R  : out CV.Value)
   with Pre  =>
           (Proof_Only =>
              CE.Engine_Ok (E, K) and then CE.Context_Ok (Cx)
              and then CE.Run_Ok (CE.Run, E, Cx, K)
              and then CV.Valid (A) and then CV.Valid (B)),
        Post =>
           (Proof_Only =>
              CE.Engine_Ok (E, K) and then CE.Run_Ok (CE.Run, E, Cx, K)
              and then CV.Valid (R));

end Catalogue_Sig;
