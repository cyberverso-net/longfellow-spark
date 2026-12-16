--  The templates of upstream's gadgets that read no shape (ADR 0095):
--  Logic (lib/circuits/logic/logic.h), BitAdder (bit_adder.h) and the
--  plucker's powers and bits (bit_plucker.h). Each runs the gadget's
--  operations over the engine in the order of upstream's code and
--  keeps the record of its last instance, which the caller copies to
--  its place in the layout.
--
--  A generic child of Catalogue_Hash, instantiated inside the run of a
--  catalogue on that run's engine: its records of the last instance
--  are then the run's own ghost state, and the run's contract does not
--  name them. The context and the certificate are parameters of each
--  template. The templates were local procedures of Catalogue_Hash.Run
--  before #261; their logic is unchanged.
--
--  Nothing here is trusted. The records and the contracts are ghost.
--
--  Proof status: proved in each instance (Gold on the records of the
--  instances, Silver on the engine's operations). Partition catalogue.
--
--  Constant time: NOT APPLICABLE. The templates run over public data,
--  the circuit and its certificate.

pragma SPARK_Mode (On);

with Interfaces; use Interfaces;
with Gadgets.Bits;
with Gadgets.Words;
with Catalogue_Polynomials_GF2_128;
with Catalogue_Values_GF2_128;

generic
   --  The engine of the run that instantiates the templates.
   E : in out CE.Engine;
package Catalogue_Hash.Templates is

   package CP renames Catalogue_Polynomials_GF2_128;
   package CV renames Catalogue_Values_GF2_128;

   use type GF2_128.Element;
   use type CE.Status;

   subtype Value is CV.Value;
   subtype Element is GF2_128.Element;

   One  : constant Element := CP.One;
   Zero : constant Element := CP.Zero;

   function All_Valid (A : Bit_Vector) return Boolean is
     (for all I in A'Range => CV.Valid (A (I)));

   function All_Valid (A : Word_Array) return Boolean is
     (for all I in A'Range => All_Valid (A (I)));

   Coef : constant Gadgets.Bits.Coefficients :=
     Gadgets.Bits.Interpolate;

   --  The run's state, and the context.
   function Ok (Cx : CE.Context; K : CC.Certificate)
     return Boolean
   is (CE.Engine_Ok (E, K) and then CE.Context_Ok (Cx));

   --  The witness holds while the run is not refused (ADR 0095).
   function Wit (Cx : CE.Context; K : CC.Certificate)
     return Boolean
   is (CE.Run_Ok (CE.Run, E, Cx, K))
   with Ghost => Proof_Only, Pre => CE.Context_Ok (Cx);

   --  A refusal is kept: a status other than Running stays.
   function Kept (S0 : CE.Status) return Boolean is
     (E.St = S0 or else E.St /= CE.Running)
   with Ghost => Proof_Only;

   --  The records of the last subtraction and of the last
   --  assert_is_bit, which the run copies to their places.
   Last_Ng  : Value := CV.Zero_Value with Ghost => Proof_Only;
   Bit_Done : Is_Bit_Rec := No_Bit with Ghost => Proof_Only;

   --  The records of the last instance of each logic gadget.
   Last_Not : Not_Rec := No_Not with Ghost => Proof_Only;
   Last_Or  : Or_Rec := No_Or with Ghost => Proof_Only;
   Last_Ch  : Ch_Rec :=
     (XY | T => CE.No_Times, NX => No_Not,
      VXY | VNX | VT => CV.Zero_Value)
   with Ghost => Proof_Only;
   Last_Maj : Maj_Rec :=
     (G | T => CE.No_Times, VP | VG | VT => CV.Zero_Value)
   with Ghost => Proof_Only;
   Last_Chs  : Ch_Recs := [others => No_Ch_Rec] with Ghost => Proof_Only;
   Last_Majs : Maj_Recs := [others => No_Maj_Rec]
   with Ghost => Proof_Only;
   Last_A1  : A1_Rec := No_A1 with Ghost => Proof_Only;
   Last_AEq : AEq_Rec := (VT => CV.Zero_Value, A => CE.No_Done)
   with Ghost => Proof_Only;
   Last_Imp : Imp_Rec :=
     (NA => No_Not, O => No_Or, A1 => No_A1,
      VNA | VT => CV.Zero_Value)
   with Ghost => Proof_Only;
   Last_Xor3 : Xor3_Rec := [others => CV.Zero_Value]
   with Ghost => Proof_Only;

   --  The tables of the last reductions, and the records of the last
   --  comparisons with a constant.
   Last_Eq   : Eq_Table := [others => [others => No_Eq_Cell]]
   with Ghost => Proof_Only;
   Last_Lt   : Lt_Table := [others => [others => No_Lt_Cell]]
   with Ghost => Proof_Only;
   Last_Veq  : Veq_Rec :=
     (B  => [others => CV.Zero_Value],
      Tb => [others => [others => No_Eq_Cell]])
   with Ghost => Proof_Only;
   Last_Vleq : Vleq_Rec :=
     (B  => [others => CV.Zero_Value],
      Tb => [others => [others => No_Lt_Cell]],
      VT => CV.Zero_Value, N => No_Not)
   with Ghost => Proof_Only;

   --  The records of the last powers and of the last four bits, and
   --  of the last element plucked.
   Last_Powers : Pow_Times := [others => CE.No_Times]
   with Ghost => Proof_Only;
   Last_Pluck  : Pluck_Rec := [others => No_Pluck_Row]
   with Ghost => Proof_Only;
   Last_Row    : Pluck_Row := No_Pluck_Row with Ghost => Proof_Only;
   Last_Afe    : Afe_Table := [others => [others => No_Afe_Cell]]
   with Ghost => Proof_Only;
   Last_Add    : Add_Table := [others => [others => No_Add_Cell]]
   with Ghost => Proof_Only;
   Last_Eqm    : Eqm_Table := [others => [others => No_Eqm_Cell]]
   with Ghost => Proof_Only;
   Last_Eqmod  : Eqmod_Rec :=
     (Afe => [others => [others => No_Afe_Cell]], AA => CV.Zero_Value,
      Eqm => [others => [others => No_Eqm_Cell]],
      Prod => CV.Zero_Value, Ad => CE.No_Done)
   with Ghost => Proof_Only;
   Last_Elem   : Elem_Rec :=
     (Xi => [others => CV.Zero_Value], T => [others => CE.No_Times],
      Q  => [others => No_Pluck_Row])
   with Ghost => Proof_Only;

   function Bit (B : Boolean) return Value is
     (CV.Const (if B then One else Zero))
   with Post => CV.Valid (Bit'Result);

   function Var (I : Natural) return Value is (CV.Var (I))
   with Post => CV.Valid (Var'Result);

   --  The engine's operations.

   procedure Add
     (Cx : CE.Context; K : CC.Certificate;
      X, Y : Value; R : out Value)
   with Pre  =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then CV.Valid (X)
              and then CV.Valid (Y)),
        Post =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K)
              and then Kept (E.St'Old) and then CV.Valid (R)
              and then
              (if E.St = CE.Running then
                 CV.Model_Fits and then CV.Is_Sum (R, X, Y)));

   procedure Scale
     (Cx : CE.Context; K : CC.Certificate;
      C : Element; X : Value; R : out Value)
   with Pre  =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then CV.Valid (X)),
        Post =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K)
              and then Kept (E.St'Old) and then CV.Valid (R)
              and then
              (if E.St = CE.Running then
                 CV.Model_Fits and then CV.Is_Scaled (R, C, X)));

   --  X - Y; in characteristic two, X + Y.
   procedure Sub
     (Cx : CE.Context; K : CC.Certificate;
      X, Y : Value; R : out Value)
   with Pre  =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then CV.Valid (X)
              and then CV.Valid (Y)),
        Post =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K)
              and then Kept (E.St'Old) and then CV.Valid (R)
              and then
              (if E.St = CE.Running then
                 CV.Model_Fits
                 and then CV.Is_Scaled (Last_Ng, SA.Neg (One), Y)
                 and then CV.Is_Sum (R, X, Last_Ng)));

   procedure Times
     (Cx : CE.Context; K : CC.Certificate;
      X, Y : Value; R : out Value;
      Pts  : CE.Point_Flags := CE.All_Points)
   with Pre  =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then CV.Valid (X)
              and then CV.Valid (Y)),
        Post =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K)
              and then Kept (E.St'Old) and then CV.Valid (R)
              and then
              (if E.St = CE.Running then
                 CE.Times_Ok (CE.Last_Times, Cx)
                 and then CV.Same_Value (CE.Last_Times.X, X)
                 and then CV.Same_Value (CE.Last_Times.Y, Y)
                 and then CV.Same_Value (CE.Last_Times.R, R)));

   procedure Assert0
     (Cx : CE.Context; K : CC.Certificate;
      X : Value)
   with Pre  =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then CV.Valid (X)),
        Post =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then Kept (E.St'Old)
              and then
              (if E.St = CE.Running then
                 CE.Done_Ok (CE.Last_Assert, X, Cx)));

   ----------------------------------------------------------------
   --  Logic, lib/circuits/logic/logic.h
   ----------------------------------------------------------------

   --  lnot, 236 to 242: 1 - x.
   procedure Lnot
     (Cx : CE.Context; K : CC.Certificate;
      X : Value; R : out Value)
   with Pre  =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then CV.Valid (X)),
        Post =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then Kept (E.St'Old)
              and then CV.Valid (R)
              and then
              (if E.St = CE.Running then Not_Ok (Last_Not, X, R)));

   --  land, 244 to 247: a b.
   procedure Land
     (Cx : CE.Context; K : CC.Certificate;
      A, B : Value; R : out Value)
   with Pre  =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then CV.Valid (A)
              and then CV.Valid (B)),
        Post =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then Kept (E.St'Old)
              and then CV.Valid (R)
              and then
              (if E.St = CE.Running then
                 And_Ok (CE.Last_Times, A, B, R, Cx)));

   --  A product, its record read as And_Ok, on given binding points.
   procedure Times_Cell
     (Cx : CE.Context; K : CC.Certificate;
      X, Y : Value; R : out Value;
      Pts  : CE.Point_Flags := CE.All_Points)
   with Pre  =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then CV.Valid (X)
              and then CV.Valid (Y)),
        Post =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then Kept (E.St'Old)
              and then CV.Valid (R)
              and then
              (if E.St = CE.Running then
                 And_Ok (CE.Last_Times, X, Y, R, Cx)));

   --  One term of a plucking polynomial: T = C X, S = R + T.
   procedure Pluck_Term
     (Cx : CE.Context; K : CC.Certificate;
      C : Element; X, R : Value; T, S : out Value)
   with Pre  =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then CV.Valid (X)
              and then CV.Valid (R)),
        Post =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then Kept (E.St'Old)
              and then CV.Valid (T) and then CV.Valid (S)
              and then
              (if E.St = CE.Running then Pluck_Cell_Ok (T, S, R, C, X)));

   --  lxor, 258 to 263, in characteristic two (lxor_aux, 1083): a + b.
   procedure Lxor
     (Cx : CE.Context; K : CC.Certificate;
      A, B : Value; R : out Value)
   with Pre  =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then CV.Valid (A)
              and then CV.Valid (B)),
        Post =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then Kept (E.St'Old)
              and then CV.Valid (R)
              and then (if E.St = CE.Running then Xor_Ok (A, B, R)));

   --  lor, 265 to 269: not (not a and not b).
   procedure Lor
     (Cx : CE.Context; K : CC.Certificate;
      A, B : Value; R : out Value)
   with Pre  =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then CV.Valid (A)
              and then CV.Valid (B)),
        Post =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then Kept (E.St'Old)
              and then CV.Valid (R)
              and then
              (if E.St = CE.Running then Or_Ok (Last_Or, A, B, R, Cx)));

   --  lor_exclusive, 278: a + b, for terms that are not both one.
   procedure Lor_Exclusive
     (Cx : CE.Context; K : CC.Certificate;
      A, B : Value; R : out Value)
   with Pre  =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then CV.Valid (A)
              and then CV.Valid (B)),
        Post =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then Kept (E.St'Old)
              and then CV.Valid (R)
              and then (if E.St = CE.Running then Xor_Ok (A, B, R)));

   --  lCh, 286 to 290: x y + (1 - x) z.
   procedure LCh
     (Cx : CE.Context; K : CC.Certificate;
      X, Y, Z : Value; R : out Value)
   with Pre  =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then CV.Valid (X)
              and then CV.Valid (Y)
              and then CV.Valid (Z)),
        Post =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then Kept (E.St'Old)
              and then CV.Valid (R)
              and then
              (if E.St = CE.Running then
                 Ch_Ok (Last_Ch, X, Y, Z, R, Cx)));

   --  lMaj, 293 to 299: x y + (x + y) z.
   procedure LMaj
     (Cx : CE.Context; K : CC.Certificate;
      X, Y, Z : Value; R : out Value)
   with Pre  =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then CV.Valid (X)
              and then CV.Valid (Y)
              and then CV.Valid (Z)),
        Post =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then Kept (E.St'Old)
              and then CV.Valid (R)
              and then
              (if E.St = CE.Running then
                 Maj_Ok (Last_Maj, X, Y, Z, R, Cx)));

   --  lCh and lMaj on the 32 bits of three words (the loops of
   --  flatsha256_circuit.h 118 to 120 and 124 to 126), each keeping
   --  the records of its 32 instances.
   procedure Ch_Word
     (Cx : CE.Context; K : CC.Certificate;
      X, Y, Z : Word; R : out Word)
   with Pre  =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then All_Valid (X)
              and then All_Valid (Y) and then All_Valid (Z)),
        Post =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then Kept (E.St'Old)
              and then All_Valid (R)
              and then
              (if E.St = CE.Running then
                 (for all I in Gadgets.Bit_Index =>
                    Ch_Ok (Last_Chs (I), X (I), Y (I), Z (I), R (I),
                           Cx))));

   procedure Maj_Word
     (Cx : CE.Context; K : CC.Certificate;
      X, Y, Z : Word; R : out Word)
   with Pre  =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then All_Valid (X)
              and then All_Valid (Y) and then All_Valid (Z)),
        Post =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then Kept (E.St'Old)
              and then All_Valid (R)
              and then
              (if E.St = CE.Running then
                 (for all I in Gadgets.Bit_Index =>
                    Maj_Ok (Last_Majs (I), X (I), Y (I), Z (I), R (I),
                            Cx))));

   --  vbit, 778 to 784: the low N bits of V as constants.
   procedure Vbit (V : Unsigned_64; A : out Bit_Vector)
   with Post =>
          (Proof_Only =>
             All_Valid (A)
             and then
             (for all I in A'Range =>
                CV.Same_Value (A (I), VBit_Of (V, I - A'First))));

   --  eq_reduce, 1226 to 1237: the bits of A and B equal from I0 to
   --  I1 - 1, by halves.
   procedure Eq_Reduce
     (Cx : CE.Context; K : CC.Certificate;
      I0, I1 : Natural; A, B : Bit_Vector; R : out Value)
   with Pre  =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then All_Valid (A)
              and then All_Valid (B)
              and then A'Last < Natural'Last
              and then B'Last < Natural'Last
              and then I0 >= A'First and then I0 >= B'First
              and then I1 <= A'Last + 1 and then I1 <= B'Last + 1
              and then I1 <= Red_Pos'Last),
        Post =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then Kept (E.St'Old)
              and then CV.Valid (R)
              and then
              (if E.St = CE.Running and then I0 < I1 then
                 Eq_Ok (Last_Eq, I0, I1, A, B, Cx)
                 and then CV.Same_Value (Last_Eq (I1) (I0).R, R))),
        Subprogram_Variant => (Decreases => I1 - I0);

   --  lt_reduce, 1182 to 1197: Eq and Lt of A and B from I0 to I1 - 1.
   procedure Lt_Reduce
     (Cx : CE.Context; K : CC.Certificate;
      I0, I1 : Natural; A, B : Bit_Vector; Eq, Lt : out Value)
   with Pre  =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then All_Valid (A)
              and then All_Valid (B)
              and then I0 < I1
              and then A'Last < Natural'Last
              and then B'Last < Natural'Last
              and then I0 >= A'First and then I0 >= B'First
              and then I1 <= A'Last + 1 and then I1 <= B'Last + 1
              and then I1 <= Red_Pos'Last),
        Post =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then Kept (E.St'Old)
              and then CV.Valid (Eq) and then CV.Valid (Lt)
              and then
              (if E.St = CE.Running then
                 Lt_Ok (Last_Lt, I0, I1, A, B, Cx)
                 and then CV.Same_Value (Last_Lt (I1) (I0).Eq, Eq)
                 and then CV.Same_Value (Last_Lt (I1) (I0).Lt, Lt))),
        Subprogram_Variant => (Decreases => I1 - I0);

   --  veq, 925 to 932: the bits of A equal the constant V.
   procedure Veq
     (Cx : CE.Context; K : CC.Certificate;
      A : Bit_Vector; V : Unsigned_64; R : out Value)
   with Pre  =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then All_Valid (A)
              and then A'First = 0
              and then A'Last = 7),
        Post =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then Kept (E.St'Old)
              and then CV.Valid (R)
              and then
              (if E.St = CE.Running then Veq_Ok (Last_Veq, A, V, R, Cx)));

   --  vlt, 934 to 937: A below B.
   procedure Vlt
     (Cx : CE.Context; K : CC.Certificate;
      A, B : Bit_Vector; R : out Value)
   with Pre  =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then All_Valid (A)
              and then All_Valid (B)
              and then A'First = 0 and then B'First = 0
              and then A'Last = 7 and then B'Last = 7),
        Post =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then Kept (E.St'Old)
              and then CV.Valid (R)
              and then
              (if E.St = CE.Running then
                 Lt_Ok (Last_Lt, 0, 8, A, B, Cx)
                 and then CV.Same_Value (Last_Lt (8) (0).Lt, R)));

   --  vleq, 952 to 956: A at most the constant V, as not (V < A).
   procedure Vleq
     (Cx : CE.Context; K : CC.Certificate;
      A : Bit_Vector; V : Unsigned_64; R : out Value)
   with Pre  =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then All_Valid (A)
              and then A'First = 0
              and then A'Last = 7),
        Post =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then Kept (E.St'Old)
              and then CV.Valid (R)
              and then
              (if E.St = CE.Running then Vleq_Ok (Last_Vleq, A, V, R, Cx)));

   --  assert1, 192 to 195.
   procedure Assert1
     (Cx : CE.Context; K : CC.Certificate;
      X : Value)
   with Pre  => (Proof_Only => Ok (Cx, K) and then Wit (Cx, K)
   and then CV.Valid (X)),
        Post =>
          (Proof_Only =>
             Ok (Cx, K) and then Wit (Cx, K) and then Kept (E.St'Old)
             and then
             (if E.St = CE.Running then A1_Ok (Last_A1, X, Cx)));

   --  assert_eq, 201 to 203.
   procedure Assert_Eq
     (Cx : CE.Context; K : CC.Certificate;
      A, B : Value)
   with Pre  =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then CV.Valid (A)
              and then CV.Valid (B)),
        Post =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then Kept (E.St'Old)
              and then
              (if E.St = CE.Running then AEq_Ok (Last_AEq, A, B, Cx)));

   --  assert_implies, 204 to 206, with limplies, 272 to 275.
   procedure Assert_Implies
     (Cx : CE.Context; K : CC.Certificate;
      A, B : Value)
   with Pre  =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then CV.Valid (A)
              and then CV.Valid (B)),
        Post =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then Kept (E.St'Old)
              and then
              (if E.St = CE.Running then Imp_Ok (Last_Imp, A, B, Cx)));

   --  assert_is_bit, 218 to 221: v - v v = 0.
   procedure Assert_Is_Bit
     (Cx : CE.Context; K : CC.Certificate;
      V : Value)
   with Pre  => (Proof_Only => Ok (Cx, K) and then Wit (Cx, K)
   and then CV.Valid (V)),
        Post =>
          (Proof_Only =>
             Ok (Cx, K) and then Wit (Cx, K) and then Kept (E.St'Old)
             and then
             (if E.St = CE.Running then
                CV.Same_Value (Bit_Done.V, V)
                and then Is_Bit_Ok (Bit_Done, Cx)));

   ----------------------------------------------------------------
   --  BitAdder, lib/circuits/logic/bit_adder.h 93 to 140
   ----------------------------------------------------------------

   --  The constants x^(2^i), 97 to 103, and x^(2^32).
   function A2I (I : Gadgets.Bit_Count) return Element is
     (Gadgets.Words.Alpha_2 (I));

   --  as_field_element, 107 to 113: the product over i of
   --  mux (v_i, x^(2^i), 1) = v_i x^(2^i) + (1 - v_i), by halves.
   procedure As_Field_Element_Range
     (Cx : CE.Context; K : CC.Certificate;
      I0, I1 : Natural; V : Word; R : out Value)
   with Pre  =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then All_Valid (V)
              and then I1 <= 32),
        Post =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then Kept (E.St'Old)
              and then CV.Valid (R)
              and then
              (if E.St = CE.Running and then I0 < I1 then
                 Afe_Ok (Last_Afe, I0, I1, V, Cx)
                 and then CV.Same_Value (Last_Afe (I1) (I0).R, R))),
        Subprogram_Variant => (Decreases => I1 - I0);

   procedure As_Field_Element
     (Cx : CE.Context; K : CC.Certificate;
      V : Word; R : out Value)
   with Pre  =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then All_Valid (V)),
        Post =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then Kept (E.St'Old)
              and then CV.Valid (R)
              and then
              (if E.St = CE.Running then
                 Afe_Ok (Last_Afe, 0, 32, V, Cx)
                 and then CV.Same_Value (Last_Afe (32) (0).R, R)));

   --  add (vector), 121 to 124: the product of the words' elements,
   --  by halves.
   procedure Add_List_Range
     (Cx : CE.Context; K : CC.Certificate;
      I0, I1 : Natural; L : Word_Array; R : out Value)
   with Pre  =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then All_Valid (L)
              and then L'Last < Natural'Last
              and then I0 >= L'First and then I1 <= L'Last + 1
              and then I1 <= Red_Pos'Last),
        Post =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then Kept (E.St'Old)
              and then CV.Valid (R)
              and then
              (if E.St = CE.Running and then I0 < I1 then
                 Add_Ok (Last_Add, I0, I1, L, Cx)
                 and then CV.Same_Value (Last_Add (I1) (I0).R, R))),
        Subprogram_Variant => (Decreases => I1 - I0);

   --  The factors b - p_i aa of assert_eqmod, by halves.
   procedure Eqmod_Range
     (Cx : CE.Context; K : CC.Certificate;
      I0, I1 : Natural; B, AA : Value; R : out Value)
   with Pre  =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then CV.Valid (B)
              and then CV.Valid (AA)
              and then I1 <= 7),
        Post =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then Kept (E.St'Old)
              and then CV.Valid (R)
              and then
              (if E.St = CE.Running and then I0 < I1 then
                 Eqm_Ok (Last_Eqm, I0, I1, B, AA, Cx)
                 and then CV.Same_Value (Last_Eqm (I1) (I0).R, R))),
        Subprogram_Variant => (Decreases => I1 - I0);

   --  assert_eqmod, 127 to 140: the word A equals the element B
   --  modulo 2^32, with N terms.
   procedure Assert_Eqmod
     (Cx : CE.Context; K : CC.Certificate;
      A : Word; B : Value; N : Natural)
   with Pre  =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then All_Valid (A)
              and then CV.Valid (B)
              and then N in Gadgets.Words.Term_Count),
        Post =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then Kept (E.St'Old)
              and then
              (if E.St = CE.Running then
                 Eqmod_Ok (Last_Eqmod, A, B, N, Cx)));

   ----------------------------------------------------------------
   --  BitPlucker, lib/circuits/logic/bit_plucker.h 104 to 170, and
   --  Polynomial::eval, lib/algebra/polynomial.h 36 to 67
   ----------------------------------------------------------------

   subtype Power_Values is Pow_Values;

   --  powers_of_x, polynomial.h 36 to 51: x^k = x^(k - k/2) x^(k/2).
   --  Only x, x^2 and x^4 are binding points (ADR 0095); with
   --  Points False, none is: the bits are computed again.
   procedure Powers_Of_X
     (Cx : CE.Context; K : CC.Certificate;
      X : Value; Xi : out Power_Values; Points : Boolean)
   with Pre  =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then CV.Valid (X)),
        Post =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then Kept (E.St'Old)
              and then (for all I in Xi'Range => CV.Valid (Xi (I)))
              and then
              (if E.St = CE.Running then
                 Powers_Ok (Last_Powers, Xi, X, True, Cx)));

   subtype Four_Bits is Bit_Vector (0 .. 3);

   --  Bit KB, P.eval (plucker_[KB], e), 140 to 151: from zero, add
   --  the coefficients times the powers.
   procedure Pluck_Row_Of
     (Cx : CE.Context; K : CC.Certificate;
      KB : Natural; Xi : Power_Values; Out_Bit : out Value)
   with Pre  =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then KB <= 3
              and then (for all I in Xi'Range => CV.Valid (Xi (I)))),
        Post =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then Kept (E.St'Old)
              and then CV.Valid (Out_Bit)
              and then
              (if E.St = CE.Running then
                 CV.Model_Fits
                 and then Pluck_Row_Ok (Last_Row, Coef, Xi, KB)
                 and then CV.Same_Value (Out_Bit, Last_Row.Acc (15))));

   --  The four bits, P.eval (plucker_[k], e) for k < 4, 140 to 151.
   procedure Bits_Of_Powers
     (Cx : CE.Context; K : CC.Certificate;
      Xi : Power_Values; Out_Bits : out Four_Bits)
   with Pre  =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K)
              and then (for all I in Xi'Range => CV.Valid (Xi (I)))),
        Post =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then Kept (E.St'Old) and then
              (for all I in Out_Bits'Range => CV.Valid (Out_Bits (I)))
              and then
              (if E.St = CE.Running then
                 Pluck_Ok (Last_Pluck, Coef, Xi, Out_Bits)));

   --  The bits of an element, with its powers' binding points.
   procedure Plucker_Bits
     (Cx : CE.Context; K : CC.Certificate;
      X : Value; Out_Bits : out Four_Bits)
   with Pre  =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then CV.Valid (X)),
        Post =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then Kept (E.St'Old) and then
              (for all I in Out_Bits'Range => CV.Valid (Out_Bits (I)))
              and then
              (if E.St = CE.Running then
                 Elem_Ok (Last_Elem, X, True, Coef, Out_Bits, Cx)));

end Catalogue_Hash.Templates;
