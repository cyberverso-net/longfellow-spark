pragma SPARK_Mode (On);

with Ada.Unchecked_Deallocation;
with Interfaces;     use Interfaces;
with GF2_128;
with Gadgets.Bits;
with Field_GF2_128;
with Field_GF2_128.Laws;
with Gadgets.Words;
with Sha256;
with Catalogue_Polynomials_GF2_128;
with Catalogue_Values_GF2_128;
with Catalogue_Forms_GF2_128;
with Catalogue_Unfolding_GF2_128;
with Circuit_Reader_GF2_128;
with Circuit_Status;
with Catalogue_Hash.Steps;

package body Catalogue_Hash is

   package CP renames Catalogue_Polynomials_GF2_128;
   package CV renames Catalogue_Values_GF2_128;
   package ST renames Catalogue_Hash.Steps;

   use type GF2_128.Element;
   use type CE.Status;
   use type CF.Pool_Access;
   use type CF.Start_Access;
   use type CF.Assert_Access;
   use type CF.Forms_Status;

   subtype Value is CV.Value;
   subtype Element is GF2_128.Element;

   One  : constant Element := CP.One;
   Zero : constant Element := CP.Zero;

   subtype Byte_Bits is Bit_Vector (0 .. 7);
   type Words_Ptr is access Word_Array;

   procedure Free is new Ada.Unchecked_Deallocation
     (Word_Array, Words_Ptr);

   function All_Valid (A : Bit_Vector) return Boolean is
     (for all I in A'Range => CV.Valid (A (I)));

   function All_Valid (A : Word_Array) return Boolean is
     (for all I in A'Range => All_Valid (A (I)));

   --  The square and the fourth power of each element of the traces,
   --  after their binding points: one term each, since the element is a
   --  variable. The four bits of an element are computed again from
   --  them, with no binding point (ADR 0095, one pluck per element).
   type Power_Pair is record
      X2, X4 : CP.Term;
   end record;
   type Power_Table is array (0 .. Elements - 1) of Power_Pair;
   type Power_Ptr is access Power_Table;

   procedure Free is new Ada.Unchecked_Deallocation (Power_Table, Power_Ptr);

   --  The state after round T at its ports: the state before it shifted,
   --  with the new e and the new a of the round's record. Apart from
   --  Round_Step's body, where the provers did not reach it.
   procedure Lemma_S_Ports_Next
     (S  : Word_Array; R : Round_Rec; Tw : Trace_Recs; Hw : H0_Recs;
      Bk : Block_Index; T : Round_Index)
   with Ghost => Proof_Only, Global => null,
        Pre  => S'First = 0 and then S'Last = 7
                and then Round_Ports (R, Tw, Hw, Bk, T)
                and then S (1) = R.Sv (0) and then S (2) = R.Sv (1)
                and then S (3) = R.Sv (2) and then S (5) = R.Sv (4)
                and then S (6) = R.Sv (5) and then S (7) = R.Sv (6)
                and then S (4) = R.Oe and then S (0) = R.Oa,
        Post => S_Ports (S, Tw, Hw, Bk, T + 1);

   ---------
   -- Run --
   ---------

   procedure Run
     (Cx : CE.Context;
      K  : CC.Certificate;
      E  : in out CE.Engine)
   is
      --  The records of G1 and of the unpacks are carried, not read, in
      --  the run: their bodies are hidden, given by Lemma_G1_Intro,
      --  Lemma_Kept_Intro, Lemma_Unpack_Elem_Intro and
      --  Lemma_Word_Rec_Intro; those of the words recorded too, given by
      --  Lemma_Tw_Put, Lemma_Hw_Put, Lemma_Words_Start and
      --  Lemma_Words_Next. The ports are carried too: Same_Word's body
      --  is hidden, given by Lemma_Same_Word_Intro and
      --  Lemma_Same_Word_Refl. So are the schedule records, given by
      --  Lemma_Sched_Intro and the steps of Sc_Upto, and the records of
      --  the rounds and of the new state.
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", G1_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Kept_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Unpack_Elem_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Word_Rec_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Tw_Upto);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Hw_Upto);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Same_Word);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Sched_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Sc_Upto);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Round_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Rd_Upto);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Final_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Fn_Upto);
      Coef : constant Gadgets.Bits.Coefficients := Gadgets.Bits.Interpolate;

      --  The run's state, and the context, which a nested subprogram
      --  does not see from Run's precondition.
      function Ok return Boolean is
        (CE.Engine_Ok (E, K) and then CE.Context_Ok (Cx));

      --  The witness holds while the run is not refused (ADR 0095).
      function Wit return Boolean is (CE.Run_Ok (CE.Run, E, Cx, K))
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

      --  The bit inputs below N are recorded.
      function Bits_Upto (N : Natural) return Boolean is
        (for all J in Bit_Var =>
           (if J < N and then Is_Bit_Input (J) then
              CV.Same_Value (Shape.Bits (J).V, CV.Var (J))
              and then Is_Bit_Ok (Shape.Bits (J), Cx)))
      with Ghost => Proof_Only, Pre => CE.Context_Ok (Cx);

      --  Every bit input recorded, while the run is not refused.
      function Bits_Kept return Boolean is
        (if E.St = CE.Running then Bits_Upto (Last_Bit_Var + 1))
      with Ghost => Proof_Only, Pre => CE.Context_Ok (Cx);

      --  The record of the element being plucked in G1, and of the last
      --  word unpacked.
      Last_G1     : G1_Rec := No_G1 with Ghost => Proof_Only;
      Last_Unpack : Unpack_Rec := No_Unpack with Ghost => Proof_Only;

      --  The elements below N are recorded (G1).
      function G1_Upto (N : Natural) return Boolean is
        (for all El in Elem_Index =>
           (if El < N then G1_Ok (Shape.G1 (El), El, Cx)))
      with Ghost => Proof_Only, Pre => CE.Context_Ok (Cx);

      --  The record of the last word unpacked, with the word.
      Last_Word : Word_Rec := No_Word_Rec with Ghost => Proof_Only;

      --  The words recorded (Tw_Upto and Hw_Upto), and the records of
      --  the schedule, the rounds and the new state up to the one that
      --  word K of block Bk follows, while the run is not refused.
      function Words_Upto (Bk, K, I : Natural) return Boolean is
        (if E.St = CE.Running then
           Tw_Upto (Shape.Tw, Shape.G1, Cx, Bk, K)
           and then Hw_Upto (Shape.Hw, Shape.G1, Cx, Bk, I)
           and then Sc_Upto (Shape.Sc, Shape.Tw, Cx, Bk,
                             Natural'Min (K, 48) + 16)
           and then Rd_Upto (Shape.Rd, Shape.Tw, Shape.Hw, Cx, Bk,
                             (if K < 48 then 0
                              else Natural'Min ((K - 48) / 2, 64)))
           and then Fn_Upto (Shape.Fn, Shape.Tw, Shape.Hw, Cx, Bk,
                             (if K < 176 then 0 else K - 176)))
      with Ghost => Proof_Only, Pre => CE.Context_Ok (Cx);

      function Bit (B : Boolean) return Value is
        (CV.Const (if B then One else Zero))
      with Post => CV.Valid (Bit'Result);

      function Var (I : Natural) return Value is (CV.Var (I))
      with Post => CV.Valid (Var'Result);

      --  The engine's operations.

      procedure Add (X, Y : Value; R : out Value)
      with Pre  =>
              (Proof_Only =>
                 Ok and then Wit and then CV.Valid (X) and then CV.Valid (Y)),
           Post =>
              (Proof_Only =>
                 Ok and then Wit and then Kept (E.St'Old) and then CV.Valid (R)
                 and then
                 (if E.St = CE.Running then
                    CV.Model_Fits and then CV.Is_Sum (R, X, Y)))
      is
      begin
         CE.Add (E, X, Y, R);
      end Add;

      procedure Scale (C : Element; X : Value; R : out Value)
      with Pre  =>
              (Proof_Only =>
                 Ok and then Wit and then CV.Valid (X)),
           Post =>
              (Proof_Only =>
                 Ok and then Wit and then Kept (E.St'Old) and then CV.Valid (R)
                 and then
                 (if E.St = CE.Running then
                    CV.Model_Fits and then CV.Is_Scaled (R, C, X)))
      is
      begin
         CE.Scale (E, C, X, R);
      end Scale;

      --  X - Y; in characteristic two, X + Y.
      procedure Sub (X, Y : Value; R : out Value)
      with Pre  =>
              (Proof_Only =>
                 Ok and then Wit and then CV.Valid (X) and then CV.Valid (Y)),
           Post =>
              (Proof_Only =>
                 Ok and then Wit and then Kept (E.St'Old) and then CV.Valid (R)
                 and then
                 (if E.St = CE.Running then
                    CV.Model_Fits
                    and then CV.Is_Scaled (Last_Ng, SA.Neg (One), Y)
                    and then CV.Is_Sum (R, X, Last_Ng)))
      is
         T : Value;
      begin
         Scale (SA.Neg (One), Y, T);
         Last_Ng := T;
         Add (X, T, R);
      end Sub;

      procedure Times
        (X, Y : Value; R : out Value;
         Pts  : CE.Point_Flags := CE.All_Points)
      with Pre  =>
              (Proof_Only =>
                 Ok and then Wit and then CV.Valid (X) and then CV.Valid (Y)),
           Post =>
              (Proof_Only =>
                 Ok and then Wit and then Kept (E.St'Old) and then CV.Valid (R)
                 and then
                 (if E.St = CE.Running then
                    CE.Times_Ok (CE.Last_Times, Cx)
                    and then CV.Same_Value (CE.Last_Times.X, X)
                    and then CV.Same_Value (CE.Last_Times.Y, Y)
                    and then CV.Same_Value (CE.Last_Times.R, R)))
      is
      begin
         CE.Times (E, Cx, K, X, Y, R, Pts);
      end Times;

      procedure Assert0 (X : Value)
      with Pre  =>
              (Proof_Only =>
                 Ok and then Wit and then CV.Valid (X)),
           Post =>
              (Proof_Only =>
                 Ok and then Wit and then Kept (E.St'Old)
                 and then
                 (if E.St = CE.Running then
                    CE.Done_Ok (CE.Last_Assert, X, Cx)))
      is
      begin
         CE.Assert0 (E, Cx, K, X);
      end Assert0;

      ----------------------------------------------------------------
      --  Logic, lib/circuits/logic/logic.h
      ----------------------------------------------------------------

      --  lnot, 236 to 242: 1 - x.
      procedure Lnot (X : Value; R : out Value)
      with Pre  =>
              (Proof_Only =>
                 Ok and then Wit and then CV.Valid (X)),
           Post =>
              (Proof_Only =>
                 Ok and then Wit and then Kept (E.St'Old)
                 and then CV.Valid (R)
                 and then
                 (if E.St = CE.Running then Not_Ok (Last_Not, X, R)))
      is
      begin
         Sub (Bit (True), X, R);
         Last_Not := (Ng => Last_Ng);
      end Lnot;

      --  land, 244 to 247: a b.
      procedure Land (A, B : Value; R : out Value)
      with Pre  =>
              (Proof_Only =>
                 Ok and then Wit and then CV.Valid (A) and then CV.Valid (B)),
           Post =>
              (Proof_Only =>
                 Ok and then Wit and then Kept (E.St'Old)
                 and then CV.Valid (R)
                 and then
                 (if E.St = CE.Running then
                    And_Ok (CE.Last_Times, A, B, R, Cx)))
      is
      begin
         Times (A, B, R);
      end Land;

      --  A product, its record read as And_Ok, on given binding points.
      procedure Times_Cell
        (X, Y : Value; R : out Value;
         Pts  : CE.Point_Flags := CE.All_Points)
      with Pre  =>
              (Proof_Only =>
                 Ok and then Wit and then CV.Valid (X) and then CV.Valid (Y)),
           Post =>
              (Proof_Only =>
                 Ok and then Wit and then Kept (E.St'Old)
                 and then CV.Valid (R)
                 and then
                 (if E.St = CE.Running then
                    And_Ok (CE.Last_Times, X, Y, R, Cx)))
      is
      begin
         Times (X, Y, R, Pts);
      end Times_Cell;

      --  One term of a plucking polynomial: T = C X, S = R + T.
      procedure Pluck_Term
        (C : Element; X, R : Value; T, S : out Value)
      with Pre  =>
              (Proof_Only =>
                 Ok and then Wit and then CV.Valid (X) and then CV.Valid (R)),
           Post =>
              (Proof_Only =>
                 Ok and then Wit and then Kept (E.St'Old)
                 and then CV.Valid (T) and then CV.Valid (S)
                 and then
                 (if E.St = CE.Running then Pluck_Cell_Ok (T, S, R, C, X)))
      is
      begin
         Scale (C, X, T);
         Add (R, T, S);
      end Pluck_Term;

      --  lxor, 258 to 263, in characteristic two (lxor_aux, 1083): a + b.
      procedure Lxor (A, B : Value; R : out Value)
      with Pre  =>
              (Proof_Only =>
                 Ok and then Wit and then CV.Valid (A) and then CV.Valid (B)),
           Post =>
              (Proof_Only =>
                 Ok and then Wit and then Kept (E.St'Old)
                 and then CV.Valid (R)
                 and then (if E.St = CE.Running then Xor_Ok (A, B, R)))
      is
      begin
         Add (A, B, R);
      end Lxor;

      --  lor, 265 to 269: not (not a and not b).
      procedure Lor (A, B : Value; R : out Value)
      with Pre  =>
              (Proof_Only =>
                 Ok and then Wit and then CV.Valid (A) and then CV.Valid (B)),
           Post =>
              (Proof_Only =>
                 Ok and then Wit and then Kept (E.St'Old)
                 and then CV.Valid (R)
                 and then
                 (if E.St = CE.Running then Or_Ok (Last_Or, A, B, R, Cx)))
      is
         NA, NB, T : Value;
         O : Or_Rec := No_Or with Ghost => Proof_Only;
      begin
         Lnot (A, NA);
         O.NA := Last_Not;
         O.VA := NA;
         Lnot (B, NB);
         O.NB := Last_Not;
         O.VB := NB;
         Land (NA, NB, T);
         O.T := CE.Last_Times;
         O.VT := T;
         Lnot (T, R);
         O.NT := Last_Not;
         Last_Or := O;
      end Lor;

      --  lor_exclusive, 278: a + b, for terms that are not both one.
      procedure Lor_Exclusive (A, B : Value; R : out Value)
      with Pre  =>
              (Proof_Only =>
                 Ok and then Wit and then CV.Valid (A) and then CV.Valid (B)),
           Post =>
              (Proof_Only =>
                 Ok and then Wit and then Kept (E.St'Old)
                 and then CV.Valid (R)
                 and then (if E.St = CE.Running then Xor_Ok (A, B, R)))
      is
      begin
         Add (A, B, R);
      end Lor_Exclusive;

      --  lCh, 286 to 290: x y + (1 - x) z.
      procedure LCh (X, Y, Z : Value; R : out Value)
      with Pre  =>
              (Proof_Only =>
                 Ok and then Wit and then CV.Valid (X) and then CV.Valid (Y)
                 and then CV.Valid (Z)),
           Post =>
              (Proof_Only =>
                 Ok and then Wit and then Kept (E.St'Old)
                 and then CV.Valid (R)
                 and then
                 (if E.St = CE.Running then
                    Ch_Ok (Last_Ch, X, Y, Z, R, Cx)))
      is
         XY, NX, T : Value;
         C : Ch_Rec := Last_Ch with Ghost => Proof_Only;
      begin
         Land (X, Y, XY);
         C.XY := CE.Last_Times;
         C.VXY := XY;
         Lnot (X, NX);
         C.NX := Last_Not;
         C.VNX := NX;
         Land (NX, Z, T);
         C.T := CE.Last_Times;
         C.VT := T;
         Lor_Exclusive (XY, T, R);
         Last_Ch := C;
      end LCh;

      --  lMaj, 293 to 299: x y + (x + y) z.
      procedure LMaj (X, Y, Z : Value; R : out Value)
      with Pre  =>
              (Proof_Only =>
                 Ok and then Wit and then CV.Valid (X) and then CV.Valid (Y)
                 and then CV.Valid (Z)),
           Post =>
              (Proof_Only =>
                 Ok and then Wit and then Kept (E.St'Old)
                 and then CV.Valid (R)
                 and then
                 (if E.St = CE.Running then
                    Maj_Ok (Last_Maj, X, Y, Z, R, Cx)))
      is
         P, G, T : Value;
         M : Maj_Rec := Last_Maj with Ghost => Proof_Only;
      begin
         Lxor (X, Y, P);
         M.VP := P;
         Land (X, Y, G);
         M.G := CE.Last_Times;
         M.VG := G;
         Land (P, Z, T);
         M.T := CE.Last_Times;
         M.VT := T;
         Lor_Exclusive (G, T, R);
         Last_Maj := M;
      end LMaj;

      --  lCh and lMaj on the 32 bits of three words (the loops of
      --  flatsha256_circuit.h 118 to 120 and 124 to 126), each keeping
      --  the records of its 32 instances.
      procedure Ch_Word (X, Y, Z : Word; R : out Word)
      with Pre  =>
              (Proof_Only =>
                 Ok and then Wit and then All_Valid (X)
                 and then All_Valid (Y) and then All_Valid (Z)),
           Post =>
              (Proof_Only =>
                 Ok and then Wit and then Kept (E.St'Old)
                 and then All_Valid (R)
                 and then
                 (if E.St = CE.Running then
                    (for all I in Gadgets.Bit_Index =>
                       Ch_Ok (Last_Chs (I), X (I), Y (I), Z (I), R (I),
                              Cx))))
      is
      begin
         R := [others => CV.Zero_Value];
         for I in 0 .. 31 loop
            pragma Loop_Invariant (Ok and then All_Valid (R));
            pragma Loop_Invariant
              (Proof_Only => Wit and then Kept (E.St'Loop_Entry));
            pragma Loop_Invariant
              (Proof_Only =>
                 (if E.St = CE.Running then
                    (for all I2 in 0 .. I - 1 =>
                       Ch_Ok (Last_Chs (I2), X (I2), Y (I2), Z (I2), R (I2),
                              Cx))));
            LCh (X (I), Y (I), Z (I), R (I));
            Last_Chs (I) := Last_Ch;
         end loop;
      end Ch_Word;

      procedure Maj_Word (X, Y, Z : Word; R : out Word)
      with Pre  =>
              (Proof_Only =>
                 Ok and then Wit and then All_Valid (X)
                 and then All_Valid (Y) and then All_Valid (Z)),
           Post =>
              (Proof_Only =>
                 Ok and then Wit and then Kept (E.St'Old)
                 and then All_Valid (R)
                 and then
                 (if E.St = CE.Running then
                    (for all I in Gadgets.Bit_Index =>
                       Maj_Ok (Last_Majs (I), X (I), Y (I), Z (I), R (I),
                               Cx))))
      is
      begin
         R := [others => CV.Zero_Value];
         for I in 0 .. 31 loop
            pragma Loop_Invariant (Ok and then All_Valid (R));
            pragma Loop_Invariant
              (Proof_Only => Wit and then Kept (E.St'Loop_Entry));
            pragma Loop_Invariant
              (Proof_Only =>
                 (if E.St = CE.Running then
                    (for all I2 in 0 .. I - 1 =>
                       Maj_Ok (Last_Majs (I2), X (I2), Y (I2), Z (I2),
                               R (I2), Cx))));
            LMaj (X (I), Y (I), Z (I), R (I));
            Last_Majs (I) := Last_Maj;
         end loop;
      end Maj_Word;

      --  vbit, 778 to 784: the low N bits of V as constants.
      procedure Vbit (V : Unsigned_64; A : out Bit_Vector)
      with Post =>
             (Proof_Only =>
                All_Valid (A)
                and then
                (for all I in A'Range =>
                   CV.Same_Value (A (I), VBit_Of (V, I - A'First))))
      is
      begin
         A := [others => CV.Zero_Value];
         for I in A'Range loop
            A (I) := Bit ((if I - A'First < 64
                           then (Shift_Right (V, I - A'First) and 1) = 1
                           else False));
            pragma Loop_Invariant
              (for all J in A'First .. I => CV.Valid (A (J)));
            pragma Loop_Invariant
              (Proof_Only =>
                 (for all J in A'First .. I =>
                    CV.Same_Value (A (J), VBit_Of (V, J - A'First))));
         end loop;
      end Vbit;

      --  eq_reduce, 1226 to 1237: the bits of A and B equal from I0 to
      --  I1 - 1, by halves.
      procedure Eq_Reduce
        (I0, I1 : Natural; A, B : Bit_Vector; R : out Value)
      with Pre  =>
              (Proof_Only =>
                 Ok and then Wit and then All_Valid (A) and then All_Valid (B)
                 and then A'Last < Natural'Last
                 and then B'Last < Natural'Last
                 and then I0 >= A'First and then I0 >= B'First
                 and then I1 <= A'Last + 1 and then I1 <= B'Last + 1
                 and then I1 <= Red_Pos'Last),
           Post =>
              (Proof_Only =>
                 Ok and then Wit and then Kept (E.St'Old)
                 and then CV.Valid (R)
                 and then
                 (if E.St = CE.Running and then I0 < I1 then
                    Eq_Ok (Last_Eq, I0, I1, A, B, Cx)
                    and then CV.Same_Value (Last_Eq (I1) (I0).R, R))),
           Subprogram_Variant => (Decreases => I1 - I0)
      is
         pragma Annotate
           (GNATprove, Hide_Info, "Expression_Function_Body", Xor_Ok);
         pragma Annotate
           (GNATprove, Hide_Info, "Expression_Function_Body", Not_Ok);
         pragma Annotate
           (GNATprove, Hide_Info, "Expression_Function_Body", And_Ok);
         pragma Annotate
           (GNATprove, Hide_Info, "Expression_Function_Body", Eq_Ok);
         X, L, H : Value;
         Im      : Natural;
         Lo      : Eq_Table := Last_Eq with Ghost => Proof_Only;
         C       : Eq_Cell := No_Eq_Cell with Ghost => Proof_Only;
      begin
         if I1 <= I0 then
            R := Bit (True);
         elsif I1 = I0 + 1 then
            Lxor (A (I0), B (I0), X);
            C.VX := X;
            Lnot (X, R);
            C.N := Last_Not;
            C.R := R;
            pragma Assert
              (Proof_Only =>
                 (if E.St = CE.Running then Eq_Leaf_Ok (C, A (I0), B (I0))));
            Lemma_Eq_Leaf (Last_Eq, I0, C, A, B, Cx);
            Last_Eq := Eq_Put (Last_Eq, I0, I1, C);
         else
            Im := I0 + (I1 - I0) / 2;
            Eq_Reduce (I0, Im, A, B, L);
            Lo := Last_Eq;
            Eq_Reduce (Im, I1, A, B, H);
            Land (L, H, R);
            C.T := CE.Last_Times;
            C.L := L;
            C.H := H;
            C.R := R;
            pragma Assert
              (Proof_Only =>
                 (if E.St = CE.Running then
                    Eq_Ok (Lo, I0, Im, A, B, Cx)
                    and then Eq_Ok (Last_Eq, Im, I1, A, B, Cx)));
            pragma Assert
              (Proof_Only =>
                 (if E.St = CE.Running then
                    Eq_Node_Ok (C, Lo (Im) (I0), Last_Eq (I1) (Im), Cx)));
            Lemma_Eq_Node (Lo, Last_Eq, I0, Im, I1, C, A, B, Cx);
            Last_Eq := Eq_Merge (Lo, Last_Eq, I0, Im, I1, C);
         end if;
      end Eq_Reduce;

      --  lt_reduce, 1182 to 1197: Eq and Lt of A and B from I0 to I1 - 1.
      procedure Lt_Reduce
        (I0, I1 : Natural; A, B : Bit_Vector; Eq, Lt : out Value)
      with Pre  =>
              (Proof_Only =>
                 Ok and then Wit and then All_Valid (A) and then All_Valid (B)
                 and then I0 < I1
                 and then A'Last < Natural'Last
                 and then B'Last < Natural'Last
                 and then I0 >= A'First and then I0 >= B'First
                 and then I1 <= A'Last + 1 and then I1 <= B'Last + 1
                 and then I1 <= Red_Pos'Last),
           Post =>
              (Proof_Only =>
                 Ok and then Wit and then Kept (E.St'Old)
                 and then CV.Valid (Eq) and then CV.Valid (Lt)
                 and then
                 (if E.St = CE.Running then
                    Lt_Ok (Last_Lt, I0, I1, A, B, Cx)
                    and then CV.Same_Value (Last_Lt (I1) (I0).Eq, Eq)
                    and then CV.Same_Value (Last_Lt (I1) (I0).Lt, Lt))),
           Subprogram_Variant => (Decreases => I1 - I0)
      is
         pragma Annotate
           (GNATprove, Hide_Info, "Expression_Function_Body", Xor_Ok);
         pragma Annotate
           (GNATprove, Hide_Info, "Expression_Function_Body", Not_Ok);
         pragma Annotate
           (GNATprove, Hide_Info, "Expression_Function_Body", And_Ok);
         pragma Annotate
           (GNATprove, Hide_Info, "Expression_Function_Body", Lt_Ok);
         Eq0, Lt0, Eq1, Lt1, T, AXB, NA : Value;
         Im : Natural;
         Lo : Lt_Table := Last_Lt with Ghost => Proof_Only;
         C  : Lt_Cell := No_Lt_Cell with Ghost => Proof_Only;
      begin
         if I1 - I0 > 1 then
            Im := I0 + (I1 - I0) / 2;
            Lt_Reduce (I0, Im, A, B, Eq0, Lt0);
            Lo := Last_Lt;
            Lt_Reduce (Im, I1, A, B, Eq1, Lt1);
            Land (Eq1, Eq0, Eq);
            C.TE := CE.Last_Times;
            Land (Eq1, Lt0, T);
            C.TL := CE.Last_Times;
            Lor_Exclusive (Lt1, T, Lt);
            C.E0 := Eq0;
            C.L0 := Lt0;
            C.E1 := Eq1;
            C.L1 := Lt1;
            C.VT := T;
            C.Eq := Eq;
            C.Lt := Lt;
            pragma Assert
              (Proof_Only =>
                 (if E.St = CE.Running then
                    Lt_Ok (Lo, I0, Im, A, B, Cx)
                    and then Lt_Ok (Last_Lt, Im, I1, A, B, Cx)));
            pragma Assert
              (Proof_Only =>
                 (if E.St = CE.Running then
                    Lt_Node_Ok (C, Lo (Im) (I0), Last_Lt (I1) (Im), Cx)));
            Lemma_Lt_Node (Lo, Last_Lt, I0, Im, I1, C, A, B, Cx);
            Last_Lt := Lt_Merge (Lo, Last_Lt, I0, Im, I1, C);
            pragma Assert
              (Proof_Only =>
                 CV.Same_Value (Last_Lt (I1) (I0).Eq, C.Eq)
                 and then CV.Same_Value (Last_Lt (I1) (I0).Lt, C.Lt));
            pragma Assert
              (Proof_Only =>
                 CV.Same_Value (Last_Lt (I1) (I0).Eq, Eq)
                 and then CV.Same_Value (Last_Lt (I1) (I0).Lt, Lt));
         else
            Lxor (A (I0), B (I0), AXB);
            C.VX := AXB;
            Lnot (A (I0), NA);
            C.NA := Last_Not;
            C.VNA := NA;
            Lnot (AXB, Eq);
            C.NE := Last_Not;
            Land (NA, B (I0), Lt);
            C.TL := CE.Last_Times;
            C.Eq := Eq;
            C.Lt := Lt;
            pragma Assert
              (Proof_Only =>
                 (if E.St = CE.Running then
                    Lt_Leaf_Ok (C, A (I0), B (I0), Cx)));
            Lemma_Lt_Leaf (Last_Lt, I0, C, A, B, Cx);
            Last_Lt := Lt_Put (Last_Lt, I0, I1, C);
            pragma Assert
              (Proof_Only =>
                 CV.Same_Value (Last_Lt (I1) (I0).Eq, C.Eq)
                 and then CV.Same_Value (Last_Lt (I1) (I0).Lt, C.Lt));
            pragma Assert
              (Proof_Only =>
                 CV.Same_Value (Last_Lt (I1) (I0).Eq, Eq)
                 and then CV.Same_Value (Last_Lt (I1) (I0).Lt, Lt));
         end if;
      end Lt_Reduce;

      --  veq, 925 to 932: the bits of A equal the constant V.
      procedure Veq (A : Bit_Vector; V : Unsigned_64; R : out Value)
      with Pre  =>
              (Proof_Only =>
                 Ok and then Wit and then All_Valid (A) and then A'First = 0
                 and then A'Last = 7),
           Post =>
              (Proof_Only =>
                 Ok and then Wit and then Kept (E.St'Old)
                 and then CV.Valid (R)
                 and then
                 (if E.St = CE.Running then Veq_Ok (Last_Veq, A, V, R, Cx)))
      is
         B : Bit_Vector (0 .. A'Last);
      begin
         Vbit (V, B);
         Eq_Reduce (0, A'Last + 1, A, B, R);
         Last_Veq := (B => B, Tb => Last_Eq);
      end Veq;

      --  vlt, 934 to 937: A below B.
      procedure Vlt (A, B : Bit_Vector; R : out Value)
      with Pre  =>
              (Proof_Only =>
                 Ok and then Wit and then All_Valid (A) and then All_Valid (B)
                 and then A'First = 0 and then B'First = 0
                 and then A'Last = 7 and then B'Last = 7),
           Post =>
              (Proof_Only =>
                 Ok and then Wit and then Kept (E.St'Old)
                 and then CV.Valid (R)
                 and then
                 (if E.St = CE.Running then
                    Lt_Ok (Last_Lt, 0, 8, A, B, Cx)
                    and then CV.Same_Value (Last_Lt (8) (0).Lt, R)))
      is
         Eq : Value;
      begin
         if A'Length = 0 then
            R := Bit (False);
         else
            Lt_Reduce (0, A'Length, A, B, Eq, R);
         end if;
      end Vlt;

      --  vleq, 952 to 956: A at most the constant V, as not (V < A).
      procedure Vleq (A : Bit_Vector; V : Unsigned_64; R : out Value)
      with Pre  =>
              (Proof_Only =>
                 Ok and then Wit and then All_Valid (A) and then A'First = 0
                 and then A'Last = 7),
           Post =>
              (Proof_Only =>
                 Ok and then Wit and then Kept (E.St'Old)
                 and then CV.Valid (R)
                 and then
                 (if E.St = CE.Running then Vleq_Ok (Last_Vleq, A, V, R, Cx)))
      is
         B : Bit_Vector (0 .. A'Last);
         T : Value;
         Q : Vleq_Rec := Last_Vleq with Ghost => Proof_Only;
      begin
         Vbit (V, B);
         Vlt (B, A, T);
         Q.B := B;
         Q.Tb := Last_Lt;
         Q.VT := T;
         Lnot (T, R);
         Q.N := Last_Not;
         Last_Vleq := Q;
      end Vleq;

      --  assert1, 192 to 195.
      procedure Assert1 (X : Value)
      with Pre  => (Proof_Only => Ok and then Wit and then CV.Valid (X)),
           Post =>
             (Proof_Only =>
                Ok and then Wit and then Kept (E.St'Old)
                and then
                (if E.St = CE.Running then A1_Ok (Last_A1, X, Cx)))
      is
         T : Value;
         R : A1_Rec := No_A1 with Ghost => Proof_Only;
      begin
         Lnot (X, T);
         R.N := Last_Not;
         R.VT := T;
         Assert0 (T);
         R.A := CE.Last_Assert;
         Last_A1 := R;
      end Assert1;

      --  assert_eq, 201 to 203.
      procedure Assert_Eq (A, B : Value)
      with Pre  =>
              (Proof_Only =>
                 Ok and then Wit and then CV.Valid (A) and then CV.Valid (B)),
           Post =>
              (Proof_Only =>
                 Ok and then Wit and then Kept (E.St'Old)
                 and then
                 (if E.St = CE.Running then AEq_Ok (Last_AEq, A, B, Cx)))
      is
         T : Value;
      begin
         Lxor (A, B, T);
         Last_AEq.VT := T;
         Assert0 (T);
         Last_AEq.A := CE.Last_Assert;
      end Assert_Eq;

      --  assert_implies, 204 to 206, with limplies, 272 to 275.
      procedure Assert_Implies (A, B : Value)
      with Pre  =>
              (Proof_Only =>
                 Ok and then Wit and then CV.Valid (A) and then CV.Valid (B)),
           Post =>
              (Proof_Only =>
                 Ok and then Wit and then Kept (E.St'Old)
                 and then
                 (if E.St = CE.Running then Imp_Ok (Last_Imp, A, B, Cx)))
      is
         NA, T : Value;
         R : Imp_Rec := Last_Imp with Ghost => Proof_Only;
      begin
         Lnot (A, NA);
         R.NA := Last_Not;
         R.VNA := NA;
         Lor (NA, B, T);
         R.O := Last_Or;
         R.VT := T;
         Assert1 (T);
         R.A1 := Last_A1;
         Last_Imp := R;
      end Assert_Implies;

      --  assert_is_bit, 218 to 221: v - v v = 0.
      procedure Assert_Is_Bit (V : Value)
      with Pre  => (Proof_Only => Ok and then Wit and then CV.Valid (V)),
           Post =>
             (Proof_Only =>
                Ok and then Wit and then Kept (E.St'Old)
                and then
                (if E.St = CE.Running then
                   CV.Same_Value (Bit_Done.V, V)
                   and then Is_Bit_Ok (Bit_Done, Cx)))
      is
         VV, T : Value;
      begin
         Times (V, V, VV);
         Bit_Done.V := V;
         Bit_Done.VV := CE.Last_Times;
         Bit_Done.P := VV;
         Sub (V, VV, T);
         Bit_Done.Ng := Last_Ng;
         Bit_Done.T := T;
         Assert0 (T);
         Bit_Done.A := CE.Last_Assert;
      end Assert_Is_Bit;

      ----------------------------------------------------------------
      --  BitAdder, lib/circuits/logic/bit_adder.h 93 to 140
      ----------------------------------------------------------------

      --  The constants x^(2^i), 97 to 103, and x^(2^32).
      function A2I (I : Gadgets.Bit_Count) return Element is
        (Gadgets.Words.Alpha_2 (I));

      --  as_field_element, 107 to 113: the product over i of
      --  mux (v_i, x^(2^i), 1) = v_i x^(2^i) + (1 - v_i), by halves.
      procedure As_Field_Element_Range
        (I0, I1 : Natural; V : Word; R : out Value)
      with Pre  =>
              (Proof_Only =>
                 Ok and then Wit and then All_Valid (V) and then I1 <= 32),
           Post =>
              (Proof_Only =>
                 Ok and then Wit and then Kept (E.St'Old)
                 and then CV.Valid (R)
                 and then
                 (if E.St = CE.Running and then I0 < I1 then
                    Afe_Ok (Last_Afe, I0, I1, V, Cx)
                    and then CV.Same_Value (Last_Afe (I1) (I0).R, R))),
           Subprogram_Variant => (Decreases => I1 - I0)
      is
         pragma Annotate
           (GNATprove, Hide_Info, "Expression_Function_Body", And_Ok);
         pragma Annotate
           (GNATprove, Hide_Info, "Expression_Function_Body", Afe_Ok);
         Cif, Ciff, L, H : Value;
         Im : Natural;
         Lo : Afe_Table := Last_Afe with Ghost => Proof_Only;
         C  : Afe_Cell := No_Afe_Cell with Ghost => Proof_Only;
      begin
         if I1 <= I0 then
            R := Bit (True);
         elsif I1 = I0 + 1 then
            Scale (A2I (I0), V (I0), Cif);
            C.Cif := Cif;
            Sub (Bit (True), V (I0), Ciff);
            C.Ng := Last_Ng;
            C.Ciff := Ciff;
            Add (Cif, Ciff, R);
            C.R := R;
            pragma Assert
              (Proof_Only =>
                 (if E.St = CE.Running then Afe_Leaf_Ok (C, I0, V (I0))));
            Lemma_Afe_Leaf (Last_Afe, I0, C, V, Cx);
            Last_Afe := Afe_Put (Last_Afe, I0, I1, C);
         else
            Im := I0 + (I1 - I0) / 2;
            As_Field_Element_Range (I0, Im, V, L);
            Lo := Last_Afe;
            As_Field_Element_Range (Im, I1, V, H);
            Times_Cell (L, H, R);
            C.T := CE.Last_Times;
            C.L := L;
            C.H := H;
            C.R := R;
            pragma Assert
              (Proof_Only =>
                 (if E.St = CE.Running then
                    Afe_Ok (Lo, I0, Im, V, Cx)
                    and then Afe_Ok (Last_Afe, Im, I1, V, Cx)));
            pragma Assert
              (Proof_Only =>
                 (if E.St = CE.Running then
                    Afe_Node_Ok (C, Lo (Im) (I0), Last_Afe (I1) (Im), Cx)));
            Lemma_Afe_Node (Lo, Last_Afe, I0, Im, I1, C, V, Cx);
            Last_Afe := Afe_Merge (Lo, Last_Afe, I0, Im, I1, C);
         end if;
      end As_Field_Element_Range;

      procedure As_Field_Element (V : Word; R : out Value)
      with Pre  =>
              (Proof_Only =>
                 Ok and then Wit and then All_Valid (V)),
           Post =>
              (Proof_Only =>
                 Ok and then Wit and then Kept (E.St'Old)
                 and then CV.Valid (R)
                 and then
                 (if E.St = CE.Running then
                    Afe_Ok (Last_Afe, 0, 32, V, Cx)
                    and then CV.Same_Value (Last_Afe (32) (0).R, R)))
      is
      begin
         As_Field_Element_Range (0, 32, V, R);
      end As_Field_Element;

      --  add (vector), 121 to 124: the product of the words' elements,
      --  by halves.
      procedure Add_List_Range
        (I0, I1 : Natural; L : Word_Array; R : out Value)
      with Pre  =>
              (Proof_Only =>
                 Ok and then Wit and then All_Valid (L)
                 and then L'Last < Natural'Last
                 and then I0 >= L'First and then I1 <= L'Last + 1
                 and then I1 <= Red_Pos'Last),
           Post =>
              (Proof_Only =>
                 Ok and then Wit and then Kept (E.St'Old)
                 and then CV.Valid (R)
                 and then
                 (if E.St = CE.Running and then I0 < I1 then
                    Add_Ok (Last_Add, I0, I1, L, Cx)
                    and then CV.Same_Value (Last_Add (I1) (I0).R, R))),
           Subprogram_Variant => (Decreases => I1 - I0)
      is
         pragma Annotate
           (GNATprove, Hide_Info, "Expression_Function_Body", And_Ok);
         pragma Annotate
           (GNATprove, Hide_Info, "Expression_Function_Body", Afe_Ok);
         pragma Annotate
           (GNATprove, Hide_Info, "Expression_Function_Body", Add_Ok);
         A, B : Value;
         Im   : Natural;
         Lo   : Add_Table := Last_Add with Ghost => Proof_Only;
         C    : Add_Cell := No_Add_Cell with Ghost => Proof_Only;
      begin
         if I1 <= I0 then
            R := Bit (True);
         elsif I1 = I0 + 1 then
            As_Field_Element (L (I0), R);
            C.Afe := Last_Afe;
            C.R := R;
            pragma Assert
              (Proof_Only =>
                 (if E.St = CE.Running then
                    Add_Leaf_Ok (C, L (I0), Cx)));
            Lemma_Add_Leaf (Last_Add, I0, C, L, Cx);
            Last_Add := Add_Put (Last_Add, I0, I1, C);
         else
            Im := I0 + (I1 - I0) / 2;
            Add_List_Range (I0, Im, L, A);
            Lo := Last_Add;
            Add_List_Range (Im, I1, L, B);
            Times_Cell (A, B, R);
            C.T := CE.Last_Times;
            C.L := A;
            C.H := B;
            C.R := R;
            pragma Assert
              (Proof_Only =>
                 (if E.St = CE.Running then
                    Add_Ok (Lo, I0, Im, L, Cx)
                    and then Add_Ok (Last_Add, Im, I1, L, Cx)));
            pragma Assert
              (Proof_Only =>
                 (if E.St = CE.Running then
                    Add_Node_Ok (C, Lo (Im) (I0), Last_Add (I1) (Im), Cx)));
            Lemma_Add_Node (Lo, Last_Add, I0, Im, I1, C, L, Cx);
            Last_Add := Add_Merge (Lo, Last_Add, I0, Im, I1, C);
         end if;
      end Add_List_Range;

      --  The factors b - p_i aa of assert_eqmod, by halves.
      procedure Eqmod_Range
        (I0, I1 : Natural; B, AA : Value; R : out Value)
      with Pre  =>
              (Proof_Only =>
                 Ok and then Wit and then CV.Valid (B) and then CV.Valid (AA)
                 and then I1 <= 7),
           Post =>
              (Proof_Only =>
                 Ok and then Wit and then Kept (E.St'Old)
                 and then CV.Valid (R)
                 and then
                 (if E.St = CE.Running and then I0 < I1 then
                    Eqm_Ok (Last_Eqm, I0, I1, B, AA, Cx)
                    and then CV.Same_Value (Last_Eqm (I1) (I0).R, R))),
           Subprogram_Variant => (Decreases => I1 - I0)
      is
         pragma Annotate
           (GNATprove, Hide_Info, "Expression_Function_Body",
            GF2_128.Mul_Ref);
         pragma Annotate
           (GNATprove, Hide_Info, "Expression_Function_Body", And_Ok);
         pragma Annotate
           (GNATprove, Hide_Info, "Expression_Function_Body", Eqm_Ok);
         pragma Annotate
           (GNATprove, Hide_Info, "Expression_Function_Body",
            Gadgets.Words.Alpha_2);
         T, L, H : Value;
         Im      : Natural;
         Lo      : Eqm_Table := Last_Eqm with Ghost => Proof_Only;
         C       : Eqm_Cell := No_Eqm_Cell with Ghost => Proof_Only;
      begin
         if I1 <= I0 then
            R := Bit (True);
         elsif I1 = I0 + 1 then
            --  p_i = (x^(2^32))^i, 129 to 131, as the model defines it.
            Scale (Gadgets.Words.Shift (I0), AA, T);
            C.T := T;
            pragma Assert
              (Proof_Only =>
                 (if E.St = CE.Running then
                    CV.Is_Scaled (C.T, Gadgets.Words.Shift (I0), AA)));
            Sub (B, T, R);
            C.Ng := Last_Ng;
            C.R := R;
            pragma Assert
              (Proof_Only =>
                 (if E.St = CE.Running then Eqm_Leaf_Ok (C, I0, B, AA)));
            Lemma_Eqm_Leaf (Last_Eqm, I0, C, B, AA, Cx);
            Last_Eqm := Eqm_Put (Last_Eqm, I0, I1, C);
         else
            Im := I0 + (I1 - I0) / 2;
            Eqmod_Range (I0, Im, B, AA, L);
            Lo := Last_Eqm;
            Eqmod_Range (Im, I1, B, AA, H);
            Times_Cell (L, H, R);
            C.P := CE.Last_Times;
            C.L := L;
            C.H := H;
            C.R := R;
            pragma Assert
              (Proof_Only =>
                 (if E.St = CE.Running then
                    Eqm_Ok (Lo, I0, Im, B, AA, Cx)
                    and then Eqm_Ok (Last_Eqm, Im, I1, B, AA, Cx)));
            pragma Assert
              (Proof_Only =>
                 (if E.St = CE.Running then
                    Eqm_Node_Ok (C, Lo (Im) (I0), Last_Eqm (I1) (Im), Cx)));
            Lemma_Eqm_Node (Lo, Last_Eqm, I0, Im, I1, C, B, AA, Cx);
            Last_Eqm := Eqm_Merge (Lo, Last_Eqm, I0, Im, I1, C);
         end if;
      end Eqmod_Range;

      --  assert_eqmod, 127 to 140: the word A equals the element B
      --  modulo 2^32, with N terms.
      procedure Assert_Eqmod (A : Word; B : Value; N : Natural)
      with Pre  =>
              (Proof_Only =>
                 Ok and then Wit and then All_Valid (A) and then CV.Valid (B)
                 and then N in Gadgets.Words.Term_Count),
           Post =>
              (Proof_Only =>
                 Ok and then Wit and then Kept (E.St'Old)
                 and then
                 (if E.St = CE.Running then
                    Eqmod_Ok (Last_Eqmod, A, B, N, Cx)))
      is
         pragma Annotate
           (GNATprove, Hide_Info, "Expression_Function_Body", Afe_Ok);
         pragma Annotate
           (GNATprove, Hide_Info, "Expression_Function_Body", Eqm_Ok);
         AA, Prod : Value;
      begin
         As_Field_Element (A, AA);
         Last_Eqmod.Afe := Last_Afe;
         Last_Eqmod.AA := AA;
         Eqmod_Range (0, N, B, AA, Prod);
         Last_Eqmod.Eqm := Last_Eqm;
         Last_Eqmod.Prod := Prod;
         Assert0 (Prod);
         Last_Eqmod.Ad := CE.Last_Assert;
      end Assert_Eqmod;

      ----------------------------------------------------------------
      --  BitPlucker, lib/circuits/logic/bit_plucker.h 104 to 170, and
      --  Polynomial::eval, lib/algebra/polynomial.h 36 to 67
      ----------------------------------------------------------------

      subtype Power_Values is Pow_Values;

      --  powers_of_x, polynomial.h 36 to 51: x^k = x^(k - k/2) x^(k/2).
      --  Only x, x^2 and x^4 are binding points (ADR 0095); with
      --  Points False, none is: the bits are computed again.
      procedure Powers_Of_X
        (X : Value; Xi : out Power_Values; Points : Boolean)
      with Pre  =>
              (Proof_Only =>
                 Ok and then Wit and then CV.Valid (X)),
           Post =>
              (Proof_Only =>
                 Ok and then Wit and then Kept (E.St'Old)
                 and then (for all I in Xi'Range => CV.Valid (Xi (I)))
                 and then
                 (if E.St = CE.Running then
                    Powers_Ok (Last_Powers, Xi, X, True, Cx)))
      is
         pragma Annotate
           (GNATprove, Hide_Info, "Expression_Function_Body", And_Ok);
         pragma Annotate
           (GNATprove, Hide_Info, "Expression_Function_Body",
            Pow_Below_Ok);
         function Bound (P : Natural) return Boolean is
           (Points and then (P = 1 or else P = 2 or else P = 4));
         T : Value;
         R : Pow_Times := Last_Powers with Ghost => Proof_Only;
      begin
         Xi := [others => CV.Zero_Value];
         Xi (0) := Bit (True);
         Xi (1) := X;
         Lemma_Pow_Empty (R, Xi, True, Cx);
         for J in 2 .. 15 loop
            pragma Loop_Invariant
              (Ok and then (for all I in Xi'Range => CV.Valid (Xi (I))));
            pragma Loop_Invariant
              (Proof_Only => Wit and then Kept (E.St'Loop_Entry));
            pragma Loop_Invariant
              (Proof_Only =>
                 CV.Same_Value (Xi (0), CV.Const (SA.One))
                 and then CV.Same_Value (Xi (1), X)
                 and then
                 (if E.St = CE.Running then
                    Pow_Below_Ok (R, Xi, J, True, Cx)));
            Times_Cell (Xi (J - J / 2), Xi (J / 2), T,
                        [Bound (J - J / 2), Bound (J / 2), Bound (J)]);
            pragma Assert
              (Proof_Only =>
                 (if E.St = CE.Running then
                    Pow_Below_Ok (R, Xi, J, True, Cx)
                    and then And_Ok (CE.Last_Times, Xi (J - J / 2),
                                     Xi (J / 2), T, Cx)));
            Lemma_Pow_Frame (R, Xi, J, CE.Last_Times, T, True, Cx);
            R := Times_Put (R, J, CE.Last_Times);
            Xi := Values_Put (Xi, J, T);
            pragma Assert
              (Proof_Only =>
                 (if E.St = CE.Running then
                    Pow_Below_Ok (R, Xi, J + 1, True, Cx)));
         end loop;
         Last_Powers := R;
      end Powers_Of_X;

      subtype Four_Bits is Bit_Vector (0 .. 3);

      --  Bit KB, P.eval (plucker_[KB], e), 140 to 151: from zero, add
      --  the coefficients times the powers.
      procedure Pluck_Row_Of
        (KB : Natural; Xi : Power_Values; Out_Bit : out Value)
      with Pre  =>
              (Proof_Only =>
                 Ok and then Wit and then KB <= 3
                 and then (for all I in Xi'Range => CV.Valid (Xi (I)))),
           Post =>
              (Proof_Only =>
                 Ok and then Wit and then Kept (E.St'Old)
                 and then CV.Valid (Out_Bit)
                 and then
                 (if E.St = CE.Running then
                    CV.Model_Fits
                    and then Pluck_Row_Ok (Last_Row, Coef, Xi, KB)
                    and then CV.Same_Value (Out_Bit, Last_Row.Acc (15))))
      is
         pragma Annotate
           (GNATprove, Hide_Info, "Expression_Function_Body",
            Pluck_Cell_Ok);
         pragma Annotate
           (GNATprove, Hide_Info, "Expression_Function_Body",
            Row_Below_Ok);
         R, T, S : Value;
         Rw : Pluck_Row := No_Pluck_Row with Ghost => Proof_Only;
      begin
         R := Bit (False);
         Lemma_Row_Empty (Rw, Coef, Xi, KB);
         for I in 0 .. 15 loop
            pragma Loop_Invariant (Ok and then CV.Valid (R));
            pragma Loop_Invariant
              (Proof_Only => Wit and then Kept (E.St'Loop_Entry));
            pragma Loop_Invariant
              (Proof_Only =>
                 (if E.St = CE.Running then
                    CV.Model_Fits
                    and then Row_Below_Ok (Rw, Coef, Xi, KB, I)
                    and then
                    CV.Same_Value
                      (R, (if I = 0 then CV.Const (SA.Zero)
                           else Rw.Acc (I - 1)))));
            Pluck_Term (Coef (KB, I), Xi (I), R, T, S);
            pragma Assert
              (Proof_Only =>
                 (if E.St = CE.Running then
                    Row_Below_Ok (Rw, Coef, Xi, KB, I)
                    and then Pluck_Cell_Ok (T, S, R, Coef (KB, I), Xi (I))
                    and then
                    CV.Same_Value
                      (R, (if I = 0 then CV.Const (SA.Zero)
                           else Rw.Acc (I - 1)))));
            Lemma_Row_Frame (Rw, Coef, Xi, KB, I, R, T, S);
            Rw := Row_Put (Rw, I, R, T, S);
            pragma Assert
              (Proof_Only =>
                 (if E.St = CE.Running then
                    Row_Below_Ok (Rw, Coef, Xi, KB, I + 1)));
            R := S;
         end loop;
         pragma Assert
           (Proof_Only =>
              (if E.St = CE.Running then
                 CV.Model_Fits and then Row_Below_Ok (Rw, Coef, Xi, KB, 16)));
         Lemma_Row_Full (Rw, Coef, Xi, KB);
         pragma Assert
           (Proof_Only =>
              (if E.St = CE.Running then Pluck_Row_Ok (Rw, Coef, Xi, KB)));
         Out_Bit := R;
         Last_Row := Rw;
      end Pluck_Row_Of;

      --  The four bits, P.eval (plucker_[k], e) for k < 4, 140 to 151.
      procedure Bits_Of_Powers (Xi : Power_Values; Out_Bits : out Four_Bits)
      with Pre  =>
              (Proof_Only =>
                 Ok and then Wit
                 and then (for all I in Xi'Range => CV.Valid (Xi (I)))),
           Post =>
              (Proof_Only =>
                 Ok and then Wit and then Kept (E.St'Old) and then
                 (for all I in Out_Bits'Range => CV.Valid (Out_Bits (I)))
                 and then
                 (if E.St = CE.Running then
                    Pluck_Ok (Last_Pluck, Coef, Xi, Out_Bits)))
      is
         pragma Annotate
           (GNATprove, Hide_Info, "Expression_Function_Body",
            Pluck_Row_Ok);
         B : Value;
         Q : Pluck_Rec := Last_Pluck with Ghost => Proof_Only;
      begin
         Out_Bits := [others => CV.Zero_Value];
         for KB in 0 .. 3 loop
            pragma Loop_Invariant
              (Ok and then
               (for all I in Out_Bits'Range => CV.Valid (Out_Bits (I))));
            pragma Loop_Invariant
              (Proof_Only => Wit and then Kept (E.St'Loop_Entry));
            pragma Loop_Invariant
              (Proof_Only =>
                 (if E.St = CE.Running and then KB > 0 then
                    CV.Model_Fits));
            pragma Loop_Invariant
              (Proof_Only =>
                 (if E.St = CE.Running then
                    (for all K in 0 .. KB - 1 =>
                       Pluck_Row_Ok (Q (K), Coef, Xi, K)
                       and then CV.Same_Value (Out_Bits (K),
                                               Q (K).Acc (15)))));
            Pluck_Row_Of (KB, Xi, B);
            Out_Bits (KB) := B;
            Q (KB) := Last_Row;
         end loop;
         pragma Assert
           (Proof_Only =>
              (if E.St = CE.Running then CV.Model_Fits));
         Last_Pluck := Q;
      end Bits_Of_Powers;

      --  The bits of an element, with its powers' binding points.
      procedure Plucker_Bits (X : Value; Out_Bits : out Four_Bits)
      with Pre  =>
              (Proof_Only =>
                 Ok and then Wit and then CV.Valid (X)),
           Post =>
              (Proof_Only =>
                 Ok and then Wit and then Kept (E.St'Old) and then
                 (for all I in Out_Bits'Range => CV.Valid (Out_Bits (I)))
                 and then
                 (if E.St = CE.Running then
                    Elem_Ok (Last_Elem, X, True, Coef, Out_Bits, Cx)))
      is
         Xi : Power_Values;
      begin
         Powers_Of_X (X, Xi, True);
         Bits_Of_Powers (Xi, Out_Bits);
         Last_Elem := (Xi => Xi, T => Last_Powers, Q => Last_Pluck);
      end Plucker_Bits;

      ----------------------------------------------------------------
      --  The state of the run
      ----------------------------------------------------------------

      NX   : constant := Public_Count;
      Pows : Power_Ptr := new Power_Table'
        (others => (X2 | X4 => (M => CP.Unit, C => Zero)));

      --  The terms kept for the elements below N are their first
      --  plucking's.
      function Pows_Upto (N : Natural) return Boolean is
        (Pows /= null
         and then
         (for all El in Elem_Index =>
            (if El < N then
               Kept_Ok (Pows (El).X2, Pows (El).X4,
                        Shape.G1 (El).E.Xi (2), Shape.G1 (El).E.Xi (4)))))
      with Ghost => Proof_Only;

      --  After G1, while the run is not refused: the bit inputs, every
      --  element's first plucking, and the terms kept.
      function Shape_Kept return Boolean is
        (if E.St = CE.Running then
           Bits_Upto (Last_Bit_Var + 1) and then G1_Upto (Elements)
           and then Pows_Upto (Elements))
      with Ghost => Proof_Only, Pre => CE.Context_Ok (Cx);

      --  After the transforms: also every word recorded.
      function Chain_Kept return Boolean is
        (Shape_Kept and then Words_Upto (Max_Blocks, 0, 0))
      with Ghost => Proof_Only, Pre => CE.Context_Ok (Cx);

      --  G1 for element El: plucked once, each bit asserted a bit, its
      --  square and fourth power kept. Apart from Run's body, so that the
      --  provers of the rest of Run do not see the pluck's facts.
      procedure Pluck_Element (El : Natural)
      with Pre  =>
              (Proof_Only =>
                 Ok and then Wit and then El < Elements and then Pows /= null
                 and then
                 (if E.St = CE.Running then
                    Bits_Upto (Last_Bit_Var + 1) and then G1_Upto (El)
                    and then Pows_Upto (El))),
           Post =>
              (Proof_Only =>
                 Ok and then Wit and then Kept (E.St'Old)
                 and then Pows /= null
                 and then
                 (if E.St = CE.Running then
                    Bits_Upto (Last_Bit_Var + 1) and then G1_Upto (El + 1)
                    and then Pows_Upto (El + 1)))
      is
         Xi : Power_Values;
         B4 : Four_Bits;
      begin
         Powers_Of_X (Var (NX + W_Blocks + El), Xi, True);
         Pows (El) :=
           (X2 => Kept_Term (Xi (2)), X4 => Kept_Term (Xi (4)));
         Last_G1.E.Xi := Xi;
         Last_G1.E.T := Last_Powers;
         if E.St = CE.Running then
            Lemma_Pows_Single (Last_Powers, Xi, Elem_Var (El), Cx);
            Lemma_Kept_Term (Xi (2));
            Lemma_Kept_Term (Xi (4));
         end if;
         Lemma_Kept_Intro
           (Pows (El).X2, Pows (El).X4, Last_G1.E.Xi (2),
            Last_G1.E.Xi (4));
         Bits_Of_Powers (Xi, B4);
         Last_G1.E.Q := Last_Pluck;
         Last_G1.Bits := B4;
         for J in 0 .. 3 loop
            pragma Loop_Invariant
              (Ok and then Pows /= null
               and then (for all I in B4'Range => CV.Valid (B4 (I))));
            pragma Loop_Invariant
              (Proof_Only => Wit and then Kept (E.St'Loop_Entry));
            pragma Loop_Invariant
              (Proof_Only =>
                 (if E.St = CE.Running then
                    Bits_Upto (Last_Bit_Var + 1) and then G1_Upto (El)
                    and then Pows_Upto (El)
                    and then
                    Kept_Ok (Pows (El).X2, Pows (El).X4,
                             Last_G1.E.Xi (2), Last_G1.E.Xi (4))
                    and then
                    Elem_Ok (Last_G1.E, Elem_Var (El), True, Coef,
                             Last_G1.Bits, Cx)
                    and then
                    (for all J2 in 0 .. J - 1 =>
                       CV.Same_Value (Last_G1.B (J2).V, Last_G1.Bits (J2))
                       and then Is_Bit_Ok (Last_G1.B (J2), Cx))));
            Assert_Is_Bit (B4 (J));
            Last_G1.B (J) := Bit_Done;
         end loop;
         Lemma_G1_Intro (Last_G1, El, Cx);
         Shape.G1 (El) := Last_G1;
      end Pluck_Element;

      --  The bits of the trace element El (an index into the traces),
      --  computed again from its stored powers.
      procedure Element_Bits (El : Natural; Out_Bits : out Four_Bits)
      with Pre  =>
              (Proof_Only =>
                 Ok and then Wit and then El < Elements and then Pows /= null),
           Post =>
              (Proof_Only =>
                 Ok and then Wit and then Kept (E.St'Old)
                 and then Pows /= null and then
                 (for all I in Out_Bits'Range => CV.Valid (Out_Bits (I)))
                 and then
                 (if E.St = CE.Running then
                    Elem_Ok (Last_Elem, Var (NX + W_Blocks + El), False,
                             Coef, Out_Bits, Cx)
                    and then CV.Same_Value (Last_Elem.Xi (2),
                                            Term_Value (Pows (El).X2))
                    and then CV.Same_Value (Last_Elem.Xi (4),
                                            Term_Value (Pows (El).X4))))
      is
         pragma Annotate
           (GNATprove, Hide_Info, "Expression_Function_Body", And_Ok);
         pragma Annotate
           (GNATprove, Hide_Info, "Expression_Function_Body",
            Pow_Below_Ok);
         Xi : Power_Values := [others => CV.Zero_Value];
         T  : Value;
         R  : Pow_Times := Last_Powers with Ghost => Proof_Only;
      begin
         Xi (0) := Bit (True);
         Xi (1) := Var (NX + W_Blocks + El);
         Xi (2) := Term_Value (Pows (El).X2);
         Xi (4) := Term_Value (Pows (El).X4);
         Lemma_Pow_Empty (R, Xi, False, Cx);
         for J in 3 .. 15 loop
            pragma Loop_Invariant
              (Ok and then Pows /= null
               and then (for all I in Xi'Range => CV.Valid (Xi (I))));
            pragma Loop_Invariant
              (Proof_Only => Wit and then Kept (E.St'Loop_Entry));
            pragma Loop_Invariant
              (Proof_Only =>
                 CV.Same_Value (Xi (0), CV.Const (SA.One))
                 and then CV.Same_Value (Xi (1), Var (NX + W_Blocks + El))
                 and then CV.Same_Value (Xi (2), Term_Value (Pows (El).X2))
                 and then CV.Same_Value (Xi (4), Term_Value (Pows (El).X4))
                 and then
                 (if E.St = CE.Running then
                    Pow_Below_Ok (R, Xi, J, False, Cx)));
            if J /= 4 then
               Times_Cell
                 (Xi (J - J / 2), Xi (J / 2), T, [False, False, False]);
               pragma Assert
                 (Proof_Only =>
                    (if E.St = CE.Running then
                       Pow_Below_Ok (R, Xi, J, False, Cx)
                       and then And_Ok (CE.Last_Times, Xi (J - J / 2),
                                        Xi (J / 2), T, Cx)));
               Lemma_Pow_Frame (R, Xi, J, CE.Last_Times, T, False, Cx);
               R := Times_Put (R, J, CE.Last_Times);
               Xi := Values_Put (Xi, J, T);
               pragma Assert
                 (Proof_Only =>
                    (if E.St = CE.Running then
                       Pow_Below_Ok (R, Xi, J + 1, False, Cx)));
            else
               Lemma_Pow_Skip (R, Xi, J, Cx);
            end if;
         end loop;
         pragma Assert
           (Proof_Only =>
              (if E.St = CE.Running then
                 Powers_Ok (R, Xi, Var (NX + W_Blocks + El), False, Cx)));
         Bits_Of_Powers (Xi, Out_Bits);
         Last_Elem := (Xi => Xi, T => R, Q => Last_Pluck);
      end Element_Bits;

      --  BitPlucker::unpack, 157 to 170: bit 4 i + j of the word is bit
      --  j of element i, the 8 elements from El.
      procedure Word_Of (El : Natural; W : out Word)
      with Pre  =>
              (Proof_Only =>
                 Ok and then Wit and then El <= Elements - 8
                 and then Pows /= null),
           Post =>
              (Proof_Only =>
                 Ok and then Wit and then Kept (E.St'Old)
                 and then Pows /= null and then All_Valid (W)
                 and then
                 (if E.St = CE.Running and then Shape_Kept then
                    Word_Ok (Last_Unpack, El, W, Shape.G1, Cx)))
      is
         pragma Annotate
           (GNATprove, Hide_Info, "Expression_Function_Body",
            Unpack_Elem_Ok);
         B : Four_Bits;
      begin
         W := [others => CV.Zero_Value];
         for I in 0 .. 7 loop
            pragma Loop_Invariant
              (Ok and then Pows /= null and then All_Valid (W));
            pragma Loop_Invariant
              (Proof_Only => Wit and then Kept (E.St'Loop_Entry));
            pragma Loop_Invariant
              (Proof_Only =>
                 (if E.St = CE.Running and then Shape_Kept then
                    (for all I2 in 0 .. I - 1 =>
                       Unpack_Elem_Ok (Last_Unpack (I2), El + I2,
                                       Shape.G1 (El + I2), Cx)
                       and then
                       (for all J in 0 .. 3 =>
                          CV.Same_Value (W (4 * I2 + J),
                                         Last_Unpack (I2).Bits (J))))));
            Element_Bits (El + I, B);
            Lemma_Kept_Link
              (Last_Elem.Xi (2), Last_Elem.Xi (4),
               Pows (El + I).X2, Pows (El + I).X4,
               Shape.G1 (El + I).E.Xi (2), Shape.G1 (El + I).E.Xi (4));
            Last_Unpack (I) := (E => Last_Elem, Bits => B);
            Lemma_Unpack_Elem_Intro
              (Last_Unpack (I), El + I, Shape.G1 (El + I), Cx);
            for J in 0 .. 3 loop
               pragma Loop_Invariant
                 (Ok and then Pows /= null and then All_Valid (W)
                  and then (for all I2 in B'Range => CV.Valid (B (I2))));
               pragma Loop_Invariant
                 (Proof_Only => Wit and then Kept (E.St'Loop_Entry));
               pragma Loop_Invariant
                 (Proof_Only =>
                    (if E.St = CE.Running and then Shape_Kept then
                       (for all I2 in 0 .. I =>
                          Unpack_Elem_Ok (Last_Unpack (I2), El + I2,
                                          Shape.G1 (El + I2), Cx))
                       and then
                       (for all I2 in 0 .. I - 1 =>
                          (for all J2 in 0 .. 3 =>
                             CV.Same_Value (W (4 * I2 + J2),
                                            Last_Unpack (I2).Bits (J2))))
                       and then
                       (for all J2 in 0 .. J - 1 =>
                          CV.Same_Value (W (4 * I + J2),
                                         Last_Unpack (I).Bits (J2)))));
               W (4 * I + J) := B (J);
            end loop;
         end loop;
      end Word_Of;

      --  The 8 bits of the count of blocks, nb, inputs of the witness.
      --  Apart from Run's body, so that the provers see only this loop.
      procedure Count_Bits (B : out Byte_Bits)
      with Post => All_Valid (B)
      is
         pragma Postcondition (Proof_Only => Nb_Ok (B));
      begin
         B := [others => CV.Zero_Value];
         for T in 0 .. 7 loop
            B (T) := Var (NX + W_Count + T);
            pragma Loop_Invariant (for all J in 0 .. T => CV.Valid (B (J)));
            pragma Loop_Invariant
              (Proof_Only =>
                 (for all J in 0 .. T =>
                    CV.Same_Value
                      (B (J), CV.Var (Public_Count + W_Count + J))));
         end loop;
      end Count_Bits;

      --  The byte of the preimage at P, mdoc_hash.h 287 to 297: the
      --  prefix's constants, then the message's bits.
      procedure Byte_At (P : Natural; B : out Byte_Bits)
      with Pre  =>
              (Proof_Only =>
                 Ok and then Wit and then P < 64 * Max_Blocks),
           Post =>
              (Proof_Only =>
                 Ok and then Wit and then Kept (E.St'Old)
                 and then All_Valid (B)
                 and then
                 (for all T in 0 .. 7 =>
                    CV.Same_Value (B (T), Byte_Val (P, T))))
      is
      begin
         B := [others => CV.Zero_Value];
         if P < Prefix_Length then
            Vbit (Prefix_Bytes (P), B);
         else
            for T in 0 .. 7 loop
               B (T) := Var (NX + W_Message + 8 * (P - Prefix_Length) + T);
               pragma Loop_Invariant
                 (for all J in 0 .. T => CV.Valid (B (J)));
               pragma Loop_Invariant
                 (Proof_Only =>
                    (for all J in 0 .. T =>
                       CV.Same_Value (B (J), Byte_Val (P, J))));
            end loop;
         end if;
      end Byte_At;

      --  The element index of word K's first element in part Off of the
      --  trace of block Bk (BlockWitness::input, flatsha256_circuit.h 69
      --  to 87): outw at 8 k, oute at 384 + 16 k, outa at 392 + 16 k,
      --  h1 at 1408 + 8 k.
      function Trace_El (Bk, Off : Natural) return Natural is
        (Trace_Size * Bk + Off)
      with Pre => Bk < Max_Blocks and then Off <= Trace_Size - 8;

      --  The loops of the end of Run (assert_hash, assert_zero_padding,
      --  find_len) run apart, after the declarations of Run, below.

      --  find_len, 294: each bit of the length asserted a bit.
      procedure Length_Bits (Ln : Bit_Vector)
      with Pre  =>
              (Proof_Only =>
                 Ok and then Wit and then Chain_Kept and then All_Valid (Ln)),
           Post =>
              (Proof_Only =>
                 Ok and then Wit and then Chain_Kept and then Kept (E.St'Old))
      is
      begin
         for J in Ln'Range loop
            pragma Loop_Invariant (Ok);
            pragma Loop_Invariant
              (Proof_Only =>
                 Wit and then Chain_Kept and then Kept (E.St'Loop_Entry));
            Assert_Is_Bit (Ln (J));
         end loop;
      end Length_Bits;

      ----------------------------------------------------------------
      --  FlatSHA256Circuit, lib/circuits/sha/flatsha256_circuit.h
      ----------------------------------------------------------------

      --  vxor3 of three rotations or shifts of X, 306 to 328: bit i is
      --  the xor of X at i + R1, i + R2 and i + R3 (mod 32), a shift
      --  (Shr) giving the constant 0 past bit 31.
      procedure Xor3_Rot
        (X : Word; R1, R2, R3 : Natural; Shr : Boolean; W : out Word)
      with Pre  =>
              (Proof_Only =>
                 Ok and then Wit and then All_Valid (X)
                 and then R1 < 32 and then R2 < 32 and then R3 < 32),
           Post =>
              (Proof_Only =>
                 Ok and then Wit and then Kept (E.St'Old)
                 and then All_Valid (W)
                 and then
                 (if E.St = CE.Running then
                    Xor3_Ok (Last_Xor3, X, R1, R2, R3, Shr, W)))
      is
         A, B, C, T : Value;
      begin
         W := [others => CV.Zero_Value];
         for I in 0 .. 31 loop
            pragma Loop_Invariant (Ok and then All_Valid (W));
            pragma Loop_Invariant
              (Proof_Only => Wit and then Kept (E.St'Loop_Entry));
            pragma Loop_Invariant
              (Proof_Only =>
                 (if E.St = CE.Running then
                    (for all I2 in 0 .. I - 1 =>
                       Xor_Ok (X ((I2 + R1) mod 32), X ((I2 + R2) mod 32),
                               Last_Xor3 (I2))
                       and then
                       Xor_Ok (Last_Xor3 (I2), Xor3_C (X, R3, Shr, I2),
                               W (I2)))));
            A := X ((I + R1) mod 32);
            B := X ((I + R2) mod 32);
            if Shr then
               C := (if I + R3 < 32 then X (I + R3) else Bit (False));
            else
               C := X ((I + R3) mod 32);
            end if;
            Lxor (A, B, T);
            Last_Xor3 (I) := T;
            Lxor (T, C, W (I));
         end loop;
      end Xor3_Rot;

      --  The block's state and words, on the heap.
      type Block_Words is record
         W     : Word_Array (0 .. 63);   --  the schedule
         S     : Word_Array (0 .. 7);    --  a .. h
         H0    : Word_Array (0 .. 7);
         Terms : Word_Array (0 .. 4);
         T0, T1, T2 : Word;
      end record;
      type Block_Ptr is access Block_Words;

      procedure Free is new Ada.Unchecked_Deallocation
        (Block_Words, Block_Ptr);

      function Block_Ok (Bl : Block_Ptr) return Boolean is
        (Bl /= null
         and then All_Valid (Bl.W) and then All_Valid (Bl.S)
         and then All_Valid (Bl.H0) and then All_Valid (Bl.Terms)
         and then All_Valid (Bl.T0) and then All_Valid (Bl.T1)
         and then All_Valid (Bl.T2));

      --  assert_transform_block, 91 to 150, for block Bk: the message
      --  words already in Bl.W (0 .. 15), the initial state in Bl.H0.
      procedure Transform (Bk : Natural; Bl : Block_Ptr)
      with Pre  =>
              (Proof_Only =>
                 Ok and then Wit and then Bk < Max_Blocks
                 and then Block_Ok (Bl) and then Pows /= null
                 and then Shape_Kept and then Words_Upto (Bk, 0, 8)
                 and then W_Ports (Bl.W, Shape.Tw, Bk, 16)
                 and then H0_Ports (Bl.H0, Shape.Hw, Bk)),
           Post =>
              (Proof_Only =>
                 Ok and then Wit and then Kept (E.St'Old)
                 and then Block_Ok (Bl) and then Pows /= null
                 and then Shape_Kept and then Words_Upto (Bk + 1, 0, 0))
      is

         --  Schedule word I and its record, apart from Transform's body.
         procedure Sched_Word (I : Natural)
         with Pre  =>
                 (Proof_Only =>
                    Ok and then Wit and then Bk < Max_Blocks
                    and then I in Sched_Index
                    and then Block_Ok (Bl) and then Pows /= null
                    and then Shape_Kept
                    and then Words_Upto (Bk, I - 16, 8)
                    and then W_Ports (Bl.W, Shape.Tw, Bk, I)
                    and then H0_Ports (Bl.H0, Shape.Hw, Bk)),
              Post =>
                 (Proof_Only =>
                    Ok and then Wit and then Kept (E.St'Old)
                    and then Block_Ok (Bl) and then Pows /= null
                    and then Shape_Kept
                    and then Words_Upto (Bk, I - 15, 8)
                    and then W_Ports (Bl.W, Shape.Tw, Bk, I + 1)
                    and then H0_Ports (Bl.H0, Shape.Hw, Bk))
         is
            pragma Annotate
              (GNATprove, Hide_Info, "Expression_Function_Body", Tw_Upto);
            pragma Annotate
              (GNATprove, Hide_Info, "Expression_Function_Body", Hw_Upto);
            pragma Annotate
              (GNATprove, Hide_Info, "Expression_Function_Body", Same_Word);
            pragma Annotate
              (GNATprove, Hide_Info, "Expression_Function_Body", Sched_Ok);
            pragma Annotate
              (GNATprove, Hide_Info, "Expression_Function_Body", Sc_Upto);
            pragma Annotate
              (GNATprove, Hide_Info, "Expression_Function_Body", Round_Ok);
            pragma Annotate
              (GNATprove, Hide_Info, "Expression_Function_Body", Rd_Upto);
            pragma Annotate
              (GNATprove, Hide_Info, "Expression_Function_Body", Final_Ok);
            pragma Annotate
              (GNATprove, Hide_Info, "Expression_Function_Body", Fn_Upto);
            Sm : Value;
            R  : Sched_Rec := No_Sched_Rec with Ghost => Proof_Only;
         begin
            R.In2 := Bl.W (I - 2);
            Xor3_Rot (Bl.W (I - 2), 17, 19, 10, True, Bl.Terms (0));
            R.Q1 := Last_Xor3;
            Bl.Terms (1) := Bl.W (I - 7);
            R.In15 := Bl.W (I - 15);
            Xor3_Rot (Bl.W (I - 15), 7, 18, 3, True, Bl.Terms (2));
            R.Q2 := Last_Xor3;
            Bl.Terms (3) := Bl.W (I - 16);
            Word_Of (Trace_El (Bk, 8 * (I - 16)), Bl.W (I));
            pragma Assert
              (Proof_Only =>
                 Word_El (Bk, I - 16) =
                 Trace_El (Bk, 8 * (I - 16)));
            Last_Word := (U => Last_Unpack, W => Bl.W (I));
            Lemma_Word_Rec_Intro
              (Last_Word, Word_El (Bk, I - 16), Shape.G1, Cx);
            Lemma_Tw_Put (Shape.Tw, Shape.G1, Cx, Bk, I - 16, Last_Word);
            Lemma_Sc_Tw_Put
              (Shape.Sc, Shape.Tw, Cx, Bk, I, I - 16, Last_Word);
            Lemma_Rd_Tw_Put
              (Shape.Rd, Shape.Tw, Shape.Hw, Cx, Bk, 0, I - 16, Last_Word);
            Lemma_Fn_Tw_Put
              (Shape.Fn, Shape.Tw, Shape.Hw, Cx, Bk, 0, I - 16, Last_Word);
            Shape.Tw := Tw_Put (Shape.Tw, Bk, I - 16, Last_Word);
            Lemma_Same_Word_Refl (Last_Word.W);
            pragma Assert
              (Proof_Only =>
                 (if E.St = CE.Running then
                    Sc_Upto (Shape.Sc, Shape.Tw, Cx, Bk, I)));
            Add_List_Range (0, 4, Bl.Terms, Sm);
            R.L := Bl.Terms;
            R.Ad := Last_Add;
            R.Sm := Sm;
            Assert_Eqmod (Bl.W (I), Sm, 4);
            R.Eq := Last_Eqmod;
            R.Outw := Bl.W (I);
            pragma Assert
              (Proof_Only =>
                 (if E.St = CE.Running then
                   Xor3_Ok (R.Q1, R.In2, 17, 19, 10, True, R.L (0))));
            pragma Assert
              (Proof_Only =>
                 (if E.St = CE.Running then
                   Xor3_Ok (R.Q2, R.In15, 7, 18, 3, True, R.L (2))));
            pragma Assert
              (Proof_Only =>
                 (if E.St = CE.Running then
                   Add_Ok (R.Ad, 0, 4, R.L, Cx)));
            pragma Assert
              (Proof_Only =>
                 (if E.St = CE.Running then
                   CVG.Same_Value (R.Ad (4) (0).R, R.Sm)));
            pragma Assert
              (Proof_Only =>
                 (if E.St = CE.Running then
                   Eqmod_Ok (R.Eq, R.Outw, R.Sm, 4, Cx)));
            pragma Assert
              (Proof_Only =>
                 (if E.St = CE.Running then
                   Sched_Inst (R, Cx)));
            pragma Assert
              (Proof_Only =>
                 Sched_Ports (R, Shape.Tw, Bk, I));
            Lemma_Sched_Intro (R, Shape.Tw, Bk, I, Cx);
            pragma Assert
              (Proof_Only =>
                 (if E.St = CE.Running then
                   Sched_Ok (R, Shape.Tw, Bk, I, Cx)));
            Lemma_Sc_Put (Shape.Sc, Shape.Tw, Cx, Bk, I, R);
            pragma Assert
              (Proof_Only =>
                 (if E.St = CE.Running then
                   Sc_Upto (Sc_Put (Shape.Sc, Bk, I, R), Shape.Tw, Cx, Bk,
                             I + 1)));
            Shape.Sc := Sc_Put (Shape.Sc, Bk, I, R);
            pragma Assert
              (Proof_Only =>
                 (if E.St = CE.Running then
                    Sc_Upto (Shape.Sc, Shape.Tw, Cx, Bk, I + 1)));
            pragma Assert
              (Proof_Only => Natural'Min (I - 15, 48) + 16 = I + 1);
         end Sched_Word;

         --  The round record stored: its intro and the step of Rd_Upto,
         --  apart from Round_Step. Only Rd changes, as a parameter, so
         --  that Round_Step's checks keep the rest of Shape without
         --  carrying the record's instances.
         procedure Close_Round
           (Rd : in out Round_Recs; Tw : Trace_Recs; Hw : H0_Recs;
            R  : Round_Rec; T : Round_Index)
         with Ghost => Proof_Only,
              Pre  =>
                 CE.Context_Ok (Cx) and then Bk < Max_Blocks
                 and then Round_Ports (R, Tw, Hw, Bk, T)
                 and then
                 (if E.St = CE.Running then
                    Rd_Upto (Rd, Tw, Hw, Cx, Bk, T)
                    and then Round_Inst (R, Cx)),
              Post =>
                 (if E.St = CE.Running then
                    Rd_Upto (Rd, Tw, Hw, Cx, Bk, T + 1))
         is
            pragma Annotate
              (GNATprove, Hide_Info, "Expression_Function_Body", Round_Ok);
            pragma Annotate
              (GNATprove, Hide_Info, "Expression_Function_Body", Rd_Upto);
         begin
            Lemma_Round_Intro (R, Tw, Hw, Bk, T, Cx);
            Lemma_Rd_Put (Rd, Tw, Hw, Cx, Bk, T, R);
            Rd := Rd_Put (Rd, Bk, T, R);
         end Close_Round;

         --  Round T and its record, apart from Transform's body.
         procedure Round_Step (T : Natural)
         with Pre  =>
                 (Proof_Only =>
                    Ok and then Wit and then Bk < Max_Blocks
                    and then T in Round_Index
                    and then Block_Ok (Bl) and then Pows /= null
                    and then Shape_Kept
                    and then Words_Upto (Bk, 48 + 2 * T, 8)
                    and then W_Ports (Bl.W, Shape.Tw, Bk, 64)
                    and then H0_Ports (Bl.H0, Shape.Hw, Bk)
                    and then S_Ports (Bl.S, Shape.Tw, Shape.Hw, Bk, T)),
              Post =>
                 (Proof_Only =>
                    Ok and then Wit and then Kept (E.St'Old)
                    and then Block_Ok (Bl) and then Pows /= null
                    and then Shape_Kept
                    and then Words_Upto (Bk, 50 + 2 * T, 8)
                    and then W_Ports (Bl.W, Shape.Tw, Bk, 64)
                    and then H0_Ports (Bl.H0, Shape.Hw, Bk)
                    and then S_Ports (Bl.S, Shape.Tw, Shape.Hw, Bk, T + 1))
         is
            pragma Annotate
              (GNATprove, Hide_Info, "Expression_Function_Body", Tw_Upto);
            pragma Annotate
              (GNATprove, Hide_Info, "Expression_Function_Body", Hw_Upto);
            pragma Annotate
              (GNATprove, Hide_Info, "Expression_Function_Body", Same_Word);
            pragma Annotate
              (GNATprove, Hide_Info, "Expression_Function_Body", Sched_Ok);
            pragma Annotate
              (GNATprove, Hide_Info, "Expression_Function_Body", Sc_Upto);
            pragma Annotate
              (GNATprove, Hide_Info, "Expression_Function_Body", Round_Ok);
            pragma Annotate
              (GNATprove, Hide_Info, "Expression_Function_Body", Rd_Upto);
            pragma Annotate
              (GNATprove, Hide_Info, "Expression_Function_Body", Final_Ok);
            pragma Annotate
              (GNATprove, Hide_Info, "Expression_Function_Body", Fn_Upto);
            V1, V2, Ed, T1v, T2v, Sig0, Vmaj : Value;
            Kt : Unsigned_64;
            R  : Round_Rec := No_Round_Rec with Ghost => Proof_Only;
         begin
            --  t1 = h + Sigma1 (e) + Ch (e, f, g) + K_t + w_t.
            Bl.Terms (0) := Bl.S (7);
            Xor3_Rot (Bl.S (4), 6, 11, 25, False, Bl.Terms (1));
            pragma Assert (Proof_Only => Shape_Kept);
            R.Q1 := Last_Xor3;
            Ch_Word (Bl.S (4), Bl.S (5), Bl.S (6), Bl.Terms (2));
            pragma Assert (Proof_Only => Shape_Kept);
            R.Chs := Last_Chs;
            Kt := Unsigned_64 (Sha256.Round_Constant (T));
            Vbit (Kt, Bl.Terms (3));
            pragma Assert (Proof_Only => Shape_Kept);
            Lemma_Same_Word_Intro (Bl.Terms (3), K_Port (T));
            Bl.Terms (4) := Bl.W (T);
            Add_List_Range (0, 5, Bl.Terms, T1v);
            pragma Assert (Proof_Only => Shape_Kept);
            R.L := Bl.Terms;
            R.Ad := Last_Add;
            R.T1 := T1v;
            --  t2 = Sigma0 (a) + Maj (a, b, c).
            Xor3_Rot (Bl.S (0), 2, 13, 22, False, Bl.T0);
            pragma Assert (Proof_Only => Shape_Kept);
            R.Q0 := Last_Xor3;
            R.S0 := Bl.T0;
            As_Field_Element (Bl.T0, Sig0);
            pragma Assert (Proof_Only => Shape_Kept);
            R.Af0 := Last_Afe;
            R.V0 := Sig0;
            Maj_Word (Bl.S (0), Bl.S (1), Bl.S (2), Bl.T1);
            pragma Assert (Proof_Only => Shape_Kept);
            R.Mjs := Last_Majs;
            R.Mj := Bl.T1;
            As_Field_Element (Bl.T1, Vmaj);
            pragma Assert (Proof_Only => Shape_Kept);
            R.Afm := Last_Afe;
            R.Vm := Vmaj;
            Times (Sig0, Vmaj, T2v);
            pragma Assert (Proof_Only => Shape_Kept);
            R.Tm2 := CE.Last_Times;
            R.T2 := T2v;
            R.Sv := Bl.S;
            --  h, g, f := g, f, e; e := oute_t, asserted d + t1.
            Bl.S (7) := Bl.S (6);
            Bl.S (6) := Bl.S (5);
            Bl.S (5) := Bl.S (4);
            Word_Of (Trace_El (Bk, 384 + 16 * T), Bl.S (4));
            pragma Assert
              (Proof_Only =>
                 Word_El (Bk, 48 + 2 * T) =
                 Trace_El (Bk, 384 + 16 * T));
            Last_Word := (U => Last_Unpack, W => Bl.S (4));
            Lemma_Word_Rec_Intro
              (Last_Word, Word_El (Bk, 48 + 2 * T), Shape.G1, Cx);
            Lemma_Tw_Put (Shape.Tw, Shape.G1, Cx, Bk, 48 + 2 * T, Last_Word);
            Lemma_Sc_Tw_Put
              (Shape.Sc, Shape.Tw, Cx, Bk, 64, 48 + 2 * T, Last_Word);
            Lemma_Rd_Tw_Put
              (Shape.Rd, Shape.Tw, Shape.Hw, Cx, Bk, T, 48 + 2 * T,
               Last_Word);
            Lemma_Fn_Tw_Put
              (Shape.Fn, Shape.Tw, Shape.Hw, Cx, Bk, 0, 48 + 2 * T,
               Last_Word);
            Shape.Tw := Tw_Put (Shape.Tw, Bk, 48 + 2 * T, Last_Word);
            Lemma_Same_Word_Refl (Last_Word.W);
            R.Oe := Bl.S (4);
            As_Field_Element (Bl.S (3), Ed);
            pragma Assert (Proof_Only => Shape_Kept);
            R.Afd := Last_Afe;
            R.Vd := Ed;
            Times (T1v, Ed, V1);
            pragma Assert (Proof_Only => Shape_Kept);
            R.Tme := CE.Last_Times;
            R.Pe := V1;
            Assert_Eqmod (Bl.S (4), V1, 6);
            pragma Assert (Proof_Only => Shape_Kept);
            R.Eqe := Last_Eqmod;
            --  d, c, b := c, b, a; a := outa_t, asserted t1 + t2.
            Bl.S (3) := Bl.S (2);
            Bl.S (2) := Bl.S (1);
            Bl.S (1) := Bl.S (0);
            Word_Of (Trace_El (Bk, 392 + 16 * T), Bl.S (0));
            pragma Assert (Proof_Only => Block_Ok (Bl));
            pragma Assert (Proof_Only => Shape_Kept);
            pragma Assert
              (Proof_Only =>
                 Word_El (Bk, 49 + 2 * T) =
                 Trace_El (Bk, 392 + 16 * T));
            Last_Word := (U => Last_Unpack, W => Bl.S (0));
            Lemma_Word_Rec_Intro
              (Last_Word, Word_El (Bk, 49 + 2 * T), Shape.G1, Cx);
            Lemma_Tw_Put (Shape.Tw, Shape.G1, Cx, Bk, 49 + 2 * T, Last_Word);
            Lemma_Sc_Tw_Put
              (Shape.Sc, Shape.Tw, Cx, Bk, 64, 49 + 2 * T, Last_Word);
            Lemma_Rd_Tw_Put
              (Shape.Rd, Shape.Tw, Shape.Hw, Cx, Bk, T, 49 + 2 * T,
               Last_Word);
            Lemma_Fn_Tw_Put
              (Shape.Fn, Shape.Tw, Shape.Hw, Cx, Bk, 0, 49 + 2 * T,
               Last_Word);
            Shape.Tw := Tw_Put (Shape.Tw, Bk, 49 + 2 * T, Last_Word);
            Lemma_Same_Word_Refl (Last_Word.W);
            pragma Assert
              (Proof_Only =>
                 (if E.St = CE.Running then
                    Rd_Upto (Shape.Rd, Shape.Tw, Shape.Hw, Cx, Bk, T)));
            R.Oa := Bl.S (0);
            Times (T1v, T2v, V2);
            pragma Assert (Proof_Only => Shape_Kept);
            R.Tma := CE.Last_Times;
            R.Pa := V2;
            Assert_Eqmod (Bl.S (0), V2, 7);
            pragma Assert (Proof_Only => Shape_Kept);
            R.Eqa := Last_Eqmod;
            pragma Assert (Proof_Only => CE.Context_Ok (Cx));
            pragma Assert (Proof_Only => Shape_Kept);
            pragma Assert
              (Proof_Only =>
                 (if E.St = CE.Running then
                   Xor3_Ok (R.Q1, R.Sv (4), 6, 11, 25, False, R.L (1))));
            pragma Assert
              (Proof_Only =>
                 (if E.St = CE.Running then
                   (for all J in Gadgets.Bit_Index =>
                          Ch_Ok (R.Chs (J), R.Sv (4) (J), R.Sv (5) (J),
                                 R.Sv (6) (J), R.L (2) (J), Cx))));
            pragma Assert
              (Proof_Only =>
                 (if E.St = CE.Running then
                   Add_Ok (R.Ad, 0, 5, R.L, Cx)
                       and then CVG.Same_Value (R.Ad (5) (0).R, R.T1)));
            pragma Assert
              (Proof_Only =>
                 (if E.St = CE.Running then
                   Xor3_Ok (R.Q0, R.Sv (0), 2, 13, 22, False, R.S0)));
            pragma Assert
              (Proof_Only =>
                 (if E.St = CE.Running then
                   Afe_Ok (R.Af0, 0, 32, R.S0, Cx)
                       and then CVG.Same_Value (R.Af0 (32) (0).R, R.V0)));
            pragma Assert
              (Proof_Only =>
                 (if E.St = CE.Running then
                   (for all J in Gadgets.Bit_Index =>
                          Maj_Ok (R.Mjs (J), R.Sv (0) (J), R.Sv (1) (J),
                                  R.Sv (2) (J), R.Mj (J), Cx))));
            pragma Assert
              (Proof_Only =>
                 (if E.St = CE.Running then
                   Afe_Ok (R.Afm, 0, 32, R.Mj, Cx)
                       and then CVG.Same_Value (R.Afm (32) (0).R, R.Vm)));
            pragma Assert
              (Proof_Only =>
                 (if E.St = CE.Running then
                   CE.Times_Ok (R.Tm2, Cx)
                       and then CVG.Same_Value (R.Tm2.X, R.V0)
                       and then CVG.Same_Value (R.Tm2.Y, R.Vm)
                       and then CVG.Same_Value (R.Tm2.R, R.T2)));
            pragma Assert
              (Proof_Only =>
                 (if E.St = CE.Running then
                   Afe_Ok (R.Afd, 0, 32, R.Sv (3), Cx)
                       and then CVG.Same_Value (R.Afd (32) (0).R, R.Vd)));
            pragma Assert
              (Proof_Only =>
                 (if E.St = CE.Running then
                   CE.Times_Ok (R.Tme, Cx)
                       and then CVG.Same_Value (R.Tme.X, R.T1)
                       and then CVG.Same_Value (R.Tme.Y, R.Vd)
                       and then CVG.Same_Value (R.Tme.R, R.Pe)));
            pragma Assert
              (Proof_Only =>
                 (if E.St = CE.Running then
                   Eqmod_Ok (R.Eqe, R.Oe, R.Pe, 6, Cx)));
            pragma Assert
              (Proof_Only =>
                 (if E.St = CE.Running then
                   CE.Times_Ok (R.Tma, Cx)
                       and then CVG.Same_Value (R.Tma.X, R.T1)
                       and then CVG.Same_Value (R.Tma.Y, R.T2)
                       and then CVG.Same_Value (R.Tma.R, R.Pa)));
            pragma Assert
              (Proof_Only =>
                 (if E.St = CE.Running then
                   Eqmod_Ok (R.Eqa, R.Oa, R.Pa, 7, Cx)));
            pragma Assert
              (Proof_Only =>
                 (if E.St = CE.Running then
                   Round_Inst (R, Cx)));
            pragma Assert
              (Proof_Only =>
                 Round_Ports (R, Shape.Tw, Shape.Hw, Bk, T));
            Lemma_S_Ports_Next (Bl.S, R, Shape.Tw, Shape.Hw, Bk, T);
            Close_Round (Shape.Rd, Shape.Tw, Shape.Hw, R, T);
            pragma Assert
              (Proof_Only =>
                 (if E.St = CE.Running then
                    Rd_Upto (Shape.Rd, Shape.Tw, Shape.Hw, Cx, Bk, T + 1)));
            pragma Assert
              (Proof_Only => Natural'Min ((50 + 2 * T - 48) / 2, 64) = T + 1);
         end Round_Step;

         --  Word I of the final state, apart from Transform's body so
         --  that its context stays small. Its word is recorded at H1_El,
         --  where block Bk + 1 reads its state.
         procedure Final_Word (I : Natural)
         with Pre  =>
                 (Proof_Only =>
                    Ok and then Wit and then Bk < Max_Blocks and then I < 8
                    and then Block_Ok (Bl) and then Pows /= null
                    and then Shape_Kept
                    and then Words_Upto (Bk, 176 + I, 8)
                    and then H0_Ports (Bl.H0, Shape.Hw, Bk)
                    and then S_Ports (Bl.S, Shape.Tw, Shape.Hw, Bk, 64)),
              Post =>
                 (Proof_Only =>
                    Ok and then Wit and then Kept (E.St'Old)
                    and then Block_Ok (Bl) and then Pows /= null
                    and then Shape_Kept
                    and then Words_Upto (Bk, 177 + I, 8)
                    and then H0_Ports (Bl.H0, Shape.Hw, Bk)
                    and then S_Ports (Bl.S, Shape.Tw, Shape.Hw, Bk, 64)
                    and then
                    (if E.St = CE.Running then
                       Word_Rec_Ok (Shape.Tw (Bk, 176 + I), H1_El (Bk, I),
                                    Shape.G1, Cx)))
         is
            pragma Annotate
              (GNATprove, Hide_Info, "Expression_Function_Body", Tw_Upto);
            pragma Annotate
              (GNATprove, Hide_Info, "Expression_Function_Body", Hw_Upto);
            pragma Annotate
              (GNATprove, Hide_Info, "Expression_Function_Body", Same_Word);
            pragma Annotate
              (GNATprove, Hide_Info, "Expression_Function_Body", Sched_Ok);
            pragma Annotate
              (GNATprove, Hide_Info, "Expression_Function_Body", Sc_Upto);
            pragma Annotate
              (GNATprove, Hide_Info, "Expression_Function_Body", Round_Ok);
            pragma Annotate
              (GNATprove, Hide_Info, "Expression_Function_Body", Rd_Upto);
            pragma Annotate
              (GNATprove, Hide_Info, "Expression_Function_Body", Final_Ok);
            pragma Annotate
              (GNATprove, Hide_Info, "Expression_Function_Body", Fn_Upto);
            H, S, Sm : Value;
            R : Final_Rec := No_Final_Rec with Ghost => Proof_Only;
         begin
            R.Hi := Bl.H0 (I);
            R.Si := Bl.S (I);
            As_Field_Element (Bl.H0 (I), H);
            R.AfH := Last_Afe;
            R.Vh := H;
            As_Field_Element (Bl.S (I), S);
            R.AfS := Last_Afe;
            R.Vs := S;
            Times (H, S, Sm);
            R.Tm := CE.Last_Times;
            R.P := Sm;
            Word_Of (Trace_El (Bk, 1408 + 8 * I), Bl.T2);
            pragma Assert
              (Proof_Only =>
                 Word_El (Bk, 176 + I) =
                 Trace_El (Bk, 1408 + 8 * I));
            Last_Word := (U => Last_Unpack, W => Bl.T2);
            Lemma_Word_Rec_Intro
              (Last_Word, Word_El (Bk, 176 + I), Shape.G1, Cx);
            Lemma_Tw_Put (Shape.Tw, Shape.G1, Cx, Bk, 176 + I, Last_Word);
            Lemma_Sc_Tw_Put
              (Shape.Sc, Shape.Tw, Cx, Bk, 64, 176 + I, Last_Word);
            Lemma_Rd_Tw_Put
              (Shape.Rd, Shape.Tw, Shape.Hw, Cx, Bk, 64, 176 + I, Last_Word);
            Lemma_Fn_Tw_Put
              (Shape.Fn, Shape.Tw, Shape.Hw, Cx, Bk, I, 176 + I, Last_Word);
            Shape.Tw := Tw_Put (Shape.Tw, Bk, 176 + I, Last_Word);
            Lemma_Same_Word_Refl (Last_Word.W);
            pragma Assert
              (Proof_Only =>
                 (if E.St = CE.Running then
                    Fn_Upto (Shape.Fn, Shape.Tw, Shape.Hw, Cx, Bk, I)));
            R.Outw := Bl.T2;
            Assert_Eqmod (Bl.T2, Sm, 2);
            R.Eq := Last_Eqmod;
            Lemma_Final_Intro (R, Shape.Tw, Shape.Hw, Bk, I, Cx);
            Lemma_Fn_Put (Shape.Fn, Shape.Tw, Shape.Hw, Cx, Bk, I, R);
            Shape.Fn := Fn_Put (Shape.Fn, Bk, I, R);
            pragma Assert
              (Proof_Only =>
                 (if E.St = CE.Running then
                    Fn_Upto (Shape.Fn, Shape.Tw, Shape.Hw, Cx, Bk, I + 1)));
         end Final_Word;
      begin
         --  The schedule, 101 to 107.
         for I in 16 .. 63 loop
            pragma Loop_Invariant
              (Ok and then Block_Ok (Bl) and then Pows /= null);
            pragma Loop_Invariant
              (Proof_Only => Wit and then Kept (E.St'Loop_Entry));
            pragma Loop_Invariant
              (Proof_Only => Shape_Kept and then Words_Upto (Bk, I - 16, 8));
            pragma Loop_Invariant
              (Proof_Only =>
                 W_Ports (Bl.W, Shape.Tw, Bk, I)
                 and then H0_Ports (Bl.H0, Shape.Hw, Bk));
            Sched_Word (I);
         end loop;
         --  The rounds, 109 to 138.
         Bl.S := Bl.H0;
         for T in 0 .. 63 loop
            pragma Loop_Invariant
              (Ok and then Block_Ok (Bl) and then Pows /= null);
            pragma Loop_Invariant
              (Proof_Only => Wit and then Kept (E.St'Loop_Entry));
            pragma Loop_Invariant
              (Proof_Only =>
                 Shape_Kept and then Words_Upto (Bk, 48 + 2 * T, 8));
            pragma Loop_Invariant
              (Proof_Only =>
                 W_Ports (Bl.W, Shape.Tw, Bk, 64)
                 and then H0_Ports (Bl.H0, Shape.Hw, Bk)
                 and then S_Ports (Bl.S, Shape.Tw, Shape.Hw, Bk, T));
            Round_Step (T);
         end loop;
         --  The final state, 142 to 149: h1_i = h0_i + the state's word i.
         for I in 0 .. 7 loop
            pragma Loop_Invariant
              (Ok and then Block_Ok (Bl) and then Pows /= null);
            pragma Loop_Invariant
              (Proof_Only => Wit and then Kept (E.St'Loop_Entry));
            pragma Loop_Invariant
              (Proof_Only =>
                 Shape_Kept and then Words_Upto (Bk, 176 + I, 8));
            pragma Loop_Invariant
              (Proof_Only =>
                 H0_Ports (Bl.H0, Shape.Hw, Bk)
                 and then S_Ports (Bl.S, Shape.Tw, Shape.Hw, Bk, 64));
            Final_Word (I);
         end loop;
         Lemma_Words_Next (Shape.Tw, Shape.Hw, Shape.G1, Cx, Bk);
         Lemma_Sc_Next (Shape.Sc, Shape.Tw, Cx, Bk);
         Lemma_Rd_Next (Shape.Rd, Shape.Tw, Shape.Hw, Cx, Bk);
         Lemma_Fn_Next (Shape.Fn, Shape.Tw, Shape.Hw, Cx, Bk);
      end Transform;

      Bl : Block_Ptr;
      B4 : Four_Bits;
      Nb : Bit_Vector (0 .. 7) := [others => CV.Zero_Value];
      BB : Byte_Bits;

      --  The records of the end of the run, kept here and put into Shape
      --  at the end (Catalogue_Hash.Steps).
      Ends_Hs : Hash_Recs := Shape.Hs with Ghost => Proof_Only;
      Ends_Zt : Zero_Recs := Shape.Zt with Ghost => Proof_Only;
      Ends_Lg : Length_Recs := Shape.Lg with Ghost => Proof_Only;

      --  The value of an element before block Bk, in the mux of
      --  assert_hash and in find_len: 0 before the first block.
      function Before (S : Value; Bk : Natural) return Value is
        (if Bk = 0 then CV.Zero_Value else S)
      with Ghost => Proof_Only;

      --  assert_hash, flatsha256_circuit.h 245 to 250: the selector Bt of
      --  block Bk times element P of the block's h1, added into Sel (P).
      procedure Select_Elem
        (Bt : Value; Bk, P : Natural; Sel : in out Bit_Vector)
      with Pre  =>
              (Proof_Only =>
                 Ok and then Wit and then Chain_Kept and then CV.Valid (Bt)
                 and then Sel'First = 0 and then Sel'Last = 63
                 and then All_Valid (Sel)
                 and then Bk < Max_Blocks and then P < 64
                 and then
                 (if E.St = CE.Running then
                    ST.Sb_Upto (Ends_Hs, Nb, Cx, Bk + 1)
                    and then ST.Sl_Upto (Ends_Hs, Cx, Bk, P)
                    and then CV.Same_Value (Bt, Ends_Hs.Bk (Bk).Bt)
                    and then
                    (for all P2 in Sel_Index =>
                       (if P2 >= P and then Bk > 0 then
                          CV.Same_Value
                            (Sel (P2), Ends_Hs.Sl (Bk - 1, P2).S)))
                    and then
                    (for all P2 in Sel_Index =>
                       (if P2 < P then
                          CV.Same_Value (Sel (P2), Ends_Hs.Sl (Bk, P2).S))))),
           Post =>
              (Proof_Only =>
                 Ok and then Wit and then Chain_Kept and then Kept (E.St'Old)
                 and then All_Valid (Sel)
                 and then
                 (if E.St = CE.Running then
                    ST.Sb_Upto (Ends_Hs, Nb, Cx, Bk + 1)
                    and then ST.Sl_Upto (Ends_Hs, Cx, Bk, P + 1)
                    and then CV.Same_Value (Bt, Ends_Hs.Bk (Bk).Bt)
                    and then
                    (for all P2 in Sel_Index =>
                       (if P2 > P and then Bk > 0 then
                          CV.Same_Value
                            (Sel (P2), Ends_Hs.Sl (Bk - 1, P2).S)))
                    and then
                    (for all P2 in Sel_Index =>
                       (if P2 <= P then
                          CV.Same_Value (Sel (P2), Ends_Hs.Sl (Bk, P2).S)))))
      is
         M, S : Value;
         R    : Sel_Rec :=
           (Tm => CE.No_Times, Bt | M | Pv | S => CV.Zero_Value)
         with Ghost => Proof_Only;
      begin
         Times (Bt, Var (NX + W_Blocks + Trace_El (Bk, 1408 + 8 * (P / 8))
                         + P mod 8),
                M);
         R := (Tm => CE.Last_Times, Bt => Bt, M => M, Pv => Sel (P),
               S  => M);
         if Bk = 0 then
            Sel (P) := M;
         else
            Add (Sel (P), M, S);
            R.S := S;
            Sel (P) := S;
         end if;
         ST.Lemma_Sl_Put (Ends_Hs, Nb, Cx, Bk, P, R);
         Ends_Hs := ST.Sl_Put (Ends_Hs, Bk, P, R);
      end Select_Elem;

      --  The selector of block Bk, veq (nb, Bk + 1), and its 64 terms of
      --  the mux.
      procedure Select_Block (Bk : Natural; Sel : in out Bit_Vector)
      with Pre  =>
              (Proof_Only =>
                 Ok and then Wit and then Chain_Kept and then All_Valid (Nb)
                 and then Sel'First = 0 and then Sel'Last = 63
                 and then All_Valid (Sel) and then Bk < Max_Blocks
                 and then
                 (if E.St = CE.Running then
                    ST.Sb_Upto (Ends_Hs, Nb, Cx, Bk)
                    and then ST.Sl_Upto (Ends_Hs, Cx, Bk, 0)
                    and then
                    (for all P in Sel_Index =>
                       (if Bk > 0 then
                          CV.Same_Value
                            (Sel (P), Ends_Hs.Sl (Bk - 1, P).S))))),
           Post =>
              (Proof_Only =>
                 Ok and then Wit and then Chain_Kept and then Kept (E.St'Old)
                 and then All_Valid (Sel)
                 and then
                 (if E.St = CE.Running then
                    ST.Sb_Upto (Ends_Hs, Nb, Cx, Bk + 1)
                    and then ST.Sl_Upto (Ends_Hs, Cx, Bk + 1, 0)
                    and then
                    (for all P in Sel_Index =>
                       CV.Same_Value (Sel (P), Ends_Hs.Sl (Bk, P).S))))
      is
         Bt : Value;
      begin
         Veq (Nb, Unsigned_64 (Bk + 1), Bt);
         ST.Lemma_Sb_Put (Ends_Hs, Nb, Cx, Bk, (Q => Last_Veq, Bt => Bt));
         Ends_Hs := ST.Sb_Put (Ends_Hs, Bk, (Q => Last_Veq, Bt => Bt));
         for P in 0 .. 63 loop
            pragma Loop_Invariant
              (Ok and then All_Valid (Sel) and then CV.Valid (Bt));
            pragma Loop_Invariant
              (Proof_Only =>
                 Wit and then Chain_Kept and then Kept (E.St'Loop_Entry));
            pragma Loop_Invariant
              (Proof_Only =>
                 (if E.St = CE.Running then
                    ST.Sb_Upto (Ends_Hs, Nb, Cx, Bk + 1)
                    and then ST.Sl_Upto (Ends_Hs, Cx, Bk, P)
                    and then CV.Same_Value (Bt, Ends_Hs.Bk (Bk).Bt)
                    and then
                    (for all P2 in Sel_Index =>
                       (if P2 >= P and then Bk > 0 then
                          CV.Same_Value
                            (Sel (P2), Ends_Hs.Sl (Bk - 1, P2).S)))
                    and then
                    (for all P2 in Sel_Index =>
                       (if P2 < P then
                          CV.Same_Value
                            (Sel (P2), Ends_Hs.Sl (Bk, P2).S)))));
            Select_Elem (Bt, Bk, P, Sel);
         end loop;
         ST.Lemma_Sl_Next (Ends_Hs, Cx, Bk);
      end Select_Block;

      --  Word J of the selected state: its 8 elements plucked, and its
      --  32 bits asserted equal to e's, in reverse byte order (251 to
      --  261).
      procedure Hash_Word (J : Natural; Sel : Bit_Vector)
      with Pre  =>
              (Proof_Only =>
                 Ok and then Wit and then Chain_Kept and then Pows /= null
                 and then Sel'First = 0 and then Sel'Last = 63
                 and then All_Valid (Sel) and then J < 8
                 and then
                 (if E.St = CE.Running then
                    ST.Sb_Upto (Ends_Hs, Nb, Cx, Max_Blocks)
                    and then ST.Sl_Upto (Ends_Hs, Cx, Max_Blocks, 0)
                    and then ST.Pl_Upto (Ends_Hs, Cx, 8 * J)
                    and then ST.Eq_Upto (Ends_Hs, Cx, J, 0)
                    and then
                    (for all P in Sel_Index =>
                       CV.Same_Value
                         (Sel (P), Ends_Hs.Sl (Max_Blocks - 1, P).S)))),
           Post =>
              (Proof_Only =>
                 Ok and then Wit and then Chain_Kept and then Pows /= null
                 and then Kept (E.St'Old)
                 and then
                 (if E.St = CE.Running then
                    ST.Sb_Upto (Ends_Hs, Nb, Cx, Max_Blocks)
                    and then ST.Sl_Upto (Ends_Hs, Cx, Max_Blocks, 0)
                    and then ST.Pl_Upto (Ends_Hs, Cx, 8 * J + 8)
                    and then ST.Eq_Upto (Ends_Hs, Cx, J + 1, 0)
                    and then
                    (for all P in Sel_Index =>
                       CV.Same_Value
                         (Sel (P), Ends_Hs.Sl (Max_Blocks - 1, P).S))))
      is
         Hj : Word := [others => CV.Zero_Value];
         Q4 : Four_Bits;
         Rp : Sel_Pluck :=
           (X    => CV.Zero_Value, E => No_G1.E,
            Bits => [others => CV.Zero_Value])
         with Ghost => Proof_Only;
         Re : E_Eq_Rec :=
           (Hb => CV.Zero_Value, Eq => (VT => CV.Zero_Value, A => CE.No_Done))
         with Ghost => Proof_Only;
      begin
         for Q in 0 .. 7 loop
            pragma Loop_Invariant (Ok and then Pows /= null);
            pragma Loop_Invariant (All_Valid (Hj));
            pragma Loop_Invariant
              (Proof_Only =>
                 Wit and then Chain_Kept and then Kept (E.St'Loop_Entry));
            pragma Loop_Invariant
              (Proof_Only =>
                 (if E.St = CE.Running then
                    ST.Sb_Upto (Ends_Hs, Nb, Cx, Max_Blocks)
                    and then ST.Sl_Upto (Ends_Hs, Cx, Max_Blocks, 0)
                    and then ST.Pl_Upto (Ends_Hs, Cx, 8 * J + Q)
                    and then ST.Eq_Upto (Ends_Hs, Cx, J, 0)
                    and then
                    (for all P in Sel_Index =>
                       CV.Same_Value
                         (Sel (P), Ends_Hs.Sl (Max_Blocks - 1, P).S))
                    and then
                    (for all Q2 in 0 .. 4 * Q - 1 =>
                       CV.Same_Value
                         (Hj (Q2),
                          Ends_Hs.Pl (8 * J + Q2 / 4).Bits (Q2 mod 4)))));
            Plucker_Bits (Sel (8 * J + Q), Q4);
            Rp := (X => Sel (8 * J + Q), E => Last_Elem, Bits => Q4);
            pragma Assert
              (Proof_Only =>
                 (if E.St = CE.Running then
                    Sel_Pluck_Ok
                      (Rp, Ends_Hs.Sl (Max_Blocks - 1, 8 * J + Q).S, Cx)));
            ST.Lemma_Pl_Put (Ends_Hs, Nb, Cx, 8 * J + Q, J, Rp);
            Ends_Hs := ST.Pl_Put (Ends_Hs, 8 * J + Q, Rp);
            for R in 0 .. 3 loop
               pragma Loop_Invariant (Ok and then Pows /= null);
               pragma Loop_Invariant
                 (All_Valid (Hj)
                  and then (for all I in Q4'Range => CV.Valid (Q4 (I))));
               pragma Loop_Invariant
                 (Proof_Only =>
                    (if E.St = CE.Running then
                       (for all Q2 in 0 .. 4 * Q + R - 1 =>
                          CV.Same_Value
                            (Hj (Q2),
                             Ends_Hs.Pl (8 * J + Q2 / 4).Bits (Q2 mod 4)))));
               Hj (4 * Q + R) := Q4 (R);
            end loop;
         end loop;
         for Q in 0 .. 31 loop
            pragma Loop_Invariant (Ok and then Pows /= null);
            pragma Loop_Invariant (All_Valid (Hj));
            pragma Loop_Invariant
              (Proof_Only =>
                 Wit and then Chain_Kept and then Kept (E.St'Loop_Entry));
            pragma Loop_Invariant
              (Proof_Only =>
                 (if E.St = CE.Running then
                    ST.Sb_Upto (Ends_Hs, Nb, Cx, Max_Blocks)
                    and then ST.Sl_Upto (Ends_Hs, Cx, Max_Blocks, 0)
                    and then ST.Pl_Upto (Ends_Hs, Cx, 8 * J + 8)
                    and then ST.Eq_Upto (Ends_Hs, Cx, J, Q)
                    and then
                    (for all P in Sel_Index =>
                       CV.Same_Value
                         (Sel (P), Ends_Hs.Sl (Max_Blocks - 1, P).S))
                    and then
                    (for all Q2 in Gadgets.Bit_Index =>
                       CV.Same_Value
                         (Hj (Q2),
                          Ends_Hs.Pl (8 * J + Q2 / 4).Bits (Q2 mod 4)))));
            Assert_Eq (Hj (Q), Var (NX + W_E + (7 - J) * 32 + Q));
            Re := (Hb => Hj (Q), Eq => Last_AEq);
            ST.Lemma_Eq_Put (Ends_Hs, Nb, Cx, J, Q, Re);
            Ends_Hs := ST.Eq_Put (Ends_Hs, J, Q, Re);
         end loop;
         ST.Lemma_Eq_Next (Ends_Hs, Cx, J);
      end Hash_Word;

      --  assert_zero_padding, flatsha256_circuit.h 267 to 278, block I:
      --  Want, vleq (nb, I), then for each byte, veq (byte, 0) and
      --  assert_implies (Want, it).
      procedure Pad_Block (I : Natural)
      with Pre  =>
              (Proof_Only =>
                 Ok and then Wit and then Chain_Kept and then All_Valid (Nb)
                 and then I < Max_Blocks
                 and then
                 (if E.St = CE.Running then
                    ST.Zb_Upto (Ends_Zt, Nb, Cx, I)
                    and then ST.Pd_Upto (Ends_Zt, Cx, I, 0))),
           Post =>
              (Proof_Only =>
                 Ok and then Wit and then Chain_Kept and then Kept (E.St'Old)
                 and then
                 (if E.St = CE.Running then
                    ST.Zb_Upto (Ends_Zt, Nb, Cx, I + 1)
                    and then ST.Pd_Upto (Ends_Zt, Cx, I + 1, 0)))
      is
         Want, Zr : Value;
         Bv       : Byte_Bits;
         R        : Pad_Rec :=
           (A  => [others => CV.Zero_Value], Z => No_Veq,
            W | Zr => CV.Zero_Value,
            Im => (NA => No_Not, O => No_Or, A1 => No_A1,
                   VNA | VT => CV.Zero_Value))
         with Ghost => Proof_Only;
      begin
         Vleq (Nb, Unsigned_64 (I), Want);
         ST.Lemma_Zb_Put
           (Ends_Zt, Nb, Cx, I, (Q => Last_Vleq, Want => Want));
         Ends_Zt := ST.Zb_Put (Ends_Zt, I, (Q => Last_Vleq, Want => Want));
         for J in 0 .. 63 loop
            pragma Loop_Invariant (Ok and then CV.Valid (Want));
            pragma Loop_Invariant
              (Proof_Only =>
                 Wit and then Chain_Kept and then Kept (E.St'Loop_Entry));
            pragma Loop_Invariant
              (Proof_Only =>
                 (if E.St = CE.Running then
                    ST.Zb_Upto (Ends_Zt, Nb, Cx, I + 1)
                    and then ST.Pd_Upto (Ends_Zt, Cx, I, J)
                    and then CV.Same_Value (Want, Ends_Zt.Bk (I).Want)));
            Byte_At (64 * I + J, Bv);
            Veq (Bv, 0, Zr);
            R := (A  => Bv, Z => Last_Veq, W => Want, Zr => Zr,
                  Im => R.Im);
            Assert_Implies (Want, Zr);
            R.Im := Last_Imp;
            ST.Lemma_Pd_Put (Ends_Zt, Nb, Cx, I, J, R);
            Ends_Zt := ST.Pd_Put (Ends_Zt, I, J, R);
         end loop;
         ST.Lemma_Pd_Next (Ends_Zt, Cx, I);
      end Pad_Block;

      --  find_len, flatsha256_circuit.h 286 to 293, block I: Isblk, veq
      --  (nb, I + 1), then the bits of the length bytes of the block,
      --  times Isblk, added into Ln.
      procedure Len_Block (I : Natural; Ln : in out Bit_Vector)
      with Pre  =>
              (Proof_Only =>
                 Ok and then Wit and then Chain_Kept and then All_Valid (Nb)
                 and then Ln'First = 0 and then Ln'Last = 63
                 and then All_Valid (Ln) and then I < Max_Blocks
                 and then
                 (if E.St = CE.Running then
                    ST.Lb_Upto (Ends_Lg, Nb, Cx, I)
                    and then ST.Ln_Upto (Ends_Lg, Cx, I, 0)
                    and then
                    (for all J in Len_Bit =>
                       CV.Same_Value
                         (Ln (J),
                          Before (Ends_Lg.Ln (Natural'Max (I, 1) - 1, J).S,
                                  I))))),
           Post =>
              (Proof_Only =>
                 Ok and then Wit and then Chain_Kept and then Kept (E.St'Old)
                 and then All_Valid (Ln)
                 and then
                 (if E.St = CE.Running then
                    ST.Lb_Upto (Ends_Lg, Nb, Cx, I + 1)
                    and then ST.Ln_Upto (Ends_Lg, Cx, I + 1, 0)
                    and then
                    (for all J in Len_Bit =>
                       CV.Same_Value (Ln (J), Ends_Lg.Ln (I, J).S))))
      is
         Bv          : Byte_Bits;
         Isblk, T, S : Value;
         R           : Len_Rec :=
           (Tm => CE.No_Times, Ib | Bv | T | Pv | S => CV.Zero_Value)
         with Ghost => Proof_Only;
      begin
         Veq (Nb, Unsigned_64 (I + 1), Isblk);
         ST.Lemma_Lb_Put
           (Ends_Lg, Nb, Cx, I, (Q => Last_Veq, Isblk => Isblk));
         Ends_Lg := ST.Lb_Put (Ends_Lg, I, (Q => Last_Veq, Isblk => Isblk));
         for J in 0 .. 63 loop
            pragma Loop_Invariant
              (Ok and then All_Valid (Ln) and then CV.Valid (Isblk));
            pragma Loop_Invariant
              (Proof_Only =>
                 Wit and then Chain_Kept and then Kept (E.St'Loop_Entry));
            pragma Loop_Invariant
              (Proof_Only =>
                 (if E.St = CE.Running then
                    ST.Lb_Upto (Ends_Lg, Nb, Cx, I + 1)
                    and then ST.Ln_Upto (Ends_Lg, Cx, I, J)
                    and then CV.Same_Value (Isblk, Ends_Lg.Bk (I).Isblk)
                    and then
                    (for all J2 in Len_Bit =>
                       (if J2 >= J then
                          CV.Same_Value
                            (Ln (J2),
                             Before
                               (Ends_Lg.Ln (Natural'Max (I, 1) - 1, J2).S,
                                I))))
                    and then
                    (for all J2 in Len_Bit =>
                       (if J2 < J then
                          CV.Same_Value (Ln (J2), Ends_Lg.Ln (I, J2).S)))));
            Byte_At (64 * I + 63 - J / 8, Bv);
            Land (Isblk, Bv (J mod 8), T);
            R := (Ib => Isblk, Bv => Bv (J mod 8), Tm => CE.Last_Times,
                  T  => T, Pv => Ln (J), S => T);
            pragma Assert
              (Proof_Only =>
                 (if E.St = CE.Running then
                    CV.Same_Value
                      (R.Pv,
                       (if I = 0 then CV.Zero_Value
                        else Ends_Lg.Ln (I - 1, J).S))));
            Lor_Exclusive (Ln (J), T, S);
            R.S := S;
            Ln (J) := S;
            pragma Assert
              (Proof_Only =>
                 (if E.St = CE.Running then
                    Len_Ok (R, Ends_Lg.Bk (I).Isblk,
                            (if I = 0 then CV.Zero_Value
                             else Ends_Lg.Ln (I - 1, J).S),
                            I, J, Cx)));
            ST.Lemma_Ln_Put (Ends_Lg, Nb, Cx, I, J, R);
            Ends_Lg := ST.Ln_Put (Ends_Lg, I, J, R);
         end loop;
         ST.Lemma_Ln_Next (Ends_Lg, Cx, I);
      end Len_Block;

      --  extract_vind, mdoc_hash.h 299 to 312: bits 0 to 2 and 15 to 63
      --  of the length asserted zero.
      procedure Vind_Checks (Ln : Bit_Vector)
      with Pre  =>
              (Proof_Only =>
                 Ok and then Wit and then Chain_Kept
                 and then Ln'First = 0 and then Ln'Last = 63
                 and then All_Valid (Ln)
                 and then
                 (if E.St = CE.Running then
                    ST.Lb_Upto (Ends_Lg, Nb, Cx, Max_Blocks)
                    and then ST.Ln_Upto (Ends_Lg, Cx, Max_Blocks, 0)
                    and then ST.Vd_Upto (Ends_Lg, Cx, 0)
                    and then
                    (for all J in Len_Bit =>
                       CV.Same_Value
                         (Ln (J), Ends_Lg.Ln (Max_Blocks - 1, J).S)))),
           Post =>
              (Proof_Only =>
                 Ok and then Wit and then Chain_Kept and then Kept (E.St'Old)
                 and then
                 (if E.St = CE.Running then
                    ST.Lb_Upto (Ends_Lg, Nb, Cx, Max_Blocks)
                    and then ST.Ln_Upto (Ends_Lg, Cx, Max_Blocks, 0)
                    and then ST.Vd_Upto (Ends_Lg, Cx, 64)))
      is
         R : Vind_Rec := (X => CV.Zero_Value, A => CE.No_Done)
         with Ghost => Proof_Only;
      begin
         for J in 0 .. 63 loop
            pragma Loop_Invariant (Ok);
            pragma Loop_Invariant
              (Proof_Only =>
                 Wit and then Chain_Kept and then Kept (E.St'Loop_Entry));
            pragma Loop_Invariant
              (Proof_Only =>
                 (if E.St = CE.Running then
                    ST.Lb_Upto (Ends_Lg, Nb, Cx, Max_Blocks)
                    and then ST.Ln_Upto (Ends_Lg, Cx, Max_Blocks, 0)
                    and then ST.Vd_Upto (Ends_Lg, Cx, J)
                    and then
                    (for all J2 in Len_Bit =>
                       CV.Same_Value
                         (Ln (J2), Ends_Lg.Ln (Max_Blocks - 1, J2).S))));
            if J < 3 or else J >= 15 then
               Assert0 (Ln (J));
               R := (X => Ln (J), A => CE.Last_Assert);
               ST.Lemma_Vd_Put (Ends_Lg, Nb, Cx, J, R);
               Ends_Lg := ST.Vd_Put (Ends_Lg, J, R);
            else
               ST.Lemma_Vd_Put (Ends_Lg, Nb, Cx, J, R);
            end if;
         end loop;
      end Vind_Checks;

      --  Chain: assert_hash, flatsha256_circuit.h 236 to 262. The bits
      --  of the selected state are those of pluck, without the assertions
      --  that each is a bit (ADR 0095).
      procedure Hash_Ends
      with Pre  =>
              (Proof_Only =>
                 Ok and then Wit and then Chain_Kept and then Pows /= null
                 and then All_Valid (Nb)),
           Post =>
              (Proof_Only =>
                 Ok and then Wit and then Chain_Kept and then Pows /= null
                 and then Kept (E.St'Old)
                 and then
                 (if E.St = CE.Running then
                    ST.Sb_Upto (Ends_Hs, Nb, Cx, Max_Blocks)
                    and then ST.Sl_Upto (Ends_Hs, Cx, Max_Blocks, 0)
                    and then ST.Pl_Upto (Ends_Hs, Cx, 64)
                    and then ST.Eq_Upto (Ends_Hs, Cx, 8, 0)))
      is
         Sel : Bit_Vector (0 .. 63) := [others => CV.Zero_Value];
      begin
         ST.Lemma_Hs_Start (Ends_Hs, Nb, Cx);
         for Bk in 0 .. Max_Blocks - 1 loop
            pragma Loop_Invariant
              (Ok and then Pows /= null and then All_Valid (Sel));
            pragma Loop_Invariant
              (Proof_Only =>
                 Wit and then Chain_Kept and then Kept (E.St'Loop_Entry));
            pragma Loop_Invariant
              (Proof_Only =>
                 (if E.St = CE.Running then
                    ST.Sb_Upto (Ends_Hs, Nb, Cx, Bk)
                    and then ST.Sl_Upto (Ends_Hs, Cx, Bk, 0)
                    and then
                    (for all P in Sel_Index =>
                       (if Bk > 0 then
                          CV.Same_Value
                            (Sel (P), Ends_Hs.Sl (Bk - 1, P).S)))));
            Select_Block (Bk, Sel);
         end loop;
         for J in 0 .. 7 loop
            pragma Loop_Invariant
              (Ok and then Pows /= null and then All_Valid (Sel));
            pragma Loop_Invariant
              (Proof_Only =>
                 Wit and then Chain_Kept and then Kept (E.St'Loop_Entry));
            pragma Loop_Invariant
              (Proof_Only =>
                 (if E.St = CE.Running then
                    ST.Sb_Upto (Ends_Hs, Nb, Cx, Max_Blocks)
                    and then ST.Sl_Upto (Ends_Hs, Cx, Max_Blocks, 0)
                    and then ST.Pl_Upto (Ends_Hs, Cx, 8 * J)
                    and then ST.Eq_Upto (Ends_Hs, Cx, J, 0)
                    and then
                    (for all P in Sel_Index =>
                       CV.Same_Value
                         (Sel (P), Ends_Hs.Sl (Max_Blocks - 1, P).S))));
            Hash_Word (J, Sel);
         end loop;
      end Hash_Ends;

      --  Zero_Tail: assert_zero_padding, flatsha256_circuit.h 267 to 278.
      procedure Zero_Ends
      with Pre  =>
              (Proof_Only =>
                 Ok and then Wit and then Chain_Kept and then All_Valid (Nb)),
           Post =>
              (Proof_Only =>
                 Ok and then Wit and then Chain_Kept and then Kept (E.St'Old)
                 and then
                 (if E.St = CE.Running then
                    ST.Zb_Upto (Ends_Zt, Nb, Cx, Max_Blocks)
                    and then ST.Pd_Upto (Ends_Zt, Cx, Max_Blocks, 0)))
      is
      begin
         ST.Lemma_Zt_Start (Ends_Zt, Nb, Cx);
         for I in 0 .. Max_Blocks - 1 loop
            pragma Loop_Invariant (Ok);
            pragma Loop_Invariant
              (Proof_Only =>
                 Wit and then Chain_Kept and then Kept (E.St'Loop_Entry));
            pragma Loop_Invariant
              (Proof_Only =>
                 (if E.St = CE.Running then
                    ST.Zb_Upto (Ends_Zt, Nb, Cx, I)
                    and then ST.Pd_Upto (Ends_Zt, Cx, I, 0)));
            Pad_Block (I);
         end loop;
      end Zero_Ends;

      --  Length: find_len, flatsha256_circuit.h 282 to 296, then the
      --  checks of extract_vind, mdoc_hash.h 299 to 312.
      procedure Length_Ends
      with Pre  =>
              (Proof_Only =>
                 Ok and then Wit and then Chain_Kept and then All_Valid (Nb)),
           Post =>
              (Proof_Only =>
                 Ok and then Wit and then Chain_Kept and then Kept (E.St'Old)
                 and then
                 (if E.St = CE.Running then
                    ST.Lb_Upto (Ends_Lg, Nb, Cx, Max_Blocks)
                    and then ST.Ln_Upto (Ends_Lg, Cx, Max_Blocks, 0)
                    and then ST.Vd_Upto (Ends_Lg, Cx, 64)))
      is
         Ln : Bit_Vector (0 .. 63) := [others => CV.Zero_Value];
      begin
         ST.Lemma_Lg_Start (Ends_Lg, Nb, Cx);
         for I in 0 .. Max_Blocks - 1 loop
            pragma Loop_Invariant (Ok and then All_Valid (Ln));
            pragma Loop_Invariant
              (Proof_Only =>
                 Wit and then Chain_Kept and then Kept (E.St'Loop_Entry));
            pragma Loop_Invariant
              (Proof_Only =>
                 (if E.St = CE.Running then
                    ST.Lb_Upto (Ends_Lg, Nb, Cx, I)
                    and then ST.Ln_Upto (Ends_Lg, Cx, I, 0)
                    and then ST.Vd_Upto (Ends_Lg, Cx, 0)
                    and then
                    (for all J in Len_Bit =>
                       CV.Same_Value
                         (Ln (J),
                          Before (Ends_Lg.Ln (Natural'Max (I, 1) - 1, J).S,
                                  I)))));
            Len_Block (I, Ln);
         end loop;
         Length_Bits (Ln);
         Vind_Checks (Ln);
      end Length_Ends;

      --  The bits of byte Q of message word I of block Bk, stored into
      --  Bl.W (I) (assert_message, flatsha256_circuit.h 192 to 221).
      --  Apart from Run's body, so that its provers see only the ports
      --  of the words and not the facts of the run before them.
      procedure Message_Byte (Bk, I, Q : Natural)
      with Pre  =>
              (Proof_Only =>
                 CE.Context_Ok (Cx)
                 and then Bk < Max_Blocks and then I <= 15 and then Q <= 3
                 and then Ok and then Pows /= null and then Block_Ok (Bl)
                 and then Wit
                 and then Shape_Kept and then Words_Upto (Bk, 0, 0)
                 and then W_Ports (Bl.W, Shape.Tw, Bk, I)
                 and then
                 (for all J in 0 .. 8 * Q - 1 =>
                    CV.Same_Value (Bl.W (I) (J), Msg_Port (Bk, I) (J)))),
           Post =>
              (Proof_Only =>
                 Ok and then Pows /= null and then Block_Ok (Bl)
                 and then Wit
                 and then Shape_Kept and then Words_Upto (Bk, 0, 0)
                 and then W_Ports (Bl.W, Shape.Tw, Bk, I)
                 and then
                 (for all J in 0 .. 8 * Q + 7 =>
                    CV.Same_Value (Bl.W (I) (J), Msg_Port (Bk, I) (J))))
      is
         pragma Annotate
           (GNATprove, Hide_Info, "Expression_Function_Body", G1_Ok);
         pragma Annotate
           (GNATprove, Hide_Info, "Expression_Function_Body", Kept_Ok);
         pragma Annotate
           (GNATprove, Hide_Info, "Expression_Function_Body", Unpack_Elem_Ok);
         pragma Annotate
           (GNATprove, Hide_Info, "Expression_Function_Body", Word_Rec_Ok);
         pragma Annotate
           (GNATprove, Hide_Info, "Expression_Function_Body", Tw_Upto);
         pragma Annotate
           (GNATprove, Hide_Info, "Expression_Function_Body", Hw_Upto);
         pragma Annotate
           (GNATprove, Hide_Info, "Expression_Function_Body", Same_Word);
         pragma Annotate
           (GNATprove, Hide_Info, "Expression_Function_Body", Sched_Ok);
         pragma Annotate
           (GNATprove, Hide_Info, "Expression_Function_Body", Sc_Upto);
         pragma Annotate
           (GNATprove, Hide_Info, "Expression_Function_Body", Round_Ok);
         pragma Annotate
           (GNATprove, Hide_Info, "Expression_Function_Body", Rd_Upto);
         pragma Annotate
           (GNATprove, Hide_Info, "Expression_Function_Body", Final_Ok);
         pragma Annotate
           (GNATprove, Hide_Info, "Expression_Function_Body", Fn_Upto);
      begin
         Byte_At (64 * Bk + 4 * I + 3 - Q, BB);
         for T in 0 .. 7 loop
            pragma Loop_Invariant
              (Ok and then Pows /= null and then Block_Ok (Bl)
               and then All_Valid (BB));
            pragma Loop_Invariant (Proof_Only => Wit);
            pragma Loop_Invariant
              (Proof_Only => Shape_Kept and then Words_Upto (Bk, 0, 0));
            pragma Loop_Invariant
              (Proof_Only =>
                 W_Ports (Bl.W, Shape.Tw, Bk, I)
                 and then
                 (for all J in 0 .. 7 =>
                    CV.Same_Value
                      (BB (J), Byte_Val (64 * Bk + 4 * I + 3 - Q, J)))
                 and then
                 (for all J in 0 .. 8 * Q + T - 1 =>
                    CV.Same_Value (Bl.W (I) (J), Msg_Port (Bk, I) (J))));
            Bl.W (I) (8 * Q + T) := BB (T);
         end loop;
      end Message_Byte;

      --  The record of word I of the state before block Bk, put into
      --  Shape. Apart from Run's body, so that its provers see only the
      --  records of the words and not the facts of the block's loops.
      procedure H0_Next (Bk, I : Natural)
      with Ghost => Proof_Only,
           Pre  =>
              CE.Context_Ok (Cx) and then Bl /= null
              and then Bk in 1 .. Max_Blocks - 1 and then I <= 7
              and then Shape_Kept and then Words_Upto (Bk, 0, I)
              and then W_Ports (Bl.W, Shape.Tw, Bk, 16)
              and then
              (for all I2 in 0 .. I - 1 =>
                 Same_Word (Bl.H0 (I2), H0_Port (Shape.Hw, Bk, I2)))
              and then Same_Word (Bl.H0 (I), Last_Word.W)
              and then
              (if E.St = CE.Running then
                 Word_Rec_Ok (Last_Word, H1_El (Bk - 1, I), Shape.G1, Cx)),
           Post =>
              Shape_Kept and then Words_Upto (Bk, 0, I + 1)
              and then W_Ports (Bl.W, Shape.Tw, Bk, 16)
              and then
              (for all I2 in 0 .. I =>
                 Same_Word (Bl.H0 (I2), H0_Port (Shape.Hw, Bk, I2)))
      is
      begin
         Lemma_Hw_Put (Shape.Hw, Shape.G1, Cx, Bk, I, Last_Word);
         Lemma_H0_Port_Put (Bl.H0, Shape.Hw, Bk, I, Last_Word);
         Lemma_Rd_Hw_Put
           (Shape.Rd, Shape.Tw, Shape.Hw, Cx, Bk, I, Last_Word);
         Lemma_Fn_Hw_Put
           (Shape.Fn, Shape.Tw, Shape.Hw, Cx, Bk, I, Last_Word);
         Shape.Hw := Hw_Put (Shape.Hw, Bk, I, Last_Word);
      end H0_Next;

      --  The clauses of the blocks, from the records every block kept.
      --  Apart from Run's body, so that its provers see Chain_Kept alone
      --  and not the facts of the end of the run.
      procedure Close_Blocks
      with Ghost => Proof_Only,
           Pre  => CE.Context_Ok (Cx) and then Chain_Kept,
           Post =>
              (if E.St = CE.Running then
                 Shape_Bits (Shape, Cx) and then Shape_G1 (Shape, Cx)
                 and then Shape_Words (Shape, Cx)
                 and then Shape_Sched (Shape, Cx)
                 and then Shape_Rounds (Shape, Cx)
                 and then Shape_Final (Shape, Cx))
      is
      begin
         Lemma_Words_Done (Shape, Cx);
      end Close_Blocks;
   begin
      --  Bits (X, W): each bit input asserted a bit (Logic::input,
      --  logic.h 976 to 980).
      for I in X_Id .. X_Tags - 1 loop
         pragma Loop_Invariant (Ok and then Pows /= null);
         pragma Loop_Invariant (Proof_Only => Wit);
         pragma Loop_Invariant
           (Proof_Only => (if E.St = CE.Running then Bits_Upto (I)));
         Assert_Is_Bit (Var (I));
         Shape.Bits (I) := Bit_Done;
      end loop;
      for I in W_E .. W_Blocks - 1 loop
         pragma Loop_Invariant (Ok and then Pows /= null);
         pragma Loop_Invariant (Proof_Only => Wit);
         pragma Loop_Invariant
           (Proof_Only => (if E.St = CE.Running then Bits_Upto (NX + I)));
         Assert_Is_Bit (Var (NX + I));
         Shape.Bits (NX + I) := Bit_Done;
      end loop;
      for I in W_Valid_From .. W_Item_Blocks - 1 loop
         pragma Loop_Invariant (Ok and then Pows /= null);
         pragma Loop_Invariant (Proof_Only => Wit);
         pragma Loop_Invariant
           (Proof_Only => (if E.St = CE.Running then Bits_Upto (NX + I)));
         Assert_Is_Bit (Var (NX + I));
         Shape.Bits (NX + I) := Bit_Done;
      end loop;
      for I in W_Digest_Index .. W_Pads - 1 loop
         pragma Loop_Invariant (Ok and then Pows /= null);
         pragma Loop_Invariant (Proof_Only => Wit);
         pragma Loop_Invariant
           (Proof_Only => (if E.St = CE.Running then Bits_Upto (NX + I)));
         Assert_Is_Bit (Var (NX + I));
         Shape.Bits (NX + I) := Bit_Done;
      end loop;

      --  G1: every element of the 40 traces plucked once, each bit
      --  asserted a bit (pluck, bit_plucker.h 140 to 151); its square
      --  and fourth power kept for the later unpacks.
      for El in 0 .. Elements - 1 loop
         pragma Loop_Invariant (Ok and then Pows /= null);
         pragma Loop_Invariant (Proof_Only => Wit);
         pragma Loop_Invariant
           (Proof_Only =>
              (if E.St = CE.Running then
                 Bits_Upto (Last_Bit_Var + 1) and then G1_Upto (El)
                 and then Pows_Upto (El)));
         Pluck_Element (El);
      end loop;

      --  Chain: assert_message, flatsha256_circuit.h 192 to 221, the
      --  words big-endian, then the transform of each block.
      Bl := new Block_Words'
        (W | S | H0 => [others => [others => CV.Zero_Value]],
         Terms => [others => [others => CV.Zero_Value]],
         T0 | T1 | T2 => [others => CV.Zero_Value]);
      Lemma_Words_Start (Shape.Tw, Shape.Hw, Shape.G1, Cx);
      Lemma_Sc_Start (Shape.Sc, Shape.Tw, Cx);
      Lemma_Rd_Start (Shape.Rd, Shape.Tw, Shape.Hw, Cx);
      Lemma_Fn_Start (Shape.Fn, Shape.Tw, Shape.Hw, Cx);
      for Bk in 0 .. Max_Blocks - 1 loop
         pragma Loop_Invariant
           (Ok and then Pows /= null and then Block_Ok (Bl));
         pragma Loop_Invariant (Proof_Only => Wit);
         pragma Loop_Invariant
           (Proof_Only => Shape_Kept and then Words_Upto (Bk, 0, 0));
         for I in 0 .. 15 loop
            pragma Loop_Invariant
              (Ok and then Pows /= null and then Block_Ok (Bl));
            pragma Loop_Invariant (Proof_Only => Wit);
            pragma Loop_Invariant
              (Proof_Only => Shape_Kept and then Words_Upto (Bk, 0, 0));
            pragma Loop_Invariant
              (Proof_Only => W_Ports (Bl.W, Shape.Tw, Bk, I));
            for Q in 0 .. 3 loop
               pragma Loop_Invariant
                 (Ok and then Pows /= null and then Block_Ok (Bl));
               pragma Loop_Invariant (Proof_Only => Wit);
               pragma Loop_Invariant
                 (Proof_Only => Shape_Kept and then Words_Upto (Bk, 0, 0));
               pragma Loop_Invariant
                 (Proof_Only =>
                    W_Ports (Bl.W, Shape.Tw, Bk, I)
                    and then
                    (for all J in 0 .. 8 * Q - 1 =>
                       CV.Same_Value (Bl.W (I) (J), Msg_Port (Bk, I) (J))));
               Message_Byte (Bk, I, Q);
            end loop;
            Lemma_Same_Word_Intro (Bl.W (I), Msg_Port (Bk, I));
         end loop;
         --  The invariants at the end of the body, so that after the
         --  last word they state what Transform requires.
         for I in 0 .. 7 loop
            if Bk = 0 then
               Lemma_Words_Start (Shape.Tw, Shape.Hw, Shape.G1, Cx);
               Vbit (Unsigned_64
                       (Sha256.Initial_State (Sha256.Word_Index (I))),
                     Bl.H0 (I));
               pragma Assert (Proof_Only => Block_Ok (Bl));
               Lemma_Same_Word_Intro (Bl.H0 (I), H0_Port (Shape.Hw, Bk, I));
            else
               Word_Of (Trace_El (Bk - 1, 1408 + 8 * I), Bl.H0 (I));
               pragma Assert (Proof_Only => Block_Ok (Bl));
               pragma Assert
                 (Proof_Only =>
                    H1_El (Bk - 1, I) = Trace_El (Bk - 1, 1408 + 8 * I));
               Last_Word := (U => Last_Unpack, W => Bl.H0 (I));
               Lemma_Word_Rec_Intro
                 (Last_Word, H1_El (Bk - 1, I), Shape.G1, Cx);
               Lemma_Same_Word_Refl (Last_Word.W);
               H0_Next (Bk, I);
            end if;
            pragma Loop_Invariant
              (Ok and then Pows /= null and then Block_Ok (Bl));
            pragma Loop_Invariant (Proof_Only => Wit);
            pragma Loop_Invariant
              (Proof_Only => Shape_Kept and then Words_Upto (Bk, 0, I + 1));
            pragma Loop_Invariant
              (Proof_Only =>
                 W_Ports (Bl.W, Shape.Tw, Bk, 16)
                 and then
                 (for all I2 in 0 .. I =>
                    Same_Word (Bl.H0 (I2), H0_Port (Shape.Hw, Bk, I2))));
         end loop;
         Transform (Bk, Bl);
      end loop;

      --  The end of the run: Chain, Zero_Tail and Length, with their
      --  records, put into Shape with those of the blocks.
      Count_Bits (Nb);
      Hash_Ends;
      Zero_Ends;
      Length_Ends;
      Close_Blocks;
      ST.Lemma_Ends_Put (Shape, Nb, Ends_Hs, Ends_Zt, Ends_Lg, Cx);
      Shape :=
        (Shape with delta Nb => Nb, Hs => Ends_Hs, Zt => Ends_Zt,
                          Lg => Ends_Lg);
      Free (Bl);
      Free (Pows);
   end Run;

   ----------------------
   -- Lemma_Witness_At --
   ----------------------

   procedure Lemma_Witness_At
     (P  : PC.Packed_Circuit; K : CC.Certificate; Cx : CE.Context;
      Wt : CE.Witness; Sh : Shape_State; V : SA.Element_Array)
   is
   begin
      CF.Lemma_Forms_Hold (P, K, Cx.Pool.all, Cx.Start.all, V);
      CE.Lemma_Points_At (Wt, Cx, K, V);
      for I in Cx.Asserts'Range loop
         CF.Lemma_Entry_Zero (P, K, Cx.Asserts (I), V);
         pragma Loop_Invariant
           (for all J in Cx.Asserts'First .. I =>
              SA.Same
                (SA."*" (CF.Meaning_At (Cx.Asserts (J).A, V),
                         CF.Meaning_At (Cx.Asserts (J).B, V)),
                 SA.Zero));
      end loop;
      CE.Lemma_Asserts_At (Wt, Cx, K, V);
   end Lemma_Witness_At;

   ---------------------
   -- Lemma_Is_Bit_At --
   ---------------------

   procedure Lemma_Is_Bit_At
     (B : Is_Bit_Rec; Cx : CE.Context; V : SA.Element_Array)
   is
      Vv : constant Element := CV.EvalV (B.V, V);
      Sq : constant Element := CV.EvalV (B.P, V);
      Ng : constant Element := CV.EvalV (B.Ng, V);
      M1 : constant Element := SA.Neg (SA.One);
   begin
      --  The product: Sq = Vv Vv.
      CE.Lemma_Times_At (B.VV, Cx, V);
      CV.Lemma_EvalV_Cong (B.VV.X, B.V, V);
      CV.Lemma_EvalV_Cong (B.VV.Y, B.V, V);
      CV.Lemma_EvalV_Cong (B.VV.R, B.P, V);
      pragma Assert (SA.Same (Sq, SA."*" (Vv, Vv)));
      --  The assertion: Vv + Ng = 0, Ng = -1 Sq.
      CV.Lemma_Scaled (B.Ng, M1, B.P, V);
      CV.Lemma_Sum (B.T, B.V, B.Ng, V);
      CE.Lemma_Done_At (B.A, B.T, Cx, V);
      pragma Assert (SA.Same (Ng, SA."*" (M1, Sq)));
      pragma Assert (SA.Same (SA."+" (Vv, Ng), SA.Zero));
      --  Ng = -Sq and Ng = -Vv, so Sq = Vv.
      SA.Lemma_Mul_Comm (M1, Sq);
      SA.RL.Lemma_Mul_Neg (Sq, SA.One);
      SA.Lemma_Mul_One (Sq);
      pragma Assert (SA.Same (Ng, SA.Neg (Sq)));
      SA.RL.Lemma_Neg_Unique (Vv, Ng);
      pragma Assert (SA.Same (SA.Neg (Sq), SA.Neg (Vv)));
      SA.Lemma_Add_Neg (Vv);
      SA.Lemma_Add_Comm (Vv, SA.Neg (Vv));
      SA.RL.Lemma_Neg_Unique (SA.Neg (Vv), Vv);
      SA.Lemma_Add_Neg (Sq);
      SA.Lemma_Add_Comm (Sq, SA.Neg (Sq));
      SA.RL.Lemma_Neg_Unique (SA.Neg (Sq), Sq);
      pragma Assert (SA.Same (Sq, Vv));
      pragma Assert (SA.Same (SA."*" (Vv, Vv), Vv));
      --  The same in the field's own operations: Mul (Vv, Vv) = Vv, so
      --  the assertion of G1 is Vv + Vv, zero limb by limb.
      SA.Lemma_Ops_Def (Vv, Vv);
      pragma Assert (SA.Same (GF2_128.Mul (Vv, Vv), Vv));
      pragma Assert
        (SA.Same (Gadgets.Bits.Bit_Assertion (Vv), GF2_128.Add (Vv, Vv)));
      pragma Assert (GF2_128.Add (Vv, Vv) = GF2_128.Zero);
      pragma Assert (Gadgets.Bits.Bit_Assertion (Vv) = GF2_128.Zero);
      Gadgets.Bits.Lemma_Output_Is_Bit (Vv);
   end Lemma_Is_Bit_At;

   ---------------------------
   -- The logic gadgets at V --
   ---------------------------

   --  Zero and one differ, and one plus one is zero (characteristic 2).
   procedure Lemma_Zero_One
   with Ghost => Proof_Only, Global => null,
        Post => not SA.Same (SA.Zero, SA.One)
                and then SA.Same (SA."+" (SA.One, SA.One), SA.Zero);

   procedure Lemma_Zero_One is
   begin
      pragma Assert (GF2_128.Zero /= GF2_128.One);
      Field_GF2_128.Laws.Lemma_Not_Same (GF2_128.Zero, GF2_128.One);
      SA.Lemma_Ops_Def (SA.One, SA.One);
      pragma Assert (GF2_128.Add (GF2_128.One, GF2_128.One) = GF2_128.Zero);
      Field_GF2_128.Laws.Lemma_Same
        (GF2_128.Add (GF2_128.One, GF2_128.One), GF2_128.Zero);
   end Lemma_Zero_One;

   procedure Lemma_Not_B (A, R : SA.Element) is
      M1 : constant SA.Element := SA.Neg (SA.One);
   begin
      Lemma_Zero_One;
      if SA.Same (A, SA.Zero) then
         SA.RL.Lemma_Mul_Zero (M1);
         SA.Lemma_Add_Zero (SA.One);
         pragma Assert (SA.Same (R, SA.One));
      else
         SA.Lemma_Mul_One (M1);
         SA.Lemma_Add_Neg (SA.One);
         pragma Assert (SA.Same (R, SA.Zero));
      end if;
   end Lemma_Not_B;

   procedure Lemma_And_B (A, B, R : SA.Element) is
   begin
      Lemma_Zero_One;
      if SA.Same (B, SA.Zero) then
         SA.RL.Lemma_Mul_Zero (A);
         pragma Assert (SA.Same (R, SA.Zero));
      else
         SA.Lemma_Mul_One (A);
         pragma Assert (SA.Same (R, A));
      end if;
   end Lemma_And_B;

   procedure Lemma_Xor_B (A, B, R : SA.Element) is
   begin
      Lemma_Zero_One;
      if SA.Same (B, SA.Zero) then
         SA.Lemma_Add_Zero (A);
         pragma Assert (SA.Same (R, A));
      elsif SA.Same (A, SA.Zero) then
         SA.RL.Lemma_Zero_Add (B);
         pragma Assert (SA.Same (R, SA.One));
      else
         pragma Assert (SA.Same (R, SA.Zero));
      end if;
   end Lemma_Xor_B;

   procedure Lemma_Not_At (N : Not_Rec; X, R : CVG.Value;
                           V : SA.Element_Array)
   is
   begin
      CV.Lemma_Scaled (N.Ng, SA.Neg (SA.One), X, V);
      CV.Lemma_Sum (R, CV.Const (SA.One), N.Ng, V);
      pragma Assert (CV.Is_Const (CV.Const (SA.One)));
      pragma Assert (CV.Const_Of (CV.Const (SA.One)) = SA.One);
      CV.Lemma_Const_Value (CV.Const (SA.One), V);
      pragma Assert
        (SA.Same (CV.EvalV (R, V),
                  SA."+" (SA.One, SA."*" (SA.Neg (SA.One),
                                          CV.EvalV (X, V)))));
      Lemma_Not_B (CV.EvalV (X, V), CV.EvalV (R, V));
   end Lemma_Not_At;

   procedure Lemma_And_At
     (T : CE.Times_Rec; X, Y, R : CVG.Value; Cx : CE.Context;
      V : SA.Element_Array)
   is
   begin
      CE.Lemma_Times_At (T, Cx, V);
      CV.Lemma_EvalV_Cong (T.X, X, V);
      CV.Lemma_EvalV_Cong (T.Y, Y, V);
      CV.Lemma_EvalV_Cong (T.R, R, V);
      pragma Assert
        (SA.Same (CV.EvalV (R, V),
                  SA."*" (CV.EvalV (X, V), CV.EvalV (Y, V))));
      Lemma_And_B (CV.EvalV (X, V), CV.EvalV (Y, V), CV.EvalV (R, V));
   end Lemma_And_At;

   procedure Lemma_Xor_At (X, Y, R : CVG.Value; V : SA.Element_Array) is
   begin
      CV.Lemma_Sum (R, X, Y, V);
      Lemma_Xor_B (CV.EvalV (X, V), CV.EvalV (Y, V), CV.EvalV (R, V));
   end Lemma_Xor_At;

   procedure Lemma_Or_At
     (O : Or_Rec; A, B, R : CVG.Value; Cx : CE.Context;
      V : SA.Element_Array)
   is
   begin
      Lemma_Not_At (O.NA, A, O.VA, V);
      Lemma_Not_At (O.NB, B, O.VB, V);
      Lemma_And_At (O.T, O.VA, O.VB, O.VT, Cx, V);
      Lemma_Not_At (O.NT, O.VT, R, V);
   end Lemma_Or_At;

   procedure Lemma_Ch_At
     (C : Ch_Rec; X, Y, Z, R : CVG.Value; Cx : CE.Context;
      V : SA.Element_Array)
   is
   begin
      Lemma_And_At (C.XY, X, Y, C.VXY, Cx, V);
      Lemma_Not_At (C.NX, X, C.VNX, V);
      Lemma_And_At (C.T, C.VNX, Z, C.VT, Cx, V);
      Lemma_Xor_At (C.VXY, C.VT, R, V);
   end Lemma_Ch_At;

   procedure Lemma_Maj_At
     (M : Maj_Rec; X, Y, Z, R : CVG.Value; Cx : CE.Context;
      V : SA.Element_Array)
   is
   begin
      Lemma_Xor_At (X, Y, M.VP, V);
      Lemma_And_At (M.G, X, Y, M.VG, Cx, V);
      Lemma_And_At (M.T, M.VP, Z, M.VT, Cx, V);
      Lemma_Xor_At (M.VG, M.VT, R, V);
   end Lemma_Maj_At;

   procedure Lemma_A1_At
     (R : A1_Rec; X : CVG.Value; Cx : CE.Context; V : SA.Element_Array)
   is
   begin
      Lemma_Not_At (R.N, X, R.VT, V);
      CE.Lemma_Done_At (R.A, R.VT, Cx, V);
      Lemma_Zero_One;
      pragma Assert (not B_Of (CV.EvalV (R.VT, V)));
   end Lemma_A1_At;

   procedure Lemma_AEq_At
     (R : AEq_Rec; A, B : CVG.Value; Cx : CE.Context;
      V : SA.Element_Array)
   is
      Va : constant SA.Element := CV.EvalV (A, V);
      Vb : constant SA.Element := CV.EvalV (B, V);
   begin
      CV.Lemma_Sum (R.VT, A, B, V);
      CE.Lemma_Done_At (R.A, R.VT, Cx, V);
      pragma Assert (SA.Same (SA."+" (Va, Vb), SA.Zero));
      SA.RL.Lemma_Neg_Unique (Va, Vb);
      --  In characteristic 2, -a is a.
      SA.Lemma_Ops_Def (Va, Va);
      pragma Assert (GF2_128.Neg (Va) = Va);
      Field_GF2_128.Laws.Lemma_Same (GF2_128.Neg (Va), Va);
      pragma Assert (SA.Same (SA.Neg (Va), Va));
   end Lemma_AEq_At;

   procedure Lemma_Imp_At
     (R : Imp_Rec; A, B : CVG.Value; Cx : CE.Context;
      V : SA.Element_Array)
   is
   begin
      Lemma_Not_At (R.NA, A, R.VNA, V);
      Lemma_Or_At (R.O, R.VNA, B, R.VT, Cx, V);
      Lemma_A1_At (R.A1, R.VT, Cx, V);
   end Lemma_Imp_At;

   ---------------------------------
   -- The comparisons, by halves --
   ---------------------------------

   procedure Lemma_Eq_Step
     (Tb : Eq_Table; I0, I1 : Red_Pos; A, B : Bit_Vector; Cx : CE.Context)
   is null;

   procedure Lemma_Lt_Step
     (Tb : Lt_Table; I0, I1 : Red_Pos; A, B : Bit_Vector; Cx : CE.Context)
   is null;

   procedure Lemma_Eq_Hi_Cells
     (Lo, Hi : Eq_Table; I0, Im, I1 : Red_Pos; C : Eq_Cell;
      J0, J1 : Red_Pos; A, B : Bit_Vector; Cx : CE.Context)
   is
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Xor_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Not_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", And_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Eq_Leaf_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Eq_Node_Ok);
   begin
      null;
   end Lemma_Eq_Hi_Cells;

   procedure Lemma_Eq_Node_Cells
     (Lo, Hi : Eq_Table; I0, Im, I1 : Red_Pos; C : Eq_Cell;
      Cx : CE.Context)
   is
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Xor_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Not_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", And_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Eq_Leaf_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Eq_Node_Ok);
   begin
      null;
   end Lemma_Eq_Node_Cells;

   procedure Lemma_Eq_Leaf
     (Tb : Eq_Table; I0 : Red_Pos; C : Eq_Cell; A, B : Bit_Vector;
      Cx : CE.Context)
   is
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Xor_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Not_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", And_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Eq_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Eq_Leaf_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Eq_Node_Ok);
   begin
      Lemma_Eq_Step (Eq_Put (Tb, I0, I0 + 1, C), I0, I0 + 1, A, B, Cx);
   end Lemma_Eq_Leaf;

   procedure Lemma_Eq_Node
     (Lo, Hi : Eq_Table; I0, Im, I1 : Red_Pos; C : Eq_Cell;
      A, B : Bit_Vector; Cx : CE.Context)
   is
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Xor_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Not_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", And_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Eq_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Eq_Leaf_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Eq_Node_Ok);
   begin
      Lemma_Eq_Lo (Lo, Hi, I0, Im, I1, C, I0, Im, A, B, Cx);
      Lemma_Eq_Hi (Lo, Hi, I0, Im, I1, C, Im, I1, A, B, Cx);
      Lemma_Eq_Node_Cells (Lo, Hi, I0, Im, I1, C, Cx);
      Lemma_Eq_Step (Eq_Merge (Lo, Hi, I0, Im, I1, C), I0, I1, A, B, Cx);
   end Lemma_Eq_Node;

   procedure Lemma_Lt_Hi_Cells
     (Lo, Hi : Lt_Table; I0, Im, I1 : Red_Pos; C : Lt_Cell;
      J0, J1 : Red_Pos; A, B : Bit_Vector; Cx : CE.Context)
   is
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Xor_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Not_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", And_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Lt_Leaf_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Lt_Node_Ok);
   begin
      --  A cell at a time: the three cells are large records, and the
      --  provers do not find the three identities at once. Row I1 of
      --  the merge is Hi's with C at column I0, read in two steps; the
      --  columns here are above I0.
      if J1 /= J0 + 1 then
         declare
            M  : constant Lt_Table := Lt_Merge (Lo, Hi, I0, Im, I1, C);
            Jm : constant Red_Pos := Mid (J0, J1);
            S  : constant Lt_Row := Lt_Set (Hi (I1), I0, C);
         begin
            pragma Assert (Jm > Im and then Jm < J1 and then Jm < I1);
            pragma Assert (J0 /= I0 and then Jm /= I0);
            if J1 = I1 then
               pragma Assert
                 (Lt_Node_Ok (M (J1) (J0), M (Jm) (J0), M (J1) (Jm), Cx)
                  = Lt_Node_Ok (S (J0), M (Jm) (J0), M (J1) (Jm), Cx));
               pragma Assert
                 (Lt_Node_Ok (S (J0), M (Jm) (J0), M (J1) (Jm), Cx)
                  = Lt_Node_Ok (Hi (J1) (J0), M (Jm) (J0), M (J1) (Jm),
                                Cx));
               pragma Assert
                 (Lt_Node_Ok (Hi (J1) (J0), M (Jm) (J0), M (J1) (Jm), Cx)
                  = Lt_Node_Ok (Hi (J1) (J0), M (Jm) (J0), S (Jm), Cx));
               pragma Assert
                 (Lt_Node_Ok (Hi (J1) (J0), M (Jm) (J0), S (Jm), Cx)
                  = Lt_Node_Ok (Hi (J1) (J0), M (Jm) (J0), Hi (J1) (Jm),
                                Cx));
            else
               pragma Assert
                 (Lt_Node_Ok (M (J1) (J0), M (Jm) (J0), M (J1) (Jm), Cx)
                  = Lt_Node_Ok (Hi (J1) (J0), M (Jm) (J0), M (J1) (Jm),
                                Cx));
               pragma Assert
                 (Lt_Node_Ok (Hi (J1) (J0), M (Jm) (J0), M (J1) (Jm), Cx)
                  = Lt_Node_Ok (Hi (J1) (J0), M (Jm) (J0), Hi (J1) (Jm),
                                Cx));
            end if;
            pragma Assert
              (Lt_Node_Ok (Hi (J1) (J0), M (Jm) (J0), Hi (J1) (Jm), Cx)
               = Lt_Node_Ok (Hi (J1) (J0), Hi (Jm) (J0), Hi (J1) (Jm),
                             Cx));
         end;
      end if;
   end Lemma_Lt_Hi_Cells;

   procedure Lemma_Lt_Node_Cells
     (Lo, Hi : Lt_Table; I0, Im, I1 : Red_Pos; C : Lt_Cell;
      Cx : CE.Context)
   is
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Xor_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Not_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", And_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Lt_Leaf_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Lt_Node_Ok);
   begin
      --  A cell at a time, as in Lemma_Lt_Hi_Cells.
      pragma Assert
        (Lt_Node_Ok
           (Lt_Merge (Lo, Hi, I0, Im, I1, C) (I1) (I0),
            Lt_Merge (Lo, Hi, I0, Im, I1, C) (Im) (I0),
            Lt_Merge (Lo, Hi, I0, Im, I1, C) (I1) (Im), Cx)
         = Lt_Node_Ok
             (C, Lt_Merge (Lo, Hi, I0, Im, I1, C) (Im) (I0),
              Lt_Merge (Lo, Hi, I0, Im, I1, C) (I1) (Im), Cx));
      pragma Assert
        (Lt_Node_Ok
           (C, Lt_Merge (Lo, Hi, I0, Im, I1, C) (Im) (I0),
            Lt_Merge (Lo, Hi, I0, Im, I1, C) (I1) (Im), Cx)
         = Lt_Node_Ok
             (C, Lo (Im) (I0), Lt_Merge (Lo, Hi, I0, Im, I1, C) (I1) (Im),
              Cx));
      --  Row I1 of the merge is Hi's with C at column I0; Im is not I0.
      pragma Assert (Im /= I0);
      pragma Assert
        (Lt_Node_Ok
           (C, Lo (Im) (I0), Lt_Merge (Lo, Hi, I0, Im, I1, C) (I1) (Im),
            Cx)
         = Lt_Node_Ok
             (C, Lo (Im) (I0), Lt_Set (Hi (I1), I0, C) (Im), Cx));
      pragma Assert
        (Lt_Node_Ok
           (C, Lo (Im) (I0), Lt_Set (Hi (I1), I0, C) (Im), Cx)
         = Lt_Node_Ok (C, Lo (Im) (I0), Hi (I1) (Im), Cx));
   end Lemma_Lt_Node_Cells;

   procedure Lemma_Lt_Leaf
     (Tb : Lt_Table; I0 : Red_Pos; C : Lt_Cell; A, B : Bit_Vector;
      Cx : CE.Context)
   is
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Xor_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Not_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", And_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Lt_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Lt_Leaf_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Lt_Node_Ok);
   begin
      Lemma_Lt_Step (Lt_Put (Tb, I0, I0 + 1, C), I0, I0 + 1, A, B, Cx);
   end Lemma_Lt_Leaf;

   procedure Lemma_Lt_Node
     (Lo, Hi : Lt_Table; I0, Im, I1 : Red_Pos; C : Lt_Cell;
      A, B : Bit_Vector; Cx : CE.Context)
   is
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Xor_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Not_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", And_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Lt_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Lt_Leaf_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Lt_Node_Ok);
   begin
      Lemma_Lt_Lo (Lo, Hi, I0, Im, I1, C, I0, Im, A, B, Cx);
      Lemma_Lt_Hi (Lo, Hi, I0, Im, I1, C, Im, I1, A, B, Cx);
      Lemma_Lt_Node_Cells (Lo, Hi, I0, Im, I1, C, Cx);
      Lemma_Lt_Step (Lt_Merge (Lo, Hi, I0, Im, I1, C), I0, I1, A, B, Cx);
   end Lemma_Lt_Node;

   procedure Lemma_Eq_Lo
     (Lo, Hi : Eq_Table; I0, Im, I1 : Red_Pos; C : Eq_Cell;
      J0, J1 : Red_Pos; A, B : Bit_Vector; Cx : CE.Context)
   is
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Xor_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Not_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", And_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Eq_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Eq_Leaf_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Eq_Node_Ok);
   begin
      if J1 /= J0 + 1 then
         Lemma_Eq_Lo (Lo, Hi, I0, Im, I1, C, J0, Mid (J0, J1), A, B, Cx);
         Lemma_Eq_Lo (Lo, Hi, I0, Im, I1, C, Mid (J0, J1), J1, A, B, Cx);
      end if;
      Lemma_Eq_Step (Lo, J0, J1, A, B, Cx);
      Lemma_Eq_Step (Eq_Merge (Lo, Hi, I0, Im, I1, C), J0, J1, A, B, Cx);
   end Lemma_Eq_Lo;

   procedure Lemma_Eq_Hi
     (Lo, Hi : Eq_Table; I0, Im, I1 : Red_Pos; C : Eq_Cell;
      J0, J1 : Red_Pos; A, B : Bit_Vector; Cx : CE.Context)
   is
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Xor_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Not_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", And_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Eq_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Eq_Leaf_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Eq_Node_Ok);
   begin
      if J1 /= J0 + 1 then
         Lemma_Eq_Hi (Lo, Hi, I0, Im, I1, C, J0, Mid (J0, J1), A, B, Cx);
         Lemma_Eq_Hi (Lo, Hi, I0, Im, I1, C, Mid (J0, J1), J1, A, B, Cx);
      end if;
      Lemma_Eq_Hi_Cells (Lo, Hi, I0, Im, I1, C, J0, J1, A, B, Cx);
      Lemma_Eq_Step (Hi, J0, J1, A, B, Cx);
      Lemma_Eq_Step (Eq_Merge (Lo, Hi, I0, Im, I1, C), J0, J1, A, B, Cx);
   end Lemma_Eq_Hi;

   procedure Lemma_Lt_Lo
     (Lo, Hi : Lt_Table; I0, Im, I1 : Red_Pos; C : Lt_Cell;
      J0, J1 : Red_Pos; A, B : Bit_Vector; Cx : CE.Context)
   is
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Xor_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Not_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", And_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Lt_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Lt_Leaf_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Lt_Node_Ok);
   begin
      if J1 /= J0 + 1 then
         Lemma_Lt_Lo (Lo, Hi, I0, Im, I1, C, J0, Mid (J0, J1), A, B, Cx);
         Lemma_Lt_Lo (Lo, Hi, I0, Im, I1, C, Mid (J0, J1), J1, A, B, Cx);
      end if;
      Lemma_Lt_Step (Lo, J0, J1, A, B, Cx);
      Lemma_Lt_Step (Lt_Merge (Lo, Hi, I0, Im, I1, C), J0, J1, A, B, Cx);
   end Lemma_Lt_Lo;

   procedure Lemma_Lt_Hi
     (Lo, Hi : Lt_Table; I0, Im, I1 : Red_Pos; C : Lt_Cell;
      J0, J1 : Red_Pos; A, B : Bit_Vector; Cx : CE.Context)
   is
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Xor_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Not_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", And_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Lt_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Lt_Leaf_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Lt_Node_Ok);
   begin
      if J1 /= J0 + 1 then
         Lemma_Lt_Hi (Lo, Hi, I0, Im, I1, C, J0, Mid (J0, J1), A, B, Cx);
         Lemma_Lt_Hi (Lo, Hi, I0, Im, I1, C, Mid (J0, J1), J1, A, B, Cx);
      end if;
      Lemma_Lt_Hi_Cells (Lo, Hi, I0, Im, I1, C, J0, J1, A, B, Cx);
      Lemma_Lt_Step (Hi, J0, J1, A, B, Cx);
      Lemma_Lt_Step (Lt_Merge (Lo, Hi, I0, Im, I1, C), J0, J1, A, B, Cx);
   end Lemma_Lt_Hi;

   procedure Lemma_Eq_At
     (Tb : Eq_Table; I0, I1 : Red_Pos; A, B : Bit_Vector; Cx : CE.Context;
      V : SA.Element_Array)
   is
      C : constant Eq_Cell := Tb (I1) (I0);
   begin
      if I1 = I0 + 1 then
         Lemma_Xor_At (A (I0), B (I0), C.VX, V);
         Lemma_Not_At (C.N, C.VX, C.R, V);
         pragma Assert
           (Eq_Of (A, B, I0, I1, V)
            = (B_Of (CV.EvalV (A (I0), V)) = B_Of (CV.EvalV (B (I0), V))));
      else
         declare
            Im : constant Red_Pos := Mid (I0, I1);
         begin
            Lemma_Eq_At (Tb, I0, Im, A, B, Cx, V);
            Lemma_Eq_At (Tb, Im, I1, A, B, Cx, V);
            CV.Lemma_EvalV_Cong (Tb (Im) (I0).R, C.L, V);
            CV.Lemma_EvalV_Cong (Tb (I1) (Im).R, C.H, V);
            Lemma_And_At (C.T, C.L, C.H, C.R, Cx, V);
            pragma Assert
              (Eq_Of (A, B, I0, I1, V)
               = (Eq_Of (A, B, I0, Im, V) and then Eq_Of (A, B, Im, I1, V)));
         end;
      end if;
   end Lemma_Eq_At;

   procedure Lemma_Lt_Split
     (A, B : Bit_Vector; I0, Im, I1 : Red_Pos; V : SA.Element_Array)
   is
   begin
      pragma Assert
        (Eq_Of (A, B, I0, I1, V)
         = (Eq_Of (A, B, I0, Im, V) and then Eq_Of (A, B, Im, I1, V)));

      --  Below in the high half: the two halves do not agree there.
      for K in Im .. I1 - 1 loop
         pragma Loop_Invariant
           (for all J in Im .. K - 1 =>
              (if Lt_At (A, B, J, I1, V) then
                 not Eq_Of (A, B, Im, I1, V)
                 and then Lt_Of (A, B, I0, I1, V)));
         if Lt_At (A, B, K, I1, V) then
            pragma Assert
              (B_Of (CV.EvalV (A (K), V)) /= B_Of (CV.EvalV (B (K), V)));
            pragma Assert (not Eq_Of (A, B, Im, I1, V));
            pragma Assert (Lt_Of (A, B, I0, I1, V));
         end if;
      end loop;

      --  Below in the low half, the high half agreeing.
      for K in I0 .. Im - 1 loop
         pragma Loop_Invariant
           (for all J in I0 .. K - 1 =>
              (if Lt_At (A, B, J, Im, V) and then Eq_Of (A, B, Im, I1, V)
               then Lt_Of (A, B, I0, I1, V)));
         if Lt_At (A, B, K, Im, V) and then Eq_Of (A, B, Im, I1, V) then
            pragma Assert
              (Eq_Of (A, B, K + 1, I1, V)
               = (Eq_Of (A, B, K + 1, Im, V)
                  and then Eq_Of (A, B, Im, I1, V)));
            pragma Assert (Lt_At (A, B, K, I1, V));
            pragma Assert (Lt_Of (A, B, I0, I1, V));
         end if;
      end loop;

      --  Conversely, the witness of the whole range is in one half.
      for K in I0 .. I1 - 1 loop
         pragma Loop_Invariant
           (for all J in I0 .. K - 1 =>
              (if Lt_At (A, B, J, I1, V) then
                 Lt_Of (A, B, Im, I1, V)
                 or else (Eq_Of (A, B, Im, I1, V)
                          and then Lt_Of (A, B, I0, Im, V))));
         if Lt_At (A, B, K, I1, V) then
            if K >= Im then
               pragma Assert (Lt_Of (A, B, Im, I1, V));
            else
               pragma Assert
                 (Eq_Of (A, B, K + 1, I1, V)
                  = (Eq_Of (A, B, K + 1, Im, V)
                     and then Eq_Of (A, B, Im, I1, V)));
               pragma Assert (Lt_At (A, B, K, Im, V));
               pragma Assert (Lt_Of (A, B, I0, Im, V));
            end if;
         end if;
      end loop;
   end Lemma_Lt_Split;

   procedure Lemma_Lt_At
     (Tb : Lt_Table; I0, I1 : Red_Pos; A, B : Bit_Vector; Cx : CE.Context;
      V : SA.Element_Array)
   is
      C : constant Lt_Cell := Tb (I1) (I0);
   begin
      if I1 = I0 + 1 then
         Lemma_Xor_At (A (I0), B (I0), C.VX, V);
         Lemma_Not_At (C.NE, C.VX, C.Eq, V);
         Lemma_Not_At (C.NA, A (I0), C.VNA, V);
         Lemma_And_At (C.TL, C.VNA, B (I0), C.Lt, Cx, V);
         pragma Assert
           (Eq_Of (A, B, I0, I1, V)
            = (B_Of (CV.EvalV (A (I0), V)) = B_Of (CV.EvalV (B (I0), V))));
         pragma Assert (Eq_Of (A, B, I1, I1, V));
         pragma Assert
           (Lt_At (A, B, I0, I1, V)
            = (not B_Of (CV.EvalV (A (I0), V))
               and then B_Of (CV.EvalV (B (I0), V))));
         pragma Assert (Lt_Of (A, B, I0, I1, V) = Lt_At (A, B, I0, I1, V));
      else
         declare
            Im : constant Red_Pos := Mid (I0, I1);
         begin
            Lemma_Lt_At (Tb, I0, Im, A, B, Cx, V);
            Lemma_Lt_At (Tb, Im, I1, A, B, Cx, V);
            CV.Lemma_EvalV_Cong (Tb (Im) (I0).Eq, C.E0, V);
            CV.Lemma_EvalV_Cong (Tb (Im) (I0).Lt, C.L0, V);
            CV.Lemma_EvalV_Cong (Tb (I1) (Im).Eq, C.E1, V);
            CV.Lemma_EvalV_Cong (Tb (I1) (Im).Lt, C.L1, V);
            Lemma_And_At (C.TE, C.E1, C.E0, C.Eq, Cx, V);
            Lemma_And_At (C.TL, C.E1, C.L0, C.VT, Cx, V);
            Lemma_Xor_At (C.L1, C.VT, C.Lt, V);
            Lemma_Lt_Split (A, B, I0, Im, I1, V);
         end;
      end if;
   end Lemma_Lt_At;

   procedure Lemma_Const_Bits
     (B : Bit8; N : Interfaces.Unsigned_64; V : SA.Element_Array)
   is
   begin
      Lemma_Zero_One;
      for I in 0 .. 7 loop
         pragma Loop_Invariant
           (for all J in 0 .. I - 1 =>
              Is_B (CV.EvalV (B (J), V))
              and then B_Of (CV.EvalV (B (J), V)) = Bit_Set (N, J));
         CV.Lemma_EvalV_Cong (B (I), VBit_Of (N, I), V);
         if Bit_Set (N, I) then
            pragma Assert (CV.Is_Const (CV.Const (SA.One)));
            pragma Assert (CV.Const_Of (CV.Const (SA.One)) = SA.One);
            CV.Lemma_Const_Value (CV.Const (SA.One), V);
            pragma Assert (SA.Same (CV.EvalV (B (I), V), SA.One));
         else
            pragma Assert (CV.Const (SA.Zero) = CV.Zero_Value);
            CV.Lemma_Const_Value (CV.Zero_Value, V);
            pragma Assert (SA.Same (CV.EvalV (B (I), V), SA.Zero));
         end if;
      end loop;
   end Lemma_Const_Bits;

   procedure Lemma_Veq_At
     (Q : Veq_Rec; A : Bit8; N : Interfaces.Unsigned_64; R : CVG.Value;
      Cx : CE.Context; V : SA.Element_Array)
   is
   begin
      Lemma_Const_Bits (Q.B, N, V);
      Lemma_Eq_At (Q.Tb, 0, 8, A, Q.B, Cx, V);
      CV.Lemma_EvalV_Cong (Q.Tb (8) (0).R, R, V);
   end Lemma_Veq_At;

   procedure Lemma_Vleq_At
     (Q : Vleq_Rec; A : Bit8; N : Interfaces.Unsigned_64; R : CVG.Value;
      Cx : CE.Context; V : SA.Element_Array)
   is
   begin
      Lemma_Const_Bits (Q.B, N, V);
      Lemma_Lt_At (Q.Tb, 0, 8, Q.B, A, Cx, V);
      CV.Lemma_EvalV_Cong (Q.Tb (8) (0).Lt, Q.VT, V);
      Lemma_Not_At (Q.N, Q.VT, R, V);
      for K in 0 .. 7 loop
         pragma Loop_Invariant
           (for all J in 0 .. K - 1 =>
              Lt_At (Q.B, A, J, 8, V) = Above_At (A, N, J, V));
         pragma Assert
           (Eq_Of (Q.B, A, K + 1, 8, V)
            = (for all I in K + 1 .. 7 =>
                 B_Of (CV.EvalV (A (I), V)) = Bit_Set (N, I)));
         pragma Assert (Lt_At (Q.B, A, K, 8, V) = Above_At (A, N, K, V));
      end loop;
      pragma Assert (Lt_Of (Q.B, A, 0, 8, V) = Above_Of (A, N, V));
   end Lemma_Vleq_At;

   -----------------
   -- The plucker --
   -----------------

   procedure Lemma_Power_Mul (E : GF2_128.Element; A, B : Pow_Index) is
      use Gadgets.Bits;
   begin
      if B = 0 then
         Field_GF2_128.Lemma_Mul_One (Power (E, A));
      else
         Lemma_Power_Mul (E, A, B - 1);
         Field_GF2_128.Lemma_Mul_Assoc (Power (E, A), Power (E, B - 1), E);
         pragma Assert
           (SA.Same (GF2_128.Mul (Power (E, A), Power (E, B)),
                     GF2_128.Mul (Power (E, A + B - 1), E)));
      end if;
   end Lemma_Power_Mul;

   procedure Lemma_Pow_Frame
     (T : Pow_Times; Xi : Pow_Values; J : Pow_Step; Tr : CE.Times_Rec;
      R : CVG.Value; Fresh : Boolean; Cx : CE.Context)
   is
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", And_Ok);
      T1 : constant Pow_Times := Times_Put (T, J, Tr);
      X1 : constant Pow_Values := Values_Put (Xi, J, R);
   begin
      if Pow_Below_Ok (T, Xi, J, Fresh, Cx)
        and then And_Ok (Tr, Xi (J - J / 2), Xi (J / 2), R, Cx)
      then
         --  Product I reads the cells I - I / 2, I / 2 and I, all below J
         --  when I is, and so the same in both; product J is the new one.
         for I in Pow_Step loop
            pragma Loop_Invariant
              (for all I2 in Pow_Step =>
                 (if I2 < I and then I2 <= J
                    and then (Fresh or else (I2 /= 2 and then I2 /= 4))
                  then Pow_Step_Ok (T1, X1, I2, Cx)));
            if I < J and then (Fresh or else (I /= 2 and then I /= 4)) then
               pragma Assert (Pow_Step_Ok (T, Xi, I, Cx));
               pragma Assert
                 (I - I / 2 < J and then I / 2 < J and then I < J);
               pragma Assert
                 (And_Ok (T1 (I), X1 (I - I / 2), X1 (I / 2), X1 (I), Cx));
               pragma Assert (Pow_Step_Ok (T1, X1, I, Cx));
            elsif I = J then
               pragma Assert (J - J / 2 < J and then J / 2 < J);
               pragma Assert
                 (And_Ok (T1 (J), X1 (J - J / 2), X1 (J / 2), X1 (J), Cx));
               pragma Assert (Pow_Step_Ok (T1, X1, I, Cx));
            end if;
         end loop;
      end if;
   end Lemma_Pow_Frame;

   procedure Lemma_Pow_Empty
     (T : Pow_Times; Xi : Pow_Values; Fresh : Boolean; Cx : CE.Context)
   is
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Pow_Step_Ok);
   begin
      null;
   end Lemma_Pow_Empty;

   procedure Lemma_Pow_Skip
     (T : Pow_Times; Xi : Pow_Values; J : Pow_Step; Cx : CE.Context)
   is
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Pow_Step_Ok);
   begin
      null;
   end Lemma_Pow_Skip;

   procedure Lemma_Pow_Step_At
     (T : Pow_Times; Xi : Pow_Values; J : Pow_Step; Cx : CE.Context;
      V : SA.Element_Array)
   is
   begin
      CE.Lemma_Times_At (T (J), Cx, V);
      CV.Lemma_EvalV_Cong (T (J).X, Xi (J - J / 2), V);
      CV.Lemma_EvalV_Cong (T (J).Y, Xi (J / 2), V);
      CV.Lemma_EvalV_Cong (T (J).R, Xi (J), V);
      SA.Lemma_Ops_Def
        (CV.EvalV (Xi (J - J / 2), V), CV.EvalV (Xi (J / 2), V));
   end Lemma_Pow_Step_At;

   procedure Lemma_Powers_At
     (T : Pow_Times; Xi : Pow_Values; X : CVG.Value; Fresh : Boolean;
      Cx : CE.Context; V : SA.Element_Array)
   is
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", And_Ok);
      use Gadgets.Bits;
      E : constant GF2_128.Element := CV.EvalV (X, V);
   begin
      --  x^0 = 1 and x^1 = x.
      pragma Assert (CV.Is_Const (CV.Const (SA.One)));
      pragma Assert (CV.Const_Of (CV.Const (SA.One)) = SA.One);
      CV.Lemma_Const_Value (CV.Const (SA.One), V);
      CV.Lemma_EvalV_Cong (Xi (0), CV.Const (SA.One), V);
      pragma Assert (SA.Same (CV.EvalV (Xi (0), V), Power (E, 0)));
      CV.Lemma_EvalV_Cong (Xi (1), X, V);
      Field_GF2_128.Lemma_Mul_Comm (GF2_128.One, E);
      Field_GF2_128.Lemma_Mul_One (E);
      pragma Assert (SA.Same (CV.EvalV (Xi (1), V), Power (E, 1)));
      --  x^J = x^(J - J / 2) x^(J / 2), one product at a time.
      for J in 2 .. 15 loop
         pragma Loop_Invariant
           (for all I in 0 .. J - 1 =>
              SA.Same (CV.EvalV (Xi (I), V), Power (E, I)));
         if Fresh or else (J /= 2 and then J /= 4) then
            pragma Assert (Pow_Below_Ok (T, Xi, 16, Fresh, Cx));
            pragma Assert (Pow_Step_Ok (T, Xi, J, Cx));
            Lemma_Pow_Step_At (T, Xi, J, Cx, V);
            Lemma_Power_Mul (E, J - J / 2, J / 2);
            pragma Assert
              (SA.Same (CV.EvalV (Xi (J), V),
                        GF2_128.Mul (Power (E, J - J / 2),
                                     Power (E, J / 2))));
         end if;
         pragma Assert (SA.Same (CV.EvalV (Xi (J), V), Power (E, J)));
      end loop;
   end Lemma_Powers_At;

   procedure Lemma_Pluck_Cell_At
     (Sc, Acc, Pr : CVG.Value; C : GF2_128.Element; X : CVG.Value;
      V : SA.Element_Array)
   is
   begin
      CV.Lemma_Scaled (Sc, C, X, V);
      CV.Lemma_Sum (Acc, Pr, Sc, V);
      SA.Lemma_Ops_Def (C, CV.EvalV (X, V));
      SA.Lemma_Ops_Def (CV.EvalV (Pr, V), CV.EvalV (Sc, V));
   end Lemma_Pluck_Cell_At;

   procedure Lemma_Pluck_Term_Of
     (Rw : Pluck_Row; C : Gadgets.Bits.Coefficients; Xi : Pow_Values;
      K : Gadgets.Bits.Pluck_Index; I : Pow_Index)
   is
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Pluck_Cell_Ok);
   begin
      null;
   end Lemma_Pluck_Term_Of;

   procedure Lemma_Row_Frame
     (Rw : Pluck_Row; C : Gadgets.Bits.Coefficients; Xi : Pow_Values;
      K : Gadgets.Bits.Pluck_Index; I : Pow_Index; P, S, A : CVG.Value)
   is
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Pluck_Cell_Ok);
   begin
      null;
   end Lemma_Row_Frame;

   procedure Lemma_Row_Empty
     (Rw : Pluck_Row; C : Gadgets.Bits.Coefficients; Xi : Pow_Values;
      K : Gadgets.Bits.Pluck_Index)
   is
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Pluck_Term_Ok);
   begin
      null;
   end Lemma_Row_Empty;

   procedure Lemma_Row_Full
     (Rw : Pluck_Row; C : Gadgets.Bits.Coefficients; Xi : Pow_Values;
      K : Gadgets.Bits.Pluck_Index)
   is
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Pluck_Cell_Ok);
   begin
      null;
   end Lemma_Row_Full;

   procedure Lemma_Pluck_Row_At
     (Rw : Pluck_Row; C : Gadgets.Bits.Coefficients; Xi : Pow_Values;
      K : Gadgets.Bits.Pluck_Index; E : GF2_128.Element;
      V : SA.Element_Array)
   is
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Pluck_Cell_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Pluck_Row_Ok);
      use Gadgets.Bits;
   begin
      pragma Assert (CV.Const (SA.Zero) = CV.Zero_Value);
      CV.Lemma_Const_Value (CV.Zero_Value, V);
      for I in Pow_Index loop
         pragma Loop_Invariant
           (for all I2 in 0 .. I - 1 =>
              SA.Same (CV.EvalV (Rw.Acc (I2), V),
                       Pluck_Upto (C, K, E, I2 + 1)));
         Lemma_Pluck_Term_Of (Rw, C, Xi, K, I);
         Lemma_Pluck_Cell_At
           (Rw.Sc (I), Rw.Acc (I), Rw.Pr (I), C (K, I), Xi (I), V);
         if I = 0 then
            CV.Lemma_EvalV_Cong (Rw.Pr (I), CV.Const (SA.Zero), V);
         else
            CV.Lemma_EvalV_Cong (Rw.Pr (I), Rw.Acc (I - 1), V);
         end if;
         pragma Assert
           (SA.Same (CV.EvalV (Rw.Pr (I), V), Pluck_Upto (C, K, E, I)));
         pragma Assert
           (SA.Same (CV.EvalV (Rw.Acc (I), V), Pluck_Upto (C, K, E, I + 1)));
      end loop;
   end Lemma_Pluck_Row_At;

   procedure Lemma_Pluck_At
     (Q : Pluck_Rec; C : Gadgets.Bits.Coefficients; Xi : Pow_Values;
      Out_Bits : Bit_Vector; E : GF2_128.Element; V : SA.Element_Array)
   is
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Pluck_Row_Ok);
      use Gadgets.Bits;
   begin
      for K in Pluck_Index loop
         pragma Loop_Invariant
           (for all K2 in 0 .. K - 1 =>
              SA.Same (CV.EvalV (Out_Bits (K2), V), Pluck (C, K2, E)));
         Lemma_Pluck_Row_At (Q (K), C, Xi, K, E, V);
         CV.Lemma_EvalV_Cong (Out_Bits (K), Q (K).Acc (15), V);
      end loop;
   end Lemma_Pluck_At;

   procedure Lemma_Kept_Term (X : CVG.Value) is
   begin
      pragma Assert
        (if X.N = 1 then
           CPG.Valid (X.T (1).M)
           and then not GF2_128."=" (X.T (1).C, GF2_128.Zero));
   end Lemma_Kept_Term;

   procedure Lemma_Pows_Single
     (T : Pow_Times; Xi : Pow_Values; X : CVG.Value; Cx : CE.Context)
   is
   begin
      --  x^2 = x x and x^4 = x^2 x^2, products 2 and 4.
      pragma Assert (Pow_Step_Ok (T, Xi, 2, Cx));
      pragma Assert (Pow_Step_Ok (T, Xi, 4, Cx));
      pragma Assert (Xi (1).N = 1);
      pragma Assert (T (2).X.N = 1 and then T (2).Y.N = 1);
      Lemma_Times_Single (T (2), Cx);
      pragma Assert (Xi (2).N <= 1);
      pragma Assert (T (4).X.N <= 1 and then T (4).Y.N <= 1);
      Lemma_Times_Single (T (4), Cx);
   end Lemma_Pows_Single;

   procedure Lemma_Unpack_Elem_Intro
     (U : Unpack_Elem; El : Elem_Index; G : G1_Rec; Cx : CE.Context)
   is
   begin
      null;
   end Lemma_Unpack_Elem_Intro;

   --------------------------
   -- Lemma_Word_Rec_Intro --
   --------------------------

   procedure Lemma_Word_Rec_Intro
     (R : Word_Rec; El : Word_Start; G : G1_Recs; Cx : CE.Context)
   is
   begin
      null;
   end Lemma_Word_Rec_Intro;

   --------------------------
   -- Lemma_Same_Word_Refl --
   --------------------------

   procedure Lemma_Same_Word_Refl (A : Word) is
   begin
      null;
   end Lemma_Same_Word_Refl;

   ---------------------------
   -- Lemma_Same_Word_Intro --
   ---------------------------

   procedure Lemma_Same_Word_Intro (A, B : Word) is
   begin
      null;
   end Lemma_Same_Word_Intro;

   -----------------------
   -- Lemma_H0_Port_Put --
   -----------------------

   procedure Lemma_H0_Port_Put
     (H : Word_Array; Hw : H0_Recs; Bk : Block_Index; I : State_Word;
      R : Word_Rec)
   is
   begin
      null;
   end Lemma_H0_Port_Put;

   -----------------------
   -- Lemma_Sched_Intro --
   -----------------------

   procedure Lemma_Sched_Intro
     (R  : Sched_Rec; Tw : Trace_Recs; Bk : Block_Index; I : Sched_Index;
      Cx : CE.Context)
   is
   begin
      null;
   end Lemma_Sched_Intro;

   ------------------
   -- Lemma_Sc_Put --
   ------------------

   procedure Lemma_Sc_Put
     (Sc : Sched_Recs; Tw : Trace_Recs; Cx : CE.Context; Bk : Block_Index;
      I  : Sched_Index; R : Sched_Rec)
   is
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Sched_Ok);
   begin
      null;
   end Lemma_Sc_Put;

   ---------------------
   -- Lemma_Sc_Tw_Put --
   ---------------------

   procedure Lemma_Sc_Tw_Put
     (Sc : Sched_Recs; Tw : Trace_Recs; Cx : CE.Context; Bk : Block_Index;
      N  : Natural; K : Trace_Word; R : Word_Rec)
   is
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Sched_Inst);
   begin
      null;
   end Lemma_Sc_Tw_Put;

   --------------------
   -- Lemma_Sc_Start --
   --------------------

   procedure Lemma_Sc_Start (Sc : Sched_Recs; Tw : Trace_Recs; Cx : CE.Context)
   is
   begin
      null;
   end Lemma_Sc_Start;

   -------------------
   -- Lemma_Sc_Next --
   -------------------

   procedure Lemma_Sc_Next
     (Sc : Sched_Recs; Tw : Trace_Recs; Cx : CE.Context; Bk : Block_Index)
   is
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Sched_Inst);
   begin
      null;
   end Lemma_Sc_Next;

   ------------------------
   -- Lemma_S_Ports_Next --
   ------------------------

   --  Equal values are Same_Value: Lemma_Same gives Same from "=" term
   --  by term. A proved fact in SPARK that rests on T6, not a bridge.
   procedure Lemma_Eq_Same_Value (A, B : CVG.Value)
   with Ghost => Proof_Only, Global => null,
        Pre  => A = B,
        Post => CVG.Same_Value (A, B);

   procedure Lemma_Eq_Same_Value (A, B : CVG.Value) is
   begin
      for I in 1 .. A.N loop
         Field_GF2_128.Laws.Lemma_Same (A.T (I).C, B.T (I).C);
         pragma Loop_Invariant
           (for all K in 1 .. I =>
              CPG."=" (A.T (K).M, B.T (K).M)
              and then SA.Same (A.T (K).C, B.T (K).C));
      end loop;
   end Lemma_Eq_Same_Value;

   --  Same_Word across "=" on either side; rests on T6 likewise.
   procedure Lemma_Same_Word_Eq (A, B, C, D : Word)
   with Ghost => Proof_Only, Global => null,
        Pre  => A = B and then Same_Word (B, C) and then C = D,
        Post => Same_Word (A, D);

   procedure Lemma_Same_Word_Eq (A, B, C, D : Word) is
   begin
      for J in Gadgets.Bit_Index loop
         Lemma_Eq_Same_Value (A (J), B (J));
         Lemma_Eq_Same_Value (C (J), D (J));
         CVG.Lemma_Same_Value_Trans (A (J), B (J), C (J));
         CVG.Lemma_Same_Value_Trans (A (J), C (J), D (J));
         pragma Loop_Invariant
           (for all K in 0 .. J => CVG.Same_Value (A (K), D (K)));
      end loop;
   end Lemma_Same_Word_Eq;

   procedure Lemma_S_Ports_Next
     (S  : Word_Array; R : Round_Rec; Tw : Trace_Recs; Hw : H0_Recs;
      Bk : Block_Index; T : Round_Index) is
   begin
      for P in State_Word loop
         if P = 0 then
            Lemma_Same_Word_Eq
              (S (P), R.Oa, Tw (Bk, 49 + 2 * T).W,
               S_Port (Tw, Hw, Bk, T + 1, P));
         elsif P = 4 then
            Lemma_Same_Word_Eq
              (S (P), R.Oe, Tw (Bk, 48 + 2 * T).W,
               S_Port (Tw, Hw, Bk, T + 1, P));
         else
            Lemma_Same_Word_Eq
              (S (P), R.Sv (P - 1), S_Port (Tw, Hw, Bk, T, P - 1),
               S_Port (Tw, Hw, Bk, T + 1, P));
         end if;
         pragma Loop_Invariant
           (for all Q in 0 .. P =>
              Same_Word (S (Q), S_Port (Tw, Hw, Bk, T + 1, Q)));
      end loop;
   end Lemma_S_Ports_Next;

   -----------------------
   -- Lemma_Round_Intro --
   -----------------------

   procedure Lemma_Round_Intro
     (R  : Round_Rec; Tw : Trace_Recs; Hw : H0_Recs; Bk : Block_Index;
      T  : Round_Index; Cx : CE.Context)
   is
   begin
      null;
   end Lemma_Round_Intro;

   ------------------
   -- Lemma_Rd_Put --
   ------------------

   procedure Lemma_Rd_Put
     (Rd : Round_Recs; Tw : Trace_Recs; Hw : H0_Recs; Cx : CE.Context;
      Bk : Block_Index; T : Round_Index; R : Round_Rec)
   is
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Round_Ok);
   begin
      null;
   end Lemma_Rd_Put;

   ---------------------
   -- Lemma_Rd_Tw_Put --
   ---------------------

   procedure Lemma_Rd_Tw_Put
     (Rd : Round_Recs; Tw : Trace_Recs; Hw : H0_Recs; Cx : CE.Context;
      Bk : Block_Index; N : Natural; K : Trace_Word; R : Word_Rec)
   is
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Round_Inst);
   begin
      null;
   end Lemma_Rd_Tw_Put;

   ---------------------
   -- Lemma_Rd_Hw_Put --
   ---------------------

   procedure Lemma_Rd_Hw_Put
     (Rd : Round_Recs; Tw : Trace_Recs; Hw : H0_Recs; Cx : CE.Context;
      Bk : Block_Index; I : State_Word; R : Word_Rec)
   is
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Round_Inst);
   begin
      null;
   end Lemma_Rd_Hw_Put;

   --------------------
   -- Lemma_Rd_Start --
   --------------------

   procedure Lemma_Rd_Start
     (Rd : Round_Recs; Tw : Trace_Recs; Hw : H0_Recs; Cx : CE.Context)
   is
   begin
      null;
   end Lemma_Rd_Start;

   -------------------
   -- Lemma_Rd_Next --
   -------------------

   procedure Lemma_Rd_Next
     (Rd : Round_Recs; Tw : Trace_Recs; Hw : H0_Recs; Cx : CE.Context;
      Bk : Block_Index)
   is
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Round_Inst);
   begin
      null;
   end Lemma_Rd_Next;

   -----------------------
   -- Lemma_Final_Intro --
   -----------------------

   procedure Lemma_Final_Intro
     (R  : Final_Rec; Tw : Trace_Recs; Hw : H0_Recs; Bk : Block_Index;
      I  : State_Word; Cx : CE.Context)
   is
   begin
      null;
   end Lemma_Final_Intro;

   ------------------
   -- Lemma_Fn_Put --
   ------------------

   procedure Lemma_Fn_Put
     (Fn : Final_Recs; Tw : Trace_Recs; Hw : H0_Recs; Cx : CE.Context;
      Bk : Block_Index; I : State_Word; R : Final_Rec)
   is
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Final_Ok);
   begin
      null;
   end Lemma_Fn_Put;

   ---------------------
   -- Lemma_Fn_Tw_Put --
   ---------------------

   procedure Lemma_Fn_Tw_Put
     (Fn : Final_Recs; Tw : Trace_Recs; Hw : H0_Recs; Cx : CE.Context;
      Bk : Block_Index; N : Natural; K : Trace_Word; R : Word_Rec)
   is
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Final_Inst);
   begin
      null;
   end Lemma_Fn_Tw_Put;

   ---------------------
   -- Lemma_Fn_Hw_Put --
   ---------------------

   procedure Lemma_Fn_Hw_Put
     (Fn : Final_Recs; Tw : Trace_Recs; Hw : H0_Recs; Cx : CE.Context;
      Bk : Block_Index; I : State_Word; R : Word_Rec)
   is
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Final_Inst);
   begin
      null;
   end Lemma_Fn_Hw_Put;

   --------------------
   -- Lemma_Fn_Start --
   --------------------

   procedure Lemma_Fn_Start
     (Fn : Final_Recs; Tw : Trace_Recs; Hw : H0_Recs; Cx : CE.Context)
   is
   begin
      null;
   end Lemma_Fn_Start;

   -------------------
   -- Lemma_Fn_Next --
   -------------------

   procedure Lemma_Fn_Next
     (Fn : Final_Recs; Tw : Trace_Recs; Hw : H0_Recs; Cx : CE.Context;
      Bk : Block_Index)
   is
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Final_Inst);
   begin
      null;
   end Lemma_Fn_Next;

   ------------------
   -- Lemma_Tw_Put --
   ------------------

   procedure Lemma_Tw_Put
     (Tw : Trace_Recs; G : G1_Recs; Cx : CE.Context; Bk : Block_Index;
      K  : Trace_Word; R : Word_Rec)
   is
   begin
      null;
   end Lemma_Tw_Put;

   ------------------
   -- Lemma_Hw_Put --
   ------------------

   procedure Lemma_Hw_Put
     (Hw : H0_Recs; G : G1_Recs; Cx : CE.Context; Bk : Block_Index;
      I  : State_Word; R : Word_Rec)
   is
   begin
      null;
   end Lemma_Hw_Put;

   -----------------------
   -- Lemma_Words_Start --
   -----------------------

   procedure Lemma_Words_Start
     (Tw : Trace_Recs; Hw : H0_Recs; G : G1_Recs; Cx : CE.Context)
   is
   begin
      null;
   end Lemma_Words_Start;

   ----------------------
   -- Lemma_Words_Next --
   ----------------------

   procedure Lemma_Words_Next
     (Tw : Trace_Recs; Hw : H0_Recs; G : G1_Recs; Cx : CE.Context;
      Bk : Block_Index)
   is
   begin
      null;
   end Lemma_Words_Next;

   ----------------------
   -- Lemma_Words_Done --
   ----------------------

   procedure Lemma_Words_Done (Sh : Shape_State; Cx : CE.Context) is
   begin
      null;
   end Lemma_Words_Done;

   procedure Lemma_Kept_Open (X2, X4 : CPG.Term; V2, V4 : CVG.Value) is
   begin
      null;
   end Lemma_Kept_Open;

   procedure Lemma_Kept_Link
     (L2, L4 : CVG.Value; X2, X4 : CPG.Term; V2, V4 : CVG.Value)
   is
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Kept_Ok);
   begin
      if CVG.Same_Value (L2, Term_Value (X2))
        and then CVG.Same_Value (L4, Term_Value (X4))
        and then Kept_Ok (X2, X4, V2, V4)
      then
         Lemma_Kept_Open (X2, X4, V2, V4);
         CVG.Lemma_Same_Value_Trans (L2, Term_Value (X2), V2);
         CVG.Lemma_Same_Value_Trans (L4, Term_Value (X4), V4);
      end if;
   end Lemma_Kept_Link;

   procedure Lemma_Unpack_Elem_At
     (U : Unpack_Elem; El : Elem_Index; G : G1_Rec; Cx : CE.Context;
      V : SA.Element_Array)
   is
      C : constant Gadgets.Bits.Coefficients := Gadgets.Bits.Interpolate;
      X : constant GF2_128.Element := CVG.EvalV (Elem_Var (El), V);
   begin
      --  G1 at V: the powers of x, and its four bits.
      Lemma_Powers_At (G.E.T, G.E.Xi, Elem_Var (El), True, Cx, V);
      Lemma_Pluck_At (G.E.Q, C, G.E.Xi, G.Bits, X, V);
      --  The second plucking: x^2 and x^4 are G1's, so all its powers
      --  are the powers of x, and its bits are the same polynomials.
      CVG.Lemma_EvalV_Cong (U.E.Xi (2), G.E.Xi (2), V);
      CVG.Lemma_EvalV_Cong (U.E.Xi (4), G.E.Xi (4), V);
      Lemma_Powers_At (U.E.T, U.E.Xi, Elem_Var (El), False, Cx, V);
      Lemma_Pluck_At (U.E.Q, C, U.E.Xi, U.Bits, X, V);
      --  G1 asserted each of its bits a bit.
      for K in Gadgets.Bits.Pluck_Index loop
         pragma Loop_Invariant
           (for all K2 in 0 .. K - 1 =>
              Gadgets.Is_Bit (Gadgets.Bits.Pluck (C, K2, X)));
         Lemma_Is_Bit_At (G.B (K), Cx, V);
         CVG.Lemma_EvalV_Cong (G.B (K).V, G.Bits (K), V);
         pragma Assert (Gadgets.Is_Bit (Gadgets.Bits.Pluck (C, K, X)));
      end loop;
   end Lemma_Unpack_Elem_At;

   procedure Lemma_Unpack_At
     (U : Unpack_Rec; El : Word_Start; W : Word; G : G1_Recs;
      Cx : CE.Context; V : SA.Element_Array)
   is
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", G1_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Unpack_Elem_Ok);
      C : constant Gadgets.Bits.Coefficients := Gadgets.Bits.Interpolate;
   begin
      pragma Assert (CVG.Model_Fits);
      for I in Gadgets.Bits.Packed_Index loop
         pragma Loop_Invariant
           (for all J in 0 .. 4 * I - 1 =>
              SA.Same (CVG.EvalV (W (J), V),
                       Gadgets.Bits.Unpack (C, Packed_At (El, V)) (J))
              and then Gadgets.Is_Bit (CVG.EvalV (W (J), V)));
         Lemma_Unpack_Elem_At (U (I), El + I, G (El + I), Cx, V);
         for K in Gadgets.Bits.Pluck_Index loop
            pragma Loop_Invariant
              (for all J in 0 .. 4 * I + K - 1 =>
                 SA.Same (CVG.EvalV (W (J), V),
                          Gadgets.Bits.Unpack (C, Packed_At (El, V)) (J))
                 and then Gadgets.Is_Bit (CVG.EvalV (W (J), V)));
            CVG.Lemma_EvalV_Cong (W (4 * I + K), U (I).Bits (K), V);
            pragma Assert ((4 * I + K) mod 4 = K and then (4 * I + K) / 4 = I);
            pragma Assert
              (SA.Same (Packed_At (El, V) (I),
                        CVG.EvalV (Elem_Var (El + I), V)));
         end loop;
      end loop;
   end Lemma_Unpack_At;

   procedure Lemma_G1_Intro (G : G1_Rec; El : Elem_Index; Cx : CE.Context)
   is
   begin
      null;
   end Lemma_G1_Intro;

   procedure Lemma_Kept_Intro (X2, X4 : CPG.Term; V2, V4 : CVG.Value) is
   begin
      null;
   end Lemma_Kept_Intro;

   procedure Lemma_Times_Single (Tr : CE.Times_Rec; Cx : CE.Context) is
   begin
      case Tr.Kind is
         when CE.By_X =>
            pragma Assert (CV.ScaleF (CV.Const_Of (Tr.X), Tr.Y, Tr.Y.N).N
                           <= 1);
         when CE.By_Y =>
            pragma Assert (CV.ScaleF (CV.Const_Of (Tr.Y), Tr.X, Tr.X.N).N
                           <= 1);
         when CE.Product =>
            pragma Assert (Tr.PX.After.N <= 1);
            pragma Assert (Tr.PY.After.N <= 1);
            pragma Assert
              (CV.MulF (Tr.PX.After, Tr.PY.After, Tr.PX.After.N).N <= 1);
            pragma Assert (Tr.PR.Before.N <= 1);
            pragma Assert (Tr.PR.After.N <= 1);
      end case;
   end Lemma_Times_Single;

   ----------------------------------------
   -- as_field_element, by halves, as eq --
   ----------------------------------------

   procedure Lemma_Afe_Step
     (Tb : Afe_Table; I0, I1 : Fac_Pos; A : Bit_Vector; Cx : CE.Context)
   is null;

   procedure Lemma_Afe_Hi_Cells
     (Lo, Hi : Afe_Table; I0, Im, I1 : Fac_Pos; C : Afe_Cell;
      J0, J1 : Fac_Pos; A : Bit_Vector; Cx : CE.Context)
   is
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Xor_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Not_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", And_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Afe_Leaf_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Afe_Node_Ok);
   begin
      --  A cell at a time: the three cells are large records, and the
      --  provers do not find the three identities at once. Row I1 of
      --  the merge is Hi's with C at column I0, read in two steps; the
      --  columns here are above I0.
      if J1 /= J0 + 1 then
         declare
            M  : constant Afe_Table := Afe_Merge (Lo, Hi, I0, Im, I1, C);
            Jm : constant Fac_Pos := Fmid (J0, J1);
            S  : constant Afe_Row := Afe_Set (Hi (I1), I0, C);
         begin
            pragma Assert (Jm > Im and then Jm < J1 and then Jm < I1);
            pragma Assert (J0 /= I0 and then Jm /= I0);
            if J1 = I1 then
               pragma Assert
                 (Afe_Node_Ok (M (J1) (J0), M (Jm) (J0), M (J1) (Jm), Cx)
                  = Afe_Node_Ok (S (J0), M (Jm) (J0), M (J1) (Jm), Cx));
               pragma Assert
                 (Afe_Node_Ok (S (J0), M (Jm) (J0), M (J1) (Jm), Cx)
                  = Afe_Node_Ok (Hi (J1) (J0), M (Jm) (J0), M (J1) (Jm),
                                Cx));
               pragma Assert
                 (Afe_Node_Ok (Hi (J1) (J0), M (Jm) (J0), M (J1) (Jm), Cx)
                  = Afe_Node_Ok (Hi (J1) (J0), M (Jm) (J0), S (Jm), Cx));
               pragma Assert
                 (Afe_Node_Ok (Hi (J1) (J0), M (Jm) (J0), S (Jm), Cx)
                  = Afe_Node_Ok (Hi (J1) (J0), M (Jm) (J0), Hi (J1) (Jm),
                                Cx));
            else
               pragma Assert
                 (Afe_Node_Ok (M (J1) (J0), M (Jm) (J0), M (J1) (Jm), Cx)
                  = Afe_Node_Ok (Hi (J1) (J0), M (Jm) (J0), M (J1) (Jm),
                                Cx));
               pragma Assert
                 (Afe_Node_Ok (Hi (J1) (J0), M (Jm) (J0), M (J1) (Jm), Cx)
                  = Afe_Node_Ok (Hi (J1) (J0), M (Jm) (J0), Hi (J1) (Jm),
                                Cx));
            end if;
            pragma Assert
              (Afe_Node_Ok (Hi (J1) (J0), M (Jm) (J0), Hi (J1) (Jm), Cx)
               = Afe_Node_Ok (Hi (J1) (J0), Hi (Jm) (J0), Hi (J1) (Jm),
                             Cx));
         end;
      end if;
   end Lemma_Afe_Hi_Cells;

   procedure Lemma_Afe_Node_Cells
     (Lo, Hi : Afe_Table; I0, Im, I1 : Fac_Pos; C : Afe_Cell;
      Cx : CE.Context)
   is
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Xor_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Not_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", And_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Afe_Leaf_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Afe_Node_Ok);
   begin
      --  A cell at a time, as in Lemma_Afe_Hi_Cells.
      pragma Assert
        (Afe_Node_Ok
           (Afe_Merge (Lo, Hi, I0, Im, I1, C) (I1) (I0),
            Afe_Merge (Lo, Hi, I0, Im, I1, C) (Im) (I0),
            Afe_Merge (Lo, Hi, I0, Im, I1, C) (I1) (Im), Cx)
         = Afe_Node_Ok
             (C, Afe_Merge (Lo, Hi, I0, Im, I1, C) (Im) (I0),
              Afe_Merge (Lo, Hi, I0, Im, I1, C) (I1) (Im), Cx));
      pragma Assert
        (Afe_Node_Ok
           (C, Afe_Merge (Lo, Hi, I0, Im, I1, C) (Im) (I0),
            Afe_Merge (Lo, Hi, I0, Im, I1, C) (I1) (Im), Cx)
         = Afe_Node_Ok
             (C, Lo (Im) (I0), Afe_Merge (Lo, Hi, I0, Im, I1, C) (I1) (Im),
              Cx));
      --  Row I1 of the merge is Hi's with C at column I0; Im is not I0.
      pragma Assert (Im /= I0);
      pragma Assert
        (Afe_Node_Ok
           (C, Lo (Im) (I0), Afe_Merge (Lo, Hi, I0, Im, I1, C) (I1) (Im),
            Cx)
         = Afe_Node_Ok
             (C, Lo (Im) (I0), Afe_Set (Hi (I1), I0, C) (Im), Cx));
      pragma Assert
        (Afe_Node_Ok
           (C, Lo (Im) (I0), Afe_Set (Hi (I1), I0, C) (Im), Cx)
         = Afe_Node_Ok (C, Lo (Im) (I0), Hi (I1) (Im), Cx));
   end Lemma_Afe_Node_Cells;

   procedure Lemma_Afe_Leaf
     (Tb : Afe_Table; I0 : Fac_Pos; C : Afe_Cell; A : Bit_Vector;
      Cx : CE.Context)
   is
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Xor_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Not_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", And_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Afe_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Afe_Leaf_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Afe_Node_Ok);
   begin
      Lemma_Afe_Step (Afe_Put (Tb, I0, I0 + 1, C), I0, I0 + 1, A, Cx);
   end Lemma_Afe_Leaf;

   procedure Lemma_Afe_Node
     (Lo, Hi : Afe_Table; I0, Im, I1 : Fac_Pos; C : Afe_Cell;
      A : Bit_Vector; Cx : CE.Context)
   is
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Xor_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Not_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", And_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Afe_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Afe_Leaf_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Afe_Node_Ok);
   begin
      Lemma_Afe_Lo (Lo, Hi, I0, Im, I1, C, I0, Im, A, Cx);
      Lemma_Afe_Hi (Lo, Hi, I0, Im, I1, C, Im, I1, A, Cx);
      Lemma_Afe_Node_Cells (Lo, Hi, I0, Im, I1, C, Cx);
      Lemma_Afe_Step (Afe_Merge (Lo, Hi, I0, Im, I1, C), I0, I1, A, Cx);
   end Lemma_Afe_Node;

   procedure Lemma_Afe_Lo
     (Lo, Hi : Afe_Table; I0, Im, I1 : Fac_Pos; C : Afe_Cell;
      J0, J1 : Fac_Pos; A : Bit_Vector; Cx : CE.Context)
   is
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Xor_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Not_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", And_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Afe_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Afe_Leaf_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Afe_Node_Ok);
   begin
      if J1 /= J0 + 1 then
         Lemma_Afe_Lo (Lo, Hi, I0, Im, I1, C, J0, Fmid (J0, J1), A, Cx);
         Lemma_Afe_Lo (Lo, Hi, I0, Im, I1, C, Fmid (J0, J1), J1, A, Cx);
      end if;
      Lemma_Afe_Step (Lo, J0, J1, A, Cx);
      Lemma_Afe_Step (Afe_Merge (Lo, Hi, I0, Im, I1, C), J0, J1, A, Cx);
   end Lemma_Afe_Lo;

   procedure Lemma_Afe_Hi
     (Lo, Hi : Afe_Table; I0, Im, I1 : Fac_Pos; C : Afe_Cell;
      J0, J1 : Fac_Pos; A : Bit_Vector; Cx : CE.Context)
   is
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Xor_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Not_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", And_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Afe_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Afe_Leaf_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Afe_Node_Ok);
   begin
      if J1 /= J0 + 1 then
         Lemma_Afe_Hi (Lo, Hi, I0, Im, I1, C, J0, Fmid (J0, J1), A, Cx);
         Lemma_Afe_Hi (Lo, Hi, I0, Im, I1, C, Fmid (J0, J1), J1, A, Cx);
      end if;
      Lemma_Afe_Hi_Cells (Lo, Hi, I0, Im, I1, C, J0, J1, A, Cx);
      Lemma_Afe_Step (Hi, J0, J1, A, Cx);
      Lemma_Afe_Step (Afe_Merge (Lo, Hi, I0, Im, I1, C), J0, J1, A, Cx);
   end Lemma_Afe_Hi;

   -----------------------------
   -- add (vector), by halves --
   -----------------------------

   procedure Lemma_Add_Step
     (Tb : Add_Table; I0, I1 : Red_Pos; L : Word_Array; Cx : CE.Context)
   is null;

   procedure Lemma_Add_Hi_Cells
     (Lo, Hi : Add_Table; I0, Im, I1 : Red_Pos; C : Add_Cell;
      J0, J1 : Red_Pos; L : Word_Array; Cx : CE.Context)
   is
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Xor_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Not_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", And_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Add_Leaf_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Add_Node_Ok);
   begin
      --  A cell at a time: the three cells are large records, and the
      --  provers do not find the three identities at once. Row I1 of
      --  the merge is Hi's with C at column I0, read in two steps; the
      --  columns here are above I0.
      if J1 /= J0 + 1 then
         declare
            M  : constant Add_Table := Add_Merge (Lo, Hi, I0, Im, I1, C);
            Jm : constant Red_Pos := Mid (J0, J1);
            S  : constant Add_Row := Add_Set (Hi (I1), I0, C);
         begin
            pragma Assert (Jm > Im and then Jm < J1 and then Jm < I1);
            pragma Assert (J0 /= I0 and then Jm /= I0);
            if J1 = I1 then
               pragma Assert
                 (Add_Node_Ok (M (J1) (J0), M (Jm) (J0), M (J1) (Jm), Cx)
                  = Add_Node_Ok (S (J0), M (Jm) (J0), M (J1) (Jm), Cx));
               pragma Assert
                 (Add_Node_Ok (S (J0), M (Jm) (J0), M (J1) (Jm), Cx)
                  = Add_Node_Ok (Hi (J1) (J0), M (Jm) (J0), M (J1) (Jm),
                                Cx));
               pragma Assert
                 (Add_Node_Ok (Hi (J1) (J0), M (Jm) (J0), M (J1) (Jm), Cx)
                  = Add_Node_Ok (Hi (J1) (J0), M (Jm) (J0), S (Jm), Cx));
               pragma Assert
                 (Add_Node_Ok (Hi (J1) (J0), M (Jm) (J0), S (Jm), Cx)
                  = Add_Node_Ok (Hi (J1) (J0), M (Jm) (J0), Hi (J1) (Jm),
                                Cx));
            else
               pragma Assert
                 (Add_Node_Ok (M (J1) (J0), M (Jm) (J0), M (J1) (Jm), Cx)
                  = Add_Node_Ok (Hi (J1) (J0), M (Jm) (J0), M (J1) (Jm),
                                Cx));
               pragma Assert
                 (Add_Node_Ok (Hi (J1) (J0), M (Jm) (J0), M (J1) (Jm), Cx)
                  = Add_Node_Ok (Hi (J1) (J0), M (Jm) (J0), Hi (J1) (Jm),
                                Cx));
            end if;
            pragma Assert
              (Add_Node_Ok (Hi (J1) (J0), M (Jm) (J0), Hi (J1) (Jm), Cx)
               = Add_Node_Ok (Hi (J1) (J0), Hi (Jm) (J0), Hi (J1) (Jm),
                             Cx));
         end;
      end if;
   end Lemma_Add_Hi_Cells;

   --  The three cells of the node at (I0, I1) in the merged table, each
   --  in its own lemma, so that each proof unfolds Add_Merge at one
   --  cell only. A and B stand for the other two cells; Add_Node_Ok is
   --  hidden, so that a cell is replaced as a term.
   procedure Lemma_Node_Top
     (Lo, Hi : Add_Table; I0, Im, I1 : Red_Pos; C, A, B : Add_Cell;
      Cx : CE.Context)
   with Ghost => Proof_Only, Global => null,
        Pre  => CE.Context_Ok (Cx) and then I0 < Im and then Im < I1,
        Post =>
          Add_Node_Ok (Add_Merge (Lo, Hi, I0, Im, I1, C) (I1) (I0), A, B,
                       Cx)
          = Add_Node_Ok (C, A, B, Cx)
          and then CVG.Same_Value
                     (Add_Merge (Lo, Hi, I0, Im, I1, C) (I1) (I0).R,
                      C.R);

   procedure Lemma_Node_Top
     (Lo, Hi : Add_Table; I0, Im, I1 : Red_Pos; C, A, B : Add_Cell;
      Cx : CE.Context)
   is
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Add_Node_Ok);
   begin
      null;
   end Lemma_Node_Top;

   procedure Lemma_Node_Lo
     (Lo, Hi : Add_Table; I0, Im, I1 : Red_Pos; C, A, B : Add_Cell;
      Cx : CE.Context)
   with Ghost => Proof_Only, Global => null,
        Pre  => CE.Context_Ok (Cx) and then I0 < Im and then Im < I1,
        Post =>
          Add_Node_Ok (A, Add_Merge (Lo, Hi, I0, Im, I1, C) (Im) (I0), B,
                       Cx)
          = Add_Node_Ok (A, Lo (Im) (I0), B, Cx);

   procedure Lemma_Node_Lo
     (Lo, Hi : Add_Table; I0, Im, I1 : Red_Pos; C, A, B : Add_Cell;
      Cx : CE.Context)
   is
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Add_Node_Ok);
   begin
      null;
   end Lemma_Node_Lo;

   procedure Lemma_Node_Hi
     (Lo, Hi : Add_Table; I0, Im, I1 : Red_Pos; C, A, B : Add_Cell;
      Cx : CE.Context)
   with Ghost => Proof_Only, Global => null,
        Pre  => CE.Context_Ok (Cx) and then I0 < Im and then Im < I1,
        Post =>
          Add_Node_Ok (A, B, Add_Merge (Lo, Hi, I0, Im, I1, C) (I1) (Im),
                       Cx)
          = Add_Node_Ok (A, B, Hi (I1) (Im), Cx);

   procedure Lemma_Node_Hi
     (Lo, Hi : Add_Table; I0, Im, I1 : Red_Pos; C, A, B : Add_Cell;
      Cx : CE.Context)
   is
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Add_Node_Ok);
      Row : constant Add_Row := Add_Set (Hi (I1), I0, C);
   begin
      --  Row I1 of the merge is Hi's with C at column I0; Im is not I0.
      --  One definition per step: the merge's row, then the row's cell.
      pragma Assert (Im /= I0 and then not (I1 <= Im));
      pragma Assert
        (Add_Node_Ok (A, B, Add_Merge (Lo, Hi, I0, Im, I1, C) (I1) (Im),
                      Cx)
         = Add_Node_Ok (A, B, Row (Im), Cx));
      pragma Assert
        (Add_Node_Ok (A, B, Row (Im), Cx)
         = Add_Node_Ok (A, B, Hi (I1) (Im), Cx));
   end Lemma_Node_Hi;

   procedure Lemma_Add_Node_Cells
     (Lo, Hi : Add_Table; I0, Im, I1 : Red_Pos; C : Add_Cell;
      Cx : CE.Context)
   is
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Xor_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Not_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", And_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Add_Leaf_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Add_Node_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Add_Merge);
      M10 : constant Add_Cell := Add_Merge (Lo, Hi, I0, Im, I1, C) (I1) (I0);
      M0  : constant Add_Cell := Add_Merge (Lo, Hi, I0, Im, I1, C) (Im) (I0);
      M1  : constant Add_Cell := Add_Merge (Lo, Hi, I0, Im, I1, C) (I1) (Im);
   begin
      --  A cell at a time, each from its lemma.
      Lemma_Node_Top (Lo, Hi, I0, Im, I1, C, M0, M1, Cx);
      Lemma_Node_Lo (Lo, Hi, I0, Im, I1, C, C, M1, Cx);
      Lemma_Node_Hi (Lo, Hi, I0, Im, I1, C, C, Lo (Im) (I0), Cx);
      pragma Assert
        (Add_Node_Ok (M10, M0, M1, Cx) = Add_Node_Ok (C, M0, M1, Cx));
      pragma Assert
        (Add_Node_Ok (C, M0, M1, Cx) = Add_Node_Ok (C, Lo (Im) (I0), M1, Cx));
      pragma Assert
        (Add_Node_Ok (C, Lo (Im) (I0), M1, Cx)
         = Add_Node_Ok (C, Lo (Im) (I0), Hi (I1) (Im), Cx));
   end Lemma_Add_Node_Cells;

   procedure Lemma_Add_Leaf
     (Tb : Add_Table; I0 : Red_Pos; C : Add_Cell; L : Word_Array;
      Cx : CE.Context)
   is
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Xor_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Not_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", And_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Add_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Add_Leaf_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Add_Node_Ok);
   begin
      Lemma_Add_Step (Add_Put (Tb, I0, I0 + 1, C), I0, I0 + 1, L, Cx);
   end Lemma_Add_Leaf;

   procedure Lemma_Add_Node
     (Lo, Hi : Add_Table; I0, Im, I1 : Red_Pos; C : Add_Cell;
      L : Word_Array; Cx : CE.Context)
   is
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Xor_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Not_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", And_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Add_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Add_Leaf_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Add_Node_Ok);
   begin
      Lemma_Add_Lo (Lo, Hi, I0, Im, I1, C, I0, Im, L, Cx);
      Lemma_Add_Hi (Lo, Hi, I0, Im, I1, C, Im, I1, L, Cx);
      Lemma_Add_Node_Cells (Lo, Hi, I0, Im, I1, C, Cx);
      Lemma_Add_Step (Add_Merge (Lo, Hi, I0, Im, I1, C), I0, I1, L, Cx);
   end Lemma_Add_Node;

   procedure Lemma_Add_Lo
     (Lo, Hi : Add_Table; I0, Im, I1 : Red_Pos; C : Add_Cell;
      J0, J1 : Red_Pos; L : Word_Array; Cx : CE.Context)
   is
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Xor_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Not_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", And_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Add_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Add_Leaf_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Add_Node_Ok);
   begin
      if J1 /= J0 + 1 then
         Lemma_Add_Lo (Lo, Hi, I0, Im, I1, C, J0, Mid (J0, J1), L, Cx);
         Lemma_Add_Lo (Lo, Hi, I0, Im, I1, C, Mid (J0, J1), J1, L, Cx);
      end if;
      --  A cell at a time: a cell of add holds a whole table of
      --  as_field_element. The rows up to Im are those of Lo.
      declare
         M : constant Add_Table := Add_Merge (Lo, Hi, I0, Im, I1, C);
      begin
         pragma Assert (M (J1) = Lo (J1));
         pragma Assert (M (J1) (J0) = Lo (J1) (J0));
         if J1 /= J0 + 1 then
            pragma Assert (M (Mid (J0, J1)) = Lo (Mid (J0, J1)));
            pragma Assert (M (Mid (J0, J1)) (J0) = Lo (Mid (J0, J1)) (J0));
            pragma Assert (M (J1) (Mid (J0, J1)) = Lo (J1) (Mid (J0, J1)));
         end if;
      end;
      Lemma_Add_Step (Lo, J0, J1, L, Cx);
      Lemma_Add_Step (Add_Merge (Lo, Hi, I0, Im, I1, C), J0, J1, L, Cx);
   end Lemma_Add_Lo;

   procedure Lemma_Add_Hi
     (Lo, Hi : Add_Table; I0, Im, I1 : Red_Pos; C : Add_Cell;
      J0, J1 : Red_Pos; L : Word_Array; Cx : CE.Context)
   is
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Xor_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Not_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", And_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Add_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Add_Leaf_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Add_Node_Ok);
   begin
      if J1 /= J0 + 1 then
         Lemma_Add_Hi (Lo, Hi, I0, Im, I1, C, J0, Mid (J0, J1), L, Cx);
         Lemma_Add_Hi (Lo, Hi, I0, Im, I1, C, Mid (J0, J1), J1, L, Cx);
      end if;
      Lemma_Add_Hi_Cells (Lo, Hi, I0, Im, I1, C, J0, J1, L, Cx);
      Lemma_Add_Step (Hi, J0, J1, L, Cx);
      Lemma_Add_Step (Add_Merge (Lo, Hi, I0, Im, I1, C), J0, J1, L, Cx);
   end Lemma_Add_Hi;

   --------------------------------------------
   -- The factors of assert_eqmod, by halves --
   --------------------------------------------

   procedure Lemma_Eqm_Step
     (Tb : Eqm_Table; I0, I1 : Red_Pos; B, AA : CVG.Value; Cx : CE.Context)
   is null;

   procedure Lemma_Eqm_Hi_Cells
     (Lo, Hi : Eqm_Table; I0, Im, I1 : Red_Pos; C : Eqm_Cell;
      J0, J1 : Red_Pos; B, AA : CVG.Value; Cx : CE.Context)
   is
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Xor_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Not_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", And_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Eqm_Leaf_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Eqm_Node_Ok);
   begin
      --  A cell at a time: the three cells are large records, and the
      --  provers do not find the three identities at once. Row I1 of
      --  the merge is Hi's with C at column I0, read in two steps; the
      --  columns here are above I0.
      if J1 /= J0 + 1 then
         declare
            M  : constant Eqm_Table := Eqm_Merge (Lo, Hi, I0, Im, I1, C);
            Jm : constant Red_Pos := Mid (J0, J1);
            S  : constant Eqm_Row := Eqm_Set (Hi (I1), I0, C);
         begin
            pragma Assert (Jm > Im and then Jm < J1 and then Jm < I1);
            pragma Assert (J0 /= I0 and then Jm /= I0);
            if J1 = I1 then
               pragma Assert
                 (Eqm_Node_Ok (M (J1) (J0), M (Jm) (J0), M (J1) (Jm), Cx)
                  = Eqm_Node_Ok (S (J0), M (Jm) (J0), M (J1) (Jm), Cx));
               pragma Assert
                 (Eqm_Node_Ok (S (J0), M (Jm) (J0), M (J1) (Jm), Cx)
                  = Eqm_Node_Ok (Hi (J1) (J0), M (Jm) (J0), M (J1) (Jm),
                                Cx));
               pragma Assert
                 (Eqm_Node_Ok (Hi (J1) (J0), M (Jm) (J0), M (J1) (Jm), Cx)
                  = Eqm_Node_Ok (Hi (J1) (J0), M (Jm) (J0), S (Jm), Cx));
               pragma Assert
                 (Eqm_Node_Ok (Hi (J1) (J0), M (Jm) (J0), S (Jm), Cx)
                  = Eqm_Node_Ok (Hi (J1) (J0), M (Jm) (J0), Hi (J1) (Jm),
                                Cx));
            else
               pragma Assert
                 (Eqm_Node_Ok (M (J1) (J0), M (Jm) (J0), M (J1) (Jm), Cx)
                  = Eqm_Node_Ok (Hi (J1) (J0), M (Jm) (J0), M (J1) (Jm),
                                Cx));
               pragma Assert
                 (Eqm_Node_Ok (Hi (J1) (J0), M (Jm) (J0), M (J1) (Jm), Cx)
                  = Eqm_Node_Ok (Hi (J1) (J0), M (Jm) (J0), Hi (J1) (Jm),
                                Cx));
            end if;
            pragma Assert
              (Eqm_Node_Ok (Hi (J1) (J0), M (Jm) (J0), Hi (J1) (Jm), Cx)
               = Eqm_Node_Ok (Hi (J1) (J0), Hi (Jm) (J0), Hi (J1) (Jm),
                             Cx));
         end;
      end if;
   end Lemma_Eqm_Hi_Cells;

   procedure Lemma_Eqm_Node_Cells
     (Lo, Hi : Eqm_Table; I0, Im, I1 : Red_Pos; C : Eqm_Cell;
      Cx : CE.Context)
   is
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Xor_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Not_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", And_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Eqm_Leaf_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Eqm_Node_Ok);
   begin
      --  A cell at a time, as in Lemma_Eqm_Hi_Cells.
      pragma Assert
        (Eqm_Node_Ok
           (Eqm_Merge (Lo, Hi, I0, Im, I1, C) (I1) (I0),
            Eqm_Merge (Lo, Hi, I0, Im, I1, C) (Im) (I0),
            Eqm_Merge (Lo, Hi, I0, Im, I1, C) (I1) (Im), Cx)
         = Eqm_Node_Ok
             (C, Eqm_Merge (Lo, Hi, I0, Im, I1, C) (Im) (I0),
              Eqm_Merge (Lo, Hi, I0, Im, I1, C) (I1) (Im), Cx));
      pragma Assert
        (Eqm_Node_Ok
           (C, Eqm_Merge (Lo, Hi, I0, Im, I1, C) (Im) (I0),
            Eqm_Merge (Lo, Hi, I0, Im, I1, C) (I1) (Im), Cx)
         = Eqm_Node_Ok
             (C, Lo (Im) (I0), Eqm_Merge (Lo, Hi, I0, Im, I1, C) (I1) (Im),
              Cx));
      --  Row I1 of the merge is Hi's with C at column I0; Im is not I0.
      pragma Assert (Im /= I0);
      pragma Assert
        (Eqm_Node_Ok
           (C, Lo (Im) (I0), Eqm_Merge (Lo, Hi, I0, Im, I1, C) (I1) (Im),
            Cx)
         = Eqm_Node_Ok
             (C, Lo (Im) (I0), Eqm_Set (Hi (I1), I0, C) (Im), Cx));
      pragma Assert
        (Eqm_Node_Ok
           (C, Lo (Im) (I0), Eqm_Set (Hi (I1), I0, C) (Im), Cx)
         = Eqm_Node_Ok (C, Lo (Im) (I0), Hi (I1) (Im), Cx));
   end Lemma_Eqm_Node_Cells;

   procedure Lemma_Eqm_Leaf
     (Tb : Eqm_Table; I0 : Red_Pos; C : Eqm_Cell; B, AA : CVG.Value;
      Cx : CE.Context)
   is
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Xor_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Not_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", And_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Eqm_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Eqm_Leaf_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Eqm_Node_Ok);
   begin
      Lemma_Eqm_Step (Eqm_Put (Tb, I0, I0 + 1, C), I0, I0 + 1, B, AA, Cx);
   end Lemma_Eqm_Leaf;

   procedure Lemma_Eqm_Node
     (Lo, Hi : Eqm_Table; I0, Im, I1 : Red_Pos; C : Eqm_Cell;
      B, AA : CVG.Value; Cx : CE.Context)
   is
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Xor_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Not_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", And_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Eqm_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Eqm_Leaf_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Eqm_Node_Ok);
   begin
      Lemma_Eqm_Lo (Lo, Hi, I0, Im, I1, C, I0, Im, B, AA, Cx);
      Lemma_Eqm_Hi (Lo, Hi, I0, Im, I1, C, Im, I1, B, AA, Cx);
      Lemma_Eqm_Node_Cells (Lo, Hi, I0, Im, I1, C, Cx);
      Lemma_Eqm_Step (Eqm_Merge (Lo, Hi, I0, Im, I1, C), I0, I1, B, AA, Cx);
   end Lemma_Eqm_Node;

   procedure Lemma_Eqm_Lo
     (Lo, Hi : Eqm_Table; I0, Im, I1 : Red_Pos; C : Eqm_Cell;
      J0, J1 : Red_Pos; B, AA : CVG.Value; Cx : CE.Context)
   is
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Xor_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Not_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", And_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Eqm_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Eqm_Leaf_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Eqm_Node_Ok);
   begin
      if J1 /= J0 + 1 then
         Lemma_Eqm_Lo (Lo, Hi, I0, Im, I1, C, J0, Mid (J0, J1), B, AA, Cx);
         Lemma_Eqm_Lo (Lo, Hi, I0, Im, I1, C, Mid (J0, J1), J1, B, AA, Cx);
      end if;
      Lemma_Eqm_Step (Lo, J0, J1, B, AA, Cx);
      Lemma_Eqm_Step (Eqm_Merge (Lo, Hi, I0, Im, I1, C), J0, J1, B, AA, Cx);
   end Lemma_Eqm_Lo;

   procedure Lemma_Eqm_Hi
     (Lo, Hi : Eqm_Table; I0, Im, I1 : Red_Pos; C : Eqm_Cell;
      J0, J1 : Red_Pos; B, AA : CVG.Value; Cx : CE.Context)
   is
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Xor_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Not_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", And_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Eqm_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Eqm_Leaf_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Eqm_Node_Ok);
   begin
      if J1 /= J0 + 1 then
         Lemma_Eqm_Hi (Lo, Hi, I0, Im, I1, C, J0, Mid (J0, J1), B, AA, Cx);
         Lemma_Eqm_Hi (Lo, Hi, I0, Im, I1, C, Mid (J0, J1), J1, B, AA, Cx);
      end if;
      Lemma_Eqm_Hi_Cells (Lo, Hi, I0, Im, I1, C, J0, J1, B, AA, Cx);
      Lemma_Eqm_Step (Hi, J0, J1, B, AA, Cx);
      Lemma_Eqm_Step (Eqm_Merge (Lo, Hi, I0, Im, I1, C), J0, J1, B, AA, Cx);
   end Lemma_Eqm_Hi;

   -------------------------------------
   -- Products by halves and in a row --
   -------------------------------------

   procedure Lemma_Row_Split (F : Factor_Array; I0, Im, I1 : Fac_Pos) is
   begin
      if I1 = Im then
         Field_GF2_128.Lemma_Mul_One (Row_Prod (F, I0, Im));
      else
         Lemma_Row_Split (F, I0, Im, I1 - 1);
         Field_GF2_128.Lemma_Mul_Assoc
           (Row_Prod (F, I0, Im), Row_Prod (F, Im, I1 - 1), F (I1 - 1));
         pragma Assert
           (SA.Same (Row_Prod (F, I0, I1),
                     GF2_128.Mul (GF2_128.Mul (Row_Prod (F, I0, Im),
                                               Row_Prod (F, Im, I1 - 1)),
                                  F (I1 - 1))));
      end if;
   end Lemma_Row_Split;

   procedure Lemma_Tree_Row (F : Factor_Array; I0, I1 : Fac_Pos) is
      Im : Fac_Pos;
   begin
      if I1 <= I0 then
         null;
      elsif I1 = I0 + 1 then
         Field_GF2_128.Lemma_Mul_Comm (GF2_128.One, F (I0));
         Field_GF2_128.Lemma_Mul_One (F (I0));
         pragma Assert
           (SA.Same (Row_Prod (F, I0, I1), GF2_128.Mul (GF2_128.One, F (I0))));
      else
         Im := I0 + (I1 - I0) / 2;
         Lemma_Tree_Row (F, I0, Im);
         Lemma_Tree_Row (F, Im, I1);
         Lemma_Row_Split (F, I0, Im, I1);
      end if;
   end Lemma_Tree_Row;

   procedure Lemma_Afe_Leaf_At
     (C : Afe_Cell; I : Fac_Pos; B : CVG.Value; V : SA.Element_Array)
   is
      use GF2_128;
      Bv  : constant Element := CV.EvalV (B, V);
      A2  : constant Element := Gadgets.Words.Alpha_2 (I);
      Ngv : constant Element := CV.EvalV (C.Ng, V);
   begin
      --  The record's values: Cif = A2 b, Ng = -1 b, Ciff = 1 + Ng,
      --  R = Cif + Ciff.
      CV.Lemma_Scaled (C.Cif, A2, B, V);
      CV.Lemma_Scaled (C.Ng, SA.Neg (SA.One), B, V);
      pragma Assert (CV.Is_Const (CV.Const (SA.One)));
      pragma Assert (CV.Const_Of (CV.Const (SA.One)) = SA.One);
      CV.Lemma_Const_Value (CV.Const (SA.One), V);
      CV.Lemma_Sum (C.Ciff, CV.Const (SA.One), C.Ng, V);
      CV.Lemma_Sum (C.R, C.Cif, C.Ciff, V);
      --  -1 is 1 in characteristic 2, so Ng = b.
      Lemma_Zero_One;
      SA.RL.Lemma_Neg_Unique (SA.One, SA.One);
      pragma Assert (SA.Same (SA.Neg (SA.One), SA.One));
      SA.Lemma_Mul_Comm (SA.One, Bv);
      SA.Lemma_Mul_One (Bv);
      pragma Assert (SA.Same (Ngv, Bv));
      --  In the field's operations: R = A2 b + (1 + b).
      SA.Lemma_Ops_Def (A2, Bv);
      SA.Lemma_Ops_Def (SA.One, Bv);
      SA.Lemma_Ops_Def (Mul (A2, Bv), Add (One, Bv));
      pragma Assert
        (SA.Same (CV.EvalV (C.R, V), Add (Mul (A2, Bv), Add (One, Bv))));
      --  Factor = 1 + b (A2 + 1) = 1 + (b A2 + b).
      Field_GF2_128.Lemma_Mul_Distrib (Bv, A2, One);
      Field_GF2_128.Lemma_Mul_One (Bv);
      Field_GF2_128.Lemma_Mul_Comm (Bv, A2);
      pragma Assert
        (SA.Same (Gadgets.Words.Factor (I, Bv),
                  Add (One, Add (Mul (A2, Bv), Bv))));
      --  A2 b + (1 + b) = 1 + (A2 b + b).
      Field_GF2_128.Lemma_Add_Comm (One, Bv);
      Field_GF2_128.Lemma_Add_Assoc (Mul (A2, Bv), Bv, One);
      Field_GF2_128.Lemma_Add_Comm (Add (Mul (A2, Bv), Bv), One);
   end Lemma_Afe_Leaf_At;

   procedure Lemma_Afe_At
     (Tb : Afe_Table; I0, I1 : Fac_Pos; A : Bit_Vector; Cx : CE.Context;
      V : SA.Element_Array)
   is
      F  : constant Factor_Array := Factors_Of (Word_At (A, V));
      C  : constant Afe_Cell := Tb (I1) (I0);
      Im : Fac_Pos;
   begin
      Lemma_Afe_Step (Tb, I0, I1, A, Cx);
      if I1 = I0 + 1 then
         Lemma_Afe_Leaf_At (C, I0, A (I0), V);
         pragma Assert (SA.Same (CV.EvalV (C.R, V), F (I0)));
      else
         Im := Fmid (I0, I1);
         Lemma_Afe_At (Tb, I0, Im, A, Cx, V);
         Lemma_Afe_At (Tb, Im, I1, A, Cx, V);
         CV.Lemma_EvalV_Cong (Tb (Im) (I0).R, C.L, V);
         CV.Lemma_EvalV_Cong (Tb (I1) (Im).R, C.H, V);
         CE.Lemma_Times_At (C.T, Cx, V);
         CV.Lemma_EvalV_Cong (C.T.X, C.L, V);
         CV.Lemma_EvalV_Cong (C.T.Y, C.H, V);
         CV.Lemma_EvalV_Cong (C.T.R, C.R, V);
         SA.Lemma_Ops_Def (Tree_Prod (F, I0, Im), Tree_Prod (F, Im, I1));
         pragma Assert
           (SA.Same (CV.EvalV (C.R, V),
                     GF2_128.Mul (Tree_Prod (F, I0, Im),
                                  Tree_Prod (F, Im, I1))));
      end if;
   end Lemma_Afe_At;

   procedure Lemma_Encode_Row (Wb : Gadgets.Word_Bits; N : Gadgets.Bit_Count)
   is
   begin
      if N > 0 then
         Lemma_Encode_Row (Wb, N - 1);
         pragma Assert
           (Factors_Of (Wb) (N - 1)
            = Gadgets.Words.Factor (N - 1, Wb (N - 1)));
      end if;
   end Lemma_Encode_Row;

   procedure Lemma_Afe_Word
     (Tb : Afe_Table; A : Bit_Vector; Cx : CE.Context; V : SA.Element_Array)
   is
   begin
      Lemma_Afe_At (Tb, 0, 32, A, Cx, V);
      Lemma_Tree_Row (Factors_Of (Word_At (A, V)), 0, 32);
      Lemma_Encode_Row (Word_At (A, V), 32);
   end Lemma_Afe_Word;

   procedure Lemma_Add_At
     (Tb : Add_Table; I0, I1 : Red_Pos; L : Word_Array; Cx : CE.Context;
      V : SA.Element_Array)
   is
      F : constant Factor_Array := Encodes_Of (L, V);
      C : constant Add_Cell := Tb (I1) (I0);
   begin
      Lemma_Add_Step (Tb, I0, I1, L, Cx);
      if I1 = I0 + 1 then
         Lemma_Afe_Word (C.Afe, L (I0), Cx, V);
         CV.Lemma_EvalV_Cong (C.Afe (32) (0).R, C.R, V);
         pragma Assert (SA.Same (CV.EvalV (C.R, V), F (I0)));
      else
         declare
            Im : constant Red_Pos := Mid (I0, I1);
         begin
            Lemma_Add_At (Tb, I0, Im, L, Cx, V);
            Lemma_Add_At (Tb, Im, I1, L, Cx, V);
            CV.Lemma_EvalV_Cong (Tb (Im) (I0).R, C.L, V);
            CV.Lemma_EvalV_Cong (Tb (I1) (Im).R, C.H, V);
            CE.Lemma_Times_At (C.T, Cx, V);
            CV.Lemma_EvalV_Cong (C.T.X, C.L, V);
            CV.Lemma_EvalV_Cong (C.T.Y, C.H, V);
            CV.Lemma_EvalV_Cong (C.T.R, C.R, V);
            SA.Lemma_Ops_Def (Tree_Prod (F, I0, Im), Tree_Prod (F, Im, I1));
            pragma Assert
              (SA.Same (CV.EvalV (C.R, V),
                        GF2_128.Mul (Tree_Prod (F, I0, Im),
                                     Tree_Prod (F, Im, I1))));
         end;
      end if;
   end Lemma_Add_At;

   procedure Lemma_Product_Row
     (L : Word_Array; V : SA.Element_Array; N : Gadgets.Words.Term_Upto)
   is
   begin
      if N > 0 then
         Lemma_Product_Row (L, V, N - 1);
         pragma Assert
           (Encodes_Of (L, V) (N - 1)
            = Gadgets.Words.Encode (List_At (L, V) (N - 1)));
      end if;
   end Lemma_Product_Row;

   procedure Lemma_Eqm_Leaf_At
     (C : Eqm_Cell; I : Red_Pos; B, AA : CVG.Value; V : SA.Element_Array)
   is
      use GF2_128;
      Bv : constant Element := CV.EvalV (B, V);
      Av : constant Element := CV.EvalV (AA, V);
      P  : constant Element := Gadgets.Words.Shift (I);
      Tv : constant Element := CV.EvalV (C.T, V);
   begin
      --  The record's values: T = p aa, Ng = -1 T, R = b + Ng.
      CV.Lemma_Scaled (C.T, P, AA, V);
      CV.Lemma_Scaled (C.Ng, SA.Neg (SA.One), C.T, V);
      CV.Lemma_Sum (C.R, B, C.Ng, V);
      --  -1 is 1 in characteristic 2, so Ng = T.
      Lemma_Zero_One;
      SA.RL.Lemma_Neg_Unique (SA.One, SA.One);
      pragma Assert (SA.Same (SA.Neg (SA.One), SA.One));
      SA.Lemma_Mul_Comm (SA.One, Tv);
      SA.Lemma_Mul_One (Tv);
      pragma Assert (SA.Same (CV.EvalV (C.Ng, V), Tv));
      SA.Lemma_Ops_Def (P, Av);
      SA.Lemma_Ops_Def (Bv, Tv);
      pragma Assert (SA.Same (CV.EvalV (C.R, V), Add (Bv, Mul (P, Av))));
   end Lemma_Eqm_Leaf_At;

   procedure Lemma_Eqm_At
     (Tb : Eqm_Table; I0, I1 : Red_Pos; B, AA : CVG.Value;
      Cx : CE.Context; V : SA.Element_Array)
   is
      F : constant Factor_Array :=
        Diffs_Of (CV.EvalV (B, V), CV.EvalV (AA, V));
      C : constant Eqm_Cell := Tb (I1) (I0);
   begin
      Lemma_Eqm_Step (Tb, I0, I1, B, AA, Cx);
      if I1 = I0 + 1 then
         Lemma_Eqm_Leaf_At (C, I0, B, AA, V);
      else
         declare
            Im : constant Red_Pos := Mid (I0, I1);
         begin
            Lemma_Eqm_At (Tb, I0, Im, B, AA, Cx, V);
            Lemma_Eqm_At (Tb, Im, I1, B, AA, Cx, V);
            CV.Lemma_EvalV_Cong (Tb (Im) (I0).R, C.L, V);
            CV.Lemma_EvalV_Cong (Tb (I1) (Im).R, C.H, V);
            CE.Lemma_Times_At (C.P, Cx, V);
            CV.Lemma_EvalV_Cong (C.P.X, C.L, V);
            CV.Lemma_EvalV_Cong (C.P.Y, C.H, V);
            CV.Lemma_EvalV_Cong (C.P.R, C.R, V);
            SA.Lemma_Ops_Def (Tree_Prod (F, I0, Im), Tree_Prod (F, Im, I1));
            pragma Assert
              (SA.Same (CV.EvalV (C.R, V),
                        GF2_128.Mul (Tree_Prod (F, I0, Im),
                                     Tree_Prod (F, Im, I1))));
         end;
      end if;
   end Lemma_Eqm_At;

   procedure Lemma_Diffs_Row
     (Bv, Av : GF2_128.Element; Ls : Gadgets.Words.Word_List;
      K : Gadgets.Words.Term_Count; A : Gadgets.Word_Bits;
      N : Gadgets.Words.Term_Upto)
   is
   begin
      if N > 0 then
         Lemma_Diffs_Row (Bv, Av, Ls, K, A, N - 1);
         pragma Assert
           (SA.Same (Diffs_Of (Bv, Av) (N - 1),
                     Gadgets.Words.Difference (Ls, K, A, N - 1)));
      end if;
   end Lemma_Diffs_Row;

   procedure Lemma_Eqmod_Grouping
     (Q : Eqmod_Rec; A : Word; B : CVG.Value; N : Gadgets.Words.Term_Count;
      Ls : Gadgets.Words.Word_List; Cx : CE.Context; V : SA.Element_Array)
   is
      Bv : GF2_128.Element;
      Av : GF2_128.Element;
   begin
      CE.Lemma_Done_At (Q.Ad, Q.Prod, Cx, V);
      Bv := CV.EvalV (B, V);
      --  aa is the element of A.
      Lemma_Afe_Word (Q.Afe, A, Cx, V);
      CV.Lemma_EvalV_Cong (Q.Afe (32) (0).R, Q.AA, V);
      Av := CV.EvalV (Q.AA, V);
      pragma Assert (SA.Same (Av, Gadgets.Words.Encode (Word_At (A, V))));
      --  The factors by halves are the factors in a row, the model's.
      Lemma_Eqm_At (Q.Eqm, 0, N, B, Q.AA, Cx, V);
      CV.Lemma_EvalV_Cong (Q.Eqm (N) (0).R, Q.Prod, V);
      Lemma_Tree_Row (Diffs_Of (Bv, Av), 0, N);
      Lemma_Diffs_Row (Bv, Av, Ls, N, Word_At (A, V), N);
      pragma Assert
        (SA.Same (CV.EvalV (Q.Prod, V),
                  Gadgets.Words.Assertion (Ls, N, Word_At (A, V))));
   end Lemma_Eqmod_Grouping;

   ---------------------
   -- Lemma_Hash_Bits --
   ---------------------

   procedure Lemma_Hash_Bits
     (P  : PC.Packed_Circuit; K : CC.Certificate; Cx : CE.Context;
      Wt : CE.Witness; Sh : Shape_State;
      X, W : SA.Element_Array; Wr : SA.Seg_Array;
      V  : out SA.Element_Array)
   is
      Inp : constant SA.Element_Array (0 .. Input_Count - 1) :=
        [for I in 0 .. Input_Count - 1 =>
           (if I < Public_Count then X (I) else W (I - Public_Count))];
   begin
      V := [others => SA.Zero];
      CK.Lemma_Accepts (P, K, Inp, Wr, V);
      --  The variable of input I holds input I.
      pragma Assert
        (for all I in 0 .. Input_Count - 1 =>
           SA.Same (CK.V_At (V, I),
                    SA.W_At (Wr (P.Last_Layer + 1).all, I)));
      pragma Assert
        (for all I in 0 .. Input_Count - 1 =>
           SA.Same (SA.W_At (Wr (P.Last_Layer + 1).all, I),
                    Wr (P.Last_Layer + 1) (I)));
      pragma Assert
        (for all I in 0 .. Input_Count - 1 =>
           SA.Same (CPG.V_At (V, I), CK.V_At (V, I)));
      pragma Assert
        (for all I in 0 .. Input_Count - 1 =>
           SA.Same (CPG.V_At (V, I), Wr (P.Last_Layer + 1) (I)));
      pragma Assert
        (for all I in 0 .. Public_Count - 1 =>
           SA.Same (Wr (P.Last_Layer + 1) (I), X (I)));
      pragma Assert
        (for all I in 0 .. Public_Count - 1 =>
           SA.Same (CPG.V_At (V, I), X (I)));
      pragma Assert
        (for all I in Public_Count .. Input_Count - 1 =>
           SA.Same (Wr (P.Last_Layer + 1) (I), W (I - Public_Count)));
      pragma Assert
        (for all I in Public_Count .. Input_Count - 1 =>
           SA.Same (CPG.V_At (V, I), W (I - Public_Count)));
      pragma Assert (SA.Same (CPG.V_At (V, 0), SA.One));
      CF.Lemma_Forms_Hold (P, K, Cx.Pool.all, Cx.Start.all, V);
      for I in Cx.Asserts'Range loop
         CF.Lemma_Entry_Zero (P, K, Cx.Asserts (I), V);
         pragma Loop_Invariant
           (for all J in Cx.Asserts'First .. I =>
              SA.Same
                (SA."*" (CF.Meaning_At (Cx.Asserts (J).A, V),
                         CF.Meaning_At (Cx.Asserts (J).B, V)),
                 SA.Zero));
      end loop;
      for I in Bit_Var loop
         if Is_Bit_Input (I) then
            pragma Assert (Is_Bit_Ok (Sh.Bits (I), Cx));
            Lemma_Is_Bit_At (Sh.Bits (I), Cx, V);
            CV.Lemma_EvalV_Cong (Sh.Bits (I).V, CV.Var (I), V);
            CV.Lemma_Var (I, V);
            pragma Assert
              (SA.Same (CV.EvalV (Sh.Bits (I).V, V), CPG.V_At (V, I)));
            pragma Assert (Gadgets.Is_Bit (CPG.V_At (V, I)));
         end if;
         pragma Loop_Invariant
           (for all J in 1 .. I =>
              (if Is_Bit_Input (J) then Gadgets.Is_Bit (CPG.V_At (V, J))));
      end loop;
      pragma Assert
        (for all I in X_Id .. X_Tags - 1 =>
           Is_Bit_Input (I) and then Gadgets.Is_Bit (CPG.V_At (V, I))
           and then SA.Same (CPG.V_At (V, I), X (I)));
      pragma Assert
        (for all I in X_Id .. X_Tags - 1 => Gadgets.Is_Bit (X (I)));
      pragma Assert
        (for all I in W_E .. W_Blocks - 1 =>
           Is_Bit_Input (Public_Count + I)
           and then Gadgets.Is_Bit (CPG.V_At (V, Public_Count + I))
           and then SA.Same (CPG.V_At (V, Public_Count + I), W (I)));
      pragma Assert
        (for all I in W_E .. W_Blocks - 1 =>
           Gadgets.Is_Bit (W (I)));
      pragma Assert
        (for all I in W_Valid_From .. W_Item_Blocks - 1 =>
           Is_Bit_Input (Public_Count + I)
           and then Gadgets.Is_Bit (CPG.V_At (V, Public_Count + I))
           and then SA.Same (CPG.V_At (V, Public_Count + I), W (I)));
      pragma Assert
        (for all I in W_Valid_From .. W_Item_Blocks - 1 =>
           Gadgets.Is_Bit (W (I)));
      pragma Assert
        (for all I in W_Digest_Index .. W_Pads - 1 =>
           Is_Bit_Input (Public_Count + I)
           and then Gadgets.Is_Bit (CPG.V_At (V, Public_Count + I))
           and then SA.Same (CPG.V_At (V, Public_Count + I), W (I)));
      pragma Assert
        (for all I in W_Digest_Index .. W_Pads - 1 =>
           Gadgets.Is_Bit (W (I)));
   end Lemma_Hash_Bits;

   -----------
   -- Check --
   -----------

   procedure Free is new Ada.Unchecked_Deallocation
     (Catalogue_Unfolding_GF2_128.Slot_Pool, CF.Pool_Access);
   procedure Free is new Ada.Unchecked_Deallocation
     (Catalogue_Unfolding_GF2_128.Start_Array, CF.Start_Access);
   procedure Free is new Ada.Unchecked_Deallocation
     (CF.Assert_Table, CF.Assert_Access);

   function Of_Engine (S : CE.Status) return Status is
     (case S is
         when CE.Running                => Accepted,
         when CE.Claim_Too_Large        => Claim_Too_Large,
         when CE.Claim_Too_Deep         => Claim_Too_Deep,
         when CE.Too_Many_Substitutions => Too_Many_Substitutions,
         when CE.Claim_Mismatch         => Claim_Mismatch,
         when CE.Bad_Binding            => Bad_Binding,
         when CE.Not_An_Assertion       => Not_An_Assertion,
         when CE.Bindings_Short         => Bindings_Short);

   procedure Check
     (P  : PC.Packed_Circuit;
      K  : CC.Certificate;
      Cx : CE.Context;
      St : out Status)
   is
      Coef : constant Gadgets.Bits.Coefficients := Gadgets.Bits.Interpolate;
      E    : CE.Engine;
   begin
      --  The plucker's constant terms are not 0 or 1 (ADR 0095, a fact
      --  of the plucker checked at each run).
      if not Plucker_Ok (Coef) then
         St := Bad_Plucker;
         return;
      end if;
      CE.Start_Run (E);
      Run (Cx, K, E);
      if E.St /= CE.Running then
         St := Of_Engine (E.St);
      elsif not CE.Section_Read (E, K) then
         St := Bindings_Left;
      else
         St := Accepted;
      end if;
      CE.End_Run (E);
   end Check;

   --  The forms and the assertion table, then the check.
   procedure Check_Built
     (P  : PC.Packed_Circuit;
      K  : CC.Certificate;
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
          and then K.NB <= CC.Max_Bindings
          and then K.NA <= CC.Max_Required)
   is
      Pool    : CF.Pool_Access;
      Start   : CF.Start_Access;
      Asserts : CF.Assert_Access;
      FSt     : CF.Forms_Status;
   begin
      CF.Build (P, K, Pool, Start, Asserts, FSt);
      if FSt /= CF.Built then
         St := Forms_Too_Large;
         return;
      end if;
      declare
         Cx : CE.Context :=
           (Pool => Pool, Start => Start, Asserts => Asserts,
            First => P.Ninput);
      begin
         Check (P, K, Cx, St);
         Free (Cx.Pool);
         Free (Cx.Start);
         Free (Cx.Asserts);
      end;
   end Check_Built;

   -----------------
   -- Check_Files --
   -----------------

   procedure Check_Files
     (Circuit_File     : Bytes.Byte_Array;
      Certificate_File : Bytes.Byte_Array;
      R                : out File_Result)
   is
      package CR renames Circuit_Reader_GF2_128;
      package Chk renames Circuit_Check_GF2_128;
      use type Circuit_Status.Status;
      use type CC.Status;
      use type CK.Status;
      use type Bytes.Bytes_32;

      No_Pin : constant Bytes.Bytes_32 := [others => 0];
      P      : CR.Packed_Access;
      H      : CR.Header;
      CSt    : Circuit_Status.Status;
      K      : CC.Cert_Access;
      KSt    : CC.Status;
      WSt    : CK.Status;
   begin
      R := (Walk          => (Outcome     => Chk.Circuit_Refused,
                              Circuit     => Circuit_Status.Bad_Magic,
                              Certificate => CC.Bad_Magic,
                              Walk        => CK.Cert_Mismatch,
                              Id          => [others => 0]),
            Catalogue_Run => False,
            Catalogue     => Bindings_Short);
      CR.Read_Packed (Circuit_File, False, No_Pin, P, H, CSt);
      R.Walk.Circuit := CSt;
      if CSt /= Circuit_Status.Ok then
         return;
      end if;
      R.Walk.Id := H.Id;
      CC.Read (Certificate_File, K, KSt);
      R.Walk.Certificate := KSt;
      if KSt /= CC.Ok then
         R.Walk.Outcome := Chk.Certificate_Refused;
         CR.Free_Packed (P);
         return;
      end if;
      if K.Circuit_Id /= H.Id then
         R.Walk.Outcome := Chk.Wrong_Circuit;
         CC.Free (K);
         CR.Free_Packed (P);
         return;
      end if;
      PC.Lemma_Valid (P.all);
      CK.Walk (P.all, K.all, WSt);
      R.Walk.Walk := WSt;
      if WSt /= CK.Accepted then
         R.Walk.Outcome := Chk.Walk_Refused;
      else
         R.Walk.Outcome := Chk.Accepted;
         --  The catalogue only for the hash relation's layout of the
         --  inputs: Input_Count of them, the first Public_Count public.
         --  The theorem's evaluation (Evaluated_Ok) takes that layout;
         --  a header that declares another, with the same terms, would
         --  be accepted by the templates but read otherwise by the
         --  protocol.
         if K.NL = P.Last_Layer + 1 and then P.Ninput = Input_Count
           and then P.Npublic = Public_Count
         then
            Check_Built (P.all, K.all, R.Catalogue);
            R.Catalogue_Run := True;
         end if;
      end if;
      CC.Free (K);
      CR.Free_Packed (P);
   end Check_Files;

end Catalogue_Hash;
