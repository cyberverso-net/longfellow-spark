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

package body Catalogue_Hash is

   package CP renames Catalogue_Polynomials_GF2_128;
   package CV renames Catalogue_Values_GF2_128;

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

   subtype Word is Bit_Vector (0 .. 31);
   subtype Byte_Bits is Bit_Vector (0 .. 7);
   type Word_Array is array (Natural range <>) of Word;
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
   Elements : constant := Max_Blocks * Trace_Size;
   type Power_Pair is record
      X2, X4 : CP.Term;
   end record;
   type Power_Table is array (0 .. Elements - 1) of Power_Pair;
   type Power_Ptr is access Power_Table;

   procedure Free is new Ada.Unchecked_Deallocation (Power_Table, Power_Ptr);

   ---------
   -- Run --
   ---------

   procedure Run
     (Cx : CE.Context;
      K  : CC.Certificate;
      E  : in out CE.Engine)
   is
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
      Last_A1  : A1_Rec := No_A1 with Ghost => Proof_Only;
      Last_AEq : AEq_Rec := (VT => CV.Zero_Value, A => CE.No_Done)
      with Ghost => Proof_Only;
      Last_Imp : Imp_Rec :=
        (NA => No_Not, O => No_Or, A1 => No_A1,
         VNA | VT => CV.Zero_Value)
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
                 and then CV.Valid (R)),
           Subprogram_Variant => (Decreases => I1 - I0)
      is
         Cif, Ciff, L, H : Value;
         Im : Natural;
      begin
         if I1 <= I0 then
            R := Bit (True);
         elsif I1 = I0 + 1 then
            Scale (A2I (I0), V (I0), Cif);
            Sub (Bit (True), V (I0), Ciff);
            Add (Cif, Ciff, R);
         else
            Im := I0 + (I1 - I0) / 2;
            As_Field_Element_Range (I0, Im, V, L);
            As_Field_Element_Range (Im, I1, V, H);
            Times (L, H, R);
         end if;
      end As_Field_Element_Range;

      procedure As_Field_Element (V : Word; R : out Value)
      with Pre  =>
              (Proof_Only =>
                 Ok and then Wit and then All_Valid (V)),
           Post =>
              (Proof_Only =>
                 Ok and then Wit and then Kept (E.St'Old)
                 and then CV.Valid (R))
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
                 and then I0 >= L'First and then I1 <= L'Last + 1),
           Post =>
              (Proof_Only =>
                 Ok and then Wit and then Kept (E.St'Old)
                 and then CV.Valid (R)),
           Subprogram_Variant => (Decreases => I1 - I0)
      is
         A, B : Value;
         Im   : Natural;
      begin
         if I1 <= I0 then
            R := Bit (True);
         elsif I1 = I0 + 1 then
            As_Field_Element (L (I0), R);
         else
            Im := I0 + (I1 - I0) / 2;
            Add_List_Range (I0, Im, L, A);
            Add_List_Range (Im, I1, L, B);
            Times (A, B, R);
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
                 and then CV.Valid (R)),
           Subprogram_Variant => (Decreases => I1 - I0)
      is
         T, L, H : Value;
         Im      : Natural;
         Pi      : Element := One;
      begin
         if I1 <= I0 then
            R := Bit (True);
         elsif I1 = I0 + 1 then
            --  p_i = (x^(2^32))^i, 129 to 131.
            for J in 1 .. I0 loop
               Pi := GF2_128.Mul (A2I (32), Pi);
            end loop;
            Scale (Pi, AA, T);
            Sub (B, T, R);
         else
            Im := I0 + (I1 - I0) / 2;
            Eqmod_Range (I0, Im, B, AA, L);
            Eqmod_Range (Im, I1, B, AA, H);
            Times (L, H, R);
         end if;
      end Eqmod_Range;

      --  assert_eqmod, 127 to 140: the word A equals the element B
      --  modulo 2^32, with N terms.
      procedure Assert_Eqmod (A : Word; B : Value; N : Natural)
      with Pre  =>
              (Proof_Only =>
                 Ok and then Wit and then All_Valid (A) and then CV.Valid (B)
                 and then N <= 7),
           Post =>
              (Proof_Only =>
                 Ok and then Wit and then Kept (E.St'Old))
      is
         AA, Prod : Value;
      begin
         As_Field_Element (A, AA);
         Eqmod_Range (0, N, B, AA, Prod);
         Assert0 (Prod);
      end Assert_Eqmod;

      ----------------------------------------------------------------
      --  BitPlucker, lib/circuits/logic/bit_plucker.h 104 to 170, and
      --  Polynomial::eval, lib/algebra/polynomial.h 36 to 67
      ----------------------------------------------------------------

      type Power_Values is array (0 .. 15) of Value;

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
                 and then (for all I in Xi'Range => CV.Valid (Xi (I))))
      is
         function Bound (P : Natural) return Boolean is
           (Points and then (P = 1 or else P = 2 or else P = 4));
         T : Value;
      begin
         Xi := [others => CV.Zero_Value];
         Xi (0) := Bit (True);
         Xi (1) := X;
         for J in 2 .. 15 loop
            pragma Loop_Invariant
              (Ok and then (for all I in Xi'Range => CV.Valid (Xi (I))));
            pragma Loop_Invariant
              (Proof_Only => Wit and then Kept (E.St'Loop_Entry));
            Times (Xi (J - J / 2), Xi (J / 2), T,
                   [Bound (J - J / 2), Bound (J / 2), Bound (J)]);
            Xi (J) := T;
         end loop;
      end Powers_Of_X;

      type Four_Bits is array (0 .. 3) of Value;

      --  The four bits, P.eval (plucker_[k], e) for k < 4, 140 to 151,
      --  from the powers: the sum of the coefficients times them.
      procedure Bits_Of_Powers (Xi : Power_Values; Out_Bits : out Four_Bits)
      with Pre  =>
              (Proof_Only =>
                 Ok and then Wit
                 and then (for all I in Xi'Range => CV.Valid (Xi (I)))),
           Post =>
              (Proof_Only =>
                 Ok and then Wit and then Kept (E.St'Old) and then
                 (for all I in Out_Bits'Range => CV.Valid (Out_Bits (I))))
      is
         R, T, S : Value;
      begin
         Out_Bits := [others => CV.Zero_Value];
         for KB in 0 .. 3 loop
            pragma Loop_Invariant
              (Ok and then
               (for all I in Out_Bits'Range => CV.Valid (Out_Bits (I))));
            pragma Loop_Invariant
              (Proof_Only => Wit and then Kept (E.St'Loop_Entry));
            R := Bit (False);
            for I in 0 .. 15 loop
               pragma Loop_Invariant (Ok and then CV.Valid (R));
               pragma Loop_Invariant
                 (Proof_Only => Wit and then Kept (E.St'Loop_Entry));
               Scale (Coef (KB, I), Xi (I), T);
               Add (R, T, S);
               R := S;
            end loop;
            Out_Bits (KB) := R;
         end loop;
      end Bits_Of_Powers;

      --  The bits of an element, with its powers' binding points.
      procedure Plucker_Bits (X : Value; Out_Bits : out Four_Bits)
      with Pre  =>
              (Proof_Only =>
                 Ok and then Wit and then CV.Valid (X)),
           Post =>
              (Proof_Only =>
                 Ok and then Wit and then Kept (E.St'Old) and then
                 (for all I in Out_Bits'Range => CV.Valid (Out_Bits (I))))
      is
         Xi : Power_Values;
      begin
         Powers_Of_X (X, Xi, True);
         Bits_Of_Powers (Xi, Out_Bits);
      end Plucker_Bits;

      ----------------------------------------------------------------
      --  The state of the run
      ----------------------------------------------------------------

      NX   : constant := Public_Count;
      Pows : Power_Ptr := new Power_Table'
        (others => (X2 | X4 => (M => CP.Unit, C => Zero)));

      function Term_Value (T : CP.Term) return Value is
        (if T.C = Zero or else not CP.Valid (T.M) then CV.Zero_Value
         else (N => 1, T => [1 => T, others => (M => CP.Unit, C => Zero)]))
      with Post => CV.Valid (Term_Value'Result);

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
                 (for all I in Out_Bits'Range => CV.Valid (Out_Bits (I))))
      is
         Xi : Power_Values := [others => CV.Zero_Value];
         T  : Value;
      begin
         Xi (0) := Bit (True);
         Xi (1) := Var (NX + W_Blocks + El);
         Xi (2) := Term_Value (Pows (El).X2);
         Xi (4) := Term_Value (Pows (El).X4);
         for J in 3 .. 15 loop
            pragma Loop_Invariant
              (Ok and then Pows /= null
               and then (for all I in Xi'Range => CV.Valid (Xi (I))));
            pragma Loop_Invariant
              (Proof_Only => Wit and then Kept (E.St'Loop_Entry));
            if J /= 4 then
               Times (Xi (J - J / 2), Xi (J / 2), T, [False, False, False]);
               Xi (J) := T;
            end if;
         end loop;
         Bits_Of_Powers (Xi, Out_Bits);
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
                 and then Pows /= null and then All_Valid (W))
      is
         B : Four_Bits;
      begin
         W := [others => CV.Zero_Value];
         for I in 0 .. 7 loop
            pragma Loop_Invariant
              (Ok and then Pows /= null and then All_Valid (W));
            pragma Loop_Invariant
              (Proof_Only => Wit and then Kept (E.St'Loop_Entry));
            Element_Bits (El + I, B);
            for J in 0 .. 3 loop
               pragma Loop_Invariant
                 (Ok and then Pows /= null and then All_Valid (W)
                  and then (for all I2 in B'Range => CV.Valid (B (I2))));
               pragma Loop_Invariant
                 (Proof_Only => Wit and then Kept (E.St'Loop_Entry));
               W (4 * I + J) := B (J);
            end loop;
         end loop;
      end Word_Of;

      --  The byte of the preimage at P, mdoc_hash.h 287 to 297: the
      --  prefix's constants, then the message's bits.
      procedure Byte_At (P : Natural; B : out Byte_Bits)
      with Pre  =>
              (Proof_Only =>
                 Ok and then Wit and then P < 64 * Max_Blocks),
           Post =>
              (Proof_Only =>
                 Ok and then Wit and then Kept (E.St'Old)
                 and then All_Valid (B))
      is
         Prefix : constant array (0 .. Prefix_Length - 1) of Unsigned_64 :=
           [16#84#, 16#6A#, 16#53#, 16#69#, 16#67#, 16#6E#, 16#61#,
            16#74#, 16#75#, 16#72#, 16#65#, 16#31#,
            16#43#, 16#A1#, 16#01#, 16#26#, 16#40#, 16#59#];
      begin
         B := [others => CV.Zero_Value];
         if P < Prefix_Length then
            Vbit (Prefix (P), B);
         else
            for T in 0 .. 7 loop
               B (T) := Var (NX + W_Message + 8 * (P - Prefix_Length) + T);
               pragma Loop_Invariant
                 (for all J in 0 .. T => CV.Valid (B (J)));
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

      --  The three loops below run at the end of Run, apart, so that the
      --  provers see only their own facts.

      --  assert_hash, flatsha256_circuit.h 245 to 250: Bt times the bits
      --  of block Bk's state word I, added into Sel.
      procedure Select_Word
        (Bt : Value; Bk, I : Natural; Sel : in out Bit_Vector)
      with Pre  =>
              (Proof_Only =>
                 Ok and then Wit and then Bits_Kept and then CV.Valid (Bt)
                 and then Sel'First = 0 and then Sel'Last = 63
                 and then All_Valid (Sel)
                 and then Bk < Max_Blocks and then I < 8),
           Post =>
              (Proof_Only =>
                 Ok and then Wit and then Bits_Kept and then Kept (E.St'Old)
                 and then All_Valid (Sel))
      is
         M, S : Value;
      begin
         for Q in 0 .. 7 loop
            pragma Loop_Invariant (Ok and then All_Valid (Sel));
            pragma Loop_Invariant
              (Proof_Only =>
                 Wit and then Bits_Kept and then Kept (E.St'Loop_Entry));
            Times (Bt, Var (NX + W_Blocks + Trace_El (Bk, 1408 + 8 * I)
                            + Q),
                   M);
            if Bk = 0 then
               Sel (8 * I + Q) := M;
            else
               Add (Sel (8 * I + Q), M, S);
               Sel (8 * I + Q) := S;
            end if;
         end loop;
      end Select_Word;

      --  find_len, flatsha256_circuit.h 286 to 293, for block I: whether
      --  the block is the last, Isblk, then the bits of the length bytes of
      --  the block, times Isblk, added into Ln.
      procedure Length_Block
        (I : Natural; Nb : Bit_Vector; Ln : in out Bit_Vector)
      with Pre  =>
              (Proof_Only =>
                 Ok and then Wit and then Bits_Kept
                 and then Nb'First = 0 and then Nb'Last = 7
                 and then All_Valid (Nb)
                 and then Ln'First = 0 and then Ln'Last = 63
                 and then All_Valid (Ln) and then I < Max_Blocks),
           Post =>
              (Proof_Only =>
                 Ok and then Wit and then Bits_Kept and then Kept (E.St'Old)
                 and then All_Valid (Ln))
      is
         BB   : Byte_Bits;
         Isblk, T, S : Value;
      begin
         Veq (Nb, Unsigned_64 (I + 1), Isblk);
         for J in 0 .. 63 loop
            pragma Loop_Invariant
              (Ok and then All_Valid (Ln) and then CV.Valid (Isblk));
            pragma Loop_Invariant
              (Proof_Only =>
                 Wit and then Bits_Kept and then Kept (E.St'Loop_Entry));
            Byte_At (64 * I + 63 - J / 8, BB);
            Land (Isblk, BB (J mod 8), T);
            Lor_Exclusive (Ln (J), T, S);
            Ln (J) := S;
         end loop;
      end Length_Block;

      --  find_len, 294: each bit of the length asserted a bit.
      procedure Length_Bits (Ln : Bit_Vector)
      with Pre  =>
              (Proof_Only =>
                 Ok and then Wit and then Bits_Kept and then All_Valid (Ln)),
           Post =>
              (Proof_Only =>
                 Ok and then Wit and then Bits_Kept and then Kept (E.St'Old))
      is
      begin
         for J in Ln'Range loop
            pragma Loop_Invariant (Ok);
            pragma Loop_Invariant
              (Proof_Only =>
                 Wit and then Bits_Kept and then Kept (E.St'Loop_Entry));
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
                 and then All_Valid (W))
      is
         A, B, C, T : Value;
      begin
         W := [others => CV.Zero_Value];
         for I in 0 .. 31 loop
            pragma Loop_Invariant (Ok and then All_Valid (W));
            pragma Loop_Invariant
              (Proof_Only => Wit and then Kept (E.St'Loop_Entry));
            A := X ((I + R1) mod 32);
            B := X ((I + R2) mod 32);
            if Shr then
               C := (if I + R3 < 32 then X (I + R3) else Bit (False));
            else
               C := X ((I + R3) mod 32);
            end if;
            Lxor (A, B, T);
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
                 and then Block_Ok (Bl) and then Pows /= null),
           Post =>
              (Proof_Only =>
                 Ok and then Wit and then Kept (E.St'Old)
                 and then Block_Ok (Bl) and then Pows /= null)
      is
         V1, V2, Ed, T1v, T2v, Sig0, Vmaj, Sum : Value;
         Kt : Unsigned_64;
      begin
         --  The schedule, 101 to 107.
         for I in 16 .. 63 loop
            pragma Loop_Invariant
              (Ok and then Block_Ok (Bl) and then Pows /= null);
            pragma Loop_Invariant
              (Proof_Only => Wit and then Kept (E.St'Loop_Entry));
            Xor3_Rot (Bl.W (I - 2), 17, 19, 10, True, Bl.Terms (0));
            Bl.Terms (1) := Bl.W (I - 7);
            Xor3_Rot (Bl.W (I - 15), 7, 18, 3, True, Bl.Terms (2));
            Bl.Terms (3) := Bl.W (I - 16);
            Word_Of (Trace_El (Bk, 8 * (I - 16)), Bl.W (I));
            Add_List_Range (0, 4, Bl.Terms, Sum);
            Assert_Eqmod (Bl.W (I), Sum, 4);
         end loop;
         --  The rounds, 109 to 138.
         Bl.S := Bl.H0;
         for T in 0 .. 63 loop
            pragma Loop_Invariant
              (Ok and then Block_Ok (Bl) and then Pows /= null);
            pragma Loop_Invariant
              (Proof_Only => Wit and then Kept (E.St'Loop_Entry));
            --  t1 = h + Sigma1 (e) + Ch (e, f, g) + K_t + w_t.
            Bl.Terms (0) := Bl.S (7);
            Xor3_Rot (Bl.S (4), 6, 11, 25, False, Bl.Terms (1));
            for I in 0 .. 31 loop
               pragma Loop_Invariant
                 (Ok and then Block_Ok (Bl) and then Pows /= null);
               pragma Loop_Invariant
                 (Proof_Only => Wit and then Kept (E.St'Loop_Entry));
               LCh (Bl.S (4) (I), Bl.S (5) (I), Bl.S (6) (I),
                    Bl.Terms (2) (I));
            end loop;
            Kt := Unsigned_64 (Sha256.Round_Constant (T));
            Vbit (Kt, Bl.Terms (3));
            Bl.Terms (4) := Bl.W (T);
            Add_List_Range (0, 5, Bl.Terms, T1v);
            --  t2 = Sigma0 (a) + Maj (a, b, c).
            Xor3_Rot (Bl.S (0), 2, 13, 22, False, Bl.T0);
            As_Field_Element (Bl.T0, Sig0);
            for I in 0 .. 31 loop
               pragma Loop_Invariant
                 (Ok and then Block_Ok (Bl) and then Pows /= null
                  and then CV.Valid (T1v) and then CV.Valid (Sig0));
               pragma Loop_Invariant
                 (Proof_Only => Wit and then Kept (E.St'Loop_Entry));
               LMaj (Bl.S (0) (I), Bl.S (1) (I), Bl.S (2) (I), Bl.T1 (I));
            end loop;
            As_Field_Element (Bl.T1, Vmaj);
            Times (Sig0, Vmaj, T2v);
            --  h, g, f := g, f, e; e := oute_t, asserted d + t1.
            Bl.S (7) := Bl.S (6);
            Bl.S (6) := Bl.S (5);
            Bl.S (5) := Bl.S (4);
            Word_Of (Trace_El (Bk, 384 + 16 * T), Bl.S (4));
            As_Field_Element (Bl.S (3), Ed);
            Times (T1v, Ed, V1);
            Assert_Eqmod (Bl.S (4), V1, 6);
            --  d, c, b := c, b, a; a := outa_t, asserted t1 + t2.
            Bl.S (3) := Bl.S (2);
            Bl.S (2) := Bl.S (1);
            Bl.S (1) := Bl.S (0);
            Word_Of (Trace_El (Bk, 392 + 16 * T), Bl.S (0));
            Times (T1v, T2v, V2);
            Assert_Eqmod (Bl.S (0), V2, 7);
         end loop;
         --  The final state, 142 to 149: h1_i = h0_i + the state's word i.
         for I in 0 .. 7 loop
            pragma Loop_Invariant
              (Ok and then Block_Ok (Bl) and then Pows /= null);
            pragma Loop_Invariant
              (Proof_Only => Wit and then Kept (E.St'Loop_Entry));
            As_Field_Element (Bl.H0 (I), V1);
            As_Field_Element (Bl.S (I), V2);
            Times (V1, V2, Sum);
            Word_Of (Trace_El (Bk, 1408 + 8 * I), Bl.T2);
            Assert_Eqmod (Bl.T2, Sum, 2);
         end loop;
      end Transform;

      Bl : Block_Ptr;
      B4 : Four_Bits;
      Nb : Bit_Vector (0 .. 7) := [others => CV.Zero_Value];
      BB : Byte_Bits;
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
         pragma Loop_Invariant (Proof_Only => Bits_Kept);
         declare
            Xi : Power_Values;
         begin
            Powers_Of_X (Var (NX + W_Blocks + El), Xi, True);
            Pows (El) := (X2 => (if Xi (2).N = 1 then Xi (2).T (1)
                                 else (M => CP.Unit, C => Zero)),
                          X4 => (if Xi (4).N = 1 then Xi (4).T (1)
                                 else (M => CP.Unit, C => Zero)));
            Bits_Of_Powers (Xi, B4);
            for J in 0 .. 3 loop
               pragma Loop_Invariant
                 (Ok and then Pows /= null
                  and then (for all I in B4'Range => CV.Valid (B4 (I))));
               pragma Loop_Invariant (Proof_Only => Wit);
               pragma Loop_Invariant (Proof_Only => Bits_Kept);
               Assert_Is_Bit (B4 (J));
            end loop;
         end;
      end loop;

      --  Chain: assert_message, flatsha256_circuit.h 192 to 221, the
      --  words big-endian, then the transform of each block.
      Bl := new Block_Words'
        (W | S | H0 => [others => [others => CV.Zero_Value]],
         Terms => [others => [others => CV.Zero_Value]],
         T0 | T1 | T2 => [others => CV.Zero_Value]);
      for Bk in 0 .. Max_Blocks - 1 loop
         pragma Loop_Invariant
           (Ok and then Pows /= null and then Block_Ok (Bl));
         pragma Loop_Invariant (Proof_Only => Wit);
         pragma Loop_Invariant (Proof_Only => Bits_Kept);
         for I in 0 .. 15 loop
            pragma Loop_Invariant
              (Ok and then Pows /= null and then Block_Ok (Bl));
            pragma Loop_Invariant (Proof_Only => Wit);
            pragma Loop_Invariant (Proof_Only => Bits_Kept);
            for Q in 0 .. 3 loop
               pragma Loop_Invariant
                 (Ok and then Pows /= null and then Block_Ok (Bl));
               pragma Loop_Invariant (Proof_Only => Wit);
               pragma Loop_Invariant (Proof_Only => Bits_Kept);
               Byte_At (64 * Bk + 4 * I + 3 - Q, BB);
               for T in 0 .. 7 loop
                  pragma Loop_Invariant
                    (Ok and then Pows /= null and then Block_Ok (Bl)
                     and then All_Valid (BB));
                  pragma Loop_Invariant (Proof_Only => Wit);
                  pragma Loop_Invariant (Proof_Only => Bits_Kept);
                  Bl.W (I) (8 * Q + T) := BB (T);
               end loop;
            end loop;
         end loop;
         for I in 0 .. 7 loop
            pragma Loop_Invariant
              (Ok and then Pows /= null and then Block_Ok (Bl));
            pragma Loop_Invariant (Proof_Only => Wit);
            pragma Loop_Invariant (Proof_Only => Bits_Kept);
            if Bk = 0 then
               Vbit (Unsigned_64
                       (Sha256.Initial_State (Sha256.Word_Index (I))),
                     Bl.H0 (I));
            else
               Word_Of (Trace_El (Bk - 1, 1408 + 8 * I), Bl.H0 (I));
            end if;
         end loop;
         Transform (Bk, Bl);
      end loop;

      --  Chain: assert_hash, flatsha256_circuit.h 236 to 262. The bits of
      --  the selected state are those of pluck, without the assertions
      --  that each is a bit (ADR 0095).
      for T in 0 .. 7 loop
         Nb (T) := Var (NX + W_Count + T);
         pragma Loop_Invariant (for all J in 0 .. T => CV.Valid (Nb (J)));
      end loop;
      declare
         Sel : Bit_Vector (0 .. 63) := [others => CV.Zero_Value];
         Bt : Value;
         Hj : Word;
      begin
         for Bk in 0 .. Max_Blocks - 1 loop
            pragma Loop_Invariant
              (Ok and then Pows /= null and then Block_Ok (Bl)
               and then All_Valid (Sel) and then All_Valid (Nb));
            pragma Loop_Invariant (Proof_Only => Wit);
            pragma Loop_Invariant (Proof_Only => Bits_Kept);
            Veq (Nb, Unsigned_64 (Bk + 1), Bt);
            for I in 0 .. 7 loop
               pragma Loop_Invariant
                 (Ok and then Pows /= null and then Block_Ok (Bl)
                  and then All_Valid (Sel) and then All_Valid (Nb)
                  and then CV.Valid (Bt));
               pragma Loop_Invariant (Proof_Only => Wit);
               pragma Loop_Invariant (Proof_Only => Bits_Kept);
               Select_Word (Bt, Bk, I, Sel);
            end loop;
         end loop;
         for J in 0 .. 7 loop
            pragma Loop_Invariant
              (Ok and then Pows /= null and then Block_Ok (Bl)
               and then All_Valid (Sel) and then All_Valid (Nb));
            pragma Loop_Invariant (Proof_Only => Wit);
            pragma Loop_Invariant (Proof_Only => Bits_Kept);
            Hj := [others => CV.Zero_Value];
            for Q in 0 .. 7 loop
               pragma Loop_Invariant
                 (Ok and then Pows /= null and then Block_Ok (Bl)
                  and then All_Valid (Sel) and then All_Valid (Nb)
                  and then All_Valid (Hj));
               pragma Loop_Invariant (Proof_Only => Wit);
               pragma Loop_Invariant (Proof_Only => Bits_Kept);
               Plucker_Bits (Sel (8 * J + Q), B4);
               for R in 0 .. 3 loop
                  pragma Loop_Invariant
                    (Ok and then Pows /= null and then Block_Ok (Bl)
                     and then All_Valid (Sel) and then All_Valid (Nb)
                     and then All_Valid (Hj)
                     and then (for all I in B4'Range => CV.Valid (B4 (I))));
                  pragma Loop_Invariant (Proof_Only => Wit);
                  pragma Loop_Invariant (Proof_Only => Bits_Kept);
                  Hj (4 * Q + R) := B4 (R);
               end loop;
            end loop;
            for Q in 0 .. 31 loop
               pragma Loop_Invariant
                 (Ok and then Pows /= null and then Block_Ok (Bl)
                  and then All_Valid (Sel) and then All_Valid (Nb)
                  and then All_Valid (Hj));
               pragma Loop_Invariant (Proof_Only => Wit);
               pragma Loop_Invariant (Proof_Only => Bits_Kept);
               Assert_Eq (Hj (Q), Var (NX + W_E + (7 - J) * 32 + Q));
            end loop;
         end loop;
      end;

      --  Zero_Tail: assert_zero_padding, flatsha256_circuit.h 267 to 278.
      declare
         Want, Zr : Value;
      begin
         for I in 0 .. Max_Blocks - 1 loop
            pragma Loop_Invariant
              (Ok and then Pows /= null and then Block_Ok (Bl)
               and then All_Valid (Nb));
            pragma Loop_Invariant (Proof_Only => Wit);
            pragma Loop_Invariant (Proof_Only => Bits_Kept);
            Vleq (Nb, Unsigned_64 (I), Want);
            for J in 0 .. 63 loop
               pragma Loop_Invariant
                 (Ok and then Pows /= null and then Block_Ok (Bl)
                  and then All_Valid (Nb) and then CV.Valid (Want));
               pragma Loop_Invariant (Proof_Only => Wit);
               pragma Loop_Invariant (Proof_Only => Bits_Kept);
               Byte_At (64 * I + J, BB);
               Veq (BB, 0, Zr);
               Assert_Implies (Want, Zr);
            end loop;
         end loop;
      end;

      --  Length: find_len, flatsha256_circuit.h 282 to 296, then the
      --  checks of extract_vind, mdoc_hash.h 299 to 312.
      declare
         Ln : Bit_Vector (0 .. 63) := [others => Bit (False)];
      begin
         for I in 0 .. Max_Blocks - 1 loop
            pragma Loop_Invariant
              (Ok and then Pows /= null and then Block_Ok (Bl)
               and then All_Valid (Nb) and then All_Valid (Ln));
            pragma Loop_Invariant (Proof_Only => Wit);
            pragma Loop_Invariant (Proof_Only => Bits_Kept);
            Length_Block (I, Nb, Ln);
         end loop;
         Length_Bits (Ln);
         for J in 0 .. 63 loop
            pragma Loop_Invariant
              (Ok and then Pows /= null and then Block_Ok (Bl)
               and then All_Valid (Ln));
            pragma Loop_Invariant (Proof_Only => Wit);
            pragma Loop_Invariant (Proof_Only => Bits_Kept);
            if J < 3 or else J >= 15 then
               Assert0 (Ln (J));
            end if;
         end loop;
      end;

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
         if K.NL = P.Last_Layer + 1 and then P.Ninput in 1 .. 2 ** 22 then
            Check_Built (P.all, K.all, R.Catalogue);
            R.Catalogue_Run := True;
         end if;
      end if;
      CC.Free (K);
      CR.Free_Packed (P);
   end Check_Files;

end Catalogue_Hash;
