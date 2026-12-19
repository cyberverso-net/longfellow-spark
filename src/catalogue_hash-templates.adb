pragma SPARK_Mode (On);

package body Catalogue_Hash.Templates is

   procedure Add
     (Cx : CE.Context; K : CC.Certificate;
      X, Y : Value; R : out Value)
   is
   begin
      CE.Add (E, X, Y, R);
   end Add;

   procedure Scale
     (Cx : CE.Context; K : CC.Certificate;
      C : Element; X : Value; R : out Value)
   is
   begin
      CE.Scale (E, C, X, R);
   end Scale;

   procedure Sub
     (Cx : CE.Context; K : CC.Certificate;
      X, Y : Value; R : out Value)
   is
      T : Value;
   begin
      Scale (Cx, K, SA.Neg (One), Y, T);
      Last_Ng := T;
      Add (Cx, K, X, T, R);
   end Sub;

   procedure Times
     (Cx : CE.Context; K : CC.Certificate;
      X, Y : Value; R : out Value;
      Pts  : CE.Point_Flags := CE.All_Points)
   is
   begin
      CE.Times (E, Cx, K, X, Y, R, Pts);
   end Times;

   procedure Assert0
     (Cx : CE.Context; K : CC.Certificate;
      X : Value)
   is
   begin
      CE.Assert0 (E, Cx, K, X);
   end Assert0;

   procedure Lnot
     (Cx : CE.Context; K : CC.Certificate;
      X : Value; R : out Value)
   is
   begin
      Sub (Cx, K, Bit (True), X, R);
      Last_Not := (Ng => Last_Ng);
   end Lnot;

   procedure Land
     (Cx : CE.Context; K : CC.Certificate;
      A, B : Value; R : out Value)
   is
   begin
      Times (Cx, K, A, B, R);
   end Land;

   procedure Times_Cell
     (Cx : CE.Context; K : CC.Certificate;
      X, Y : Value; R : out Value;
      Pts  : CE.Point_Flags := CE.All_Points)
   is
   begin
      Times (Cx, K, X, Y, R, Pts);
   end Times_Cell;

   procedure Pluck_Term
     (Cx : CE.Context; K : CC.Certificate;
      C : Element; X, R : Value; T, S : out Value)
   is
   begin
      Scale (Cx, K, C, X, T);
      Add (Cx, K, R, T, S);
   end Pluck_Term;

   procedure Lxor
     (Cx : CE.Context; K : CC.Certificate;
      A, B : Value; R : out Value)
   is
   begin
      Add (Cx, K, A, B, R);
   end Lxor;

   procedure Lor
     (Cx : CE.Context; K : CC.Certificate;
      A, B : Value; R : out Value)
   is
      NA, NB, T : Value;
      O : Or_Rec := No_Or with Ghost => Proof_Only;
   begin
      Lnot (Cx, K, A, NA);
      O.NA := Last_Not;
      O.VA := NA;
      Lnot (Cx, K, B, NB);
      O.NB := Last_Not;
      O.VB := NB;
      Land (Cx, K, NA, NB, T);
      O.T := CE.Last_Times;
      O.VT := T;
      Lnot (Cx, K, T, R);
      O.NT := Last_Not;
      Last_Or := O;
   end Lor;

   procedure Lor_Exclusive
     (Cx : CE.Context; K : CC.Certificate;
      A, B : Value; R : out Value)
   is
   begin
      Add (Cx, K, A, B, R);
   end Lor_Exclusive;

   procedure LCh
     (Cx : CE.Context; K : CC.Certificate;
      X, Y, Z : Value; R : out Value)
   is
      XY, NX, T : Value;
      C : Ch_Rec := Last_Ch with Ghost => Proof_Only;
   begin
      Land (Cx, K, X, Y, XY);
      C.XY := CE.Last_Times;
      C.VXY := XY;
      Lnot (Cx, K, X, NX);
      C.NX := Last_Not;
      C.VNX := NX;
      Land (Cx, K, NX, Z, T);
      C.T := CE.Last_Times;
      C.VT := T;
      Lor_Exclusive (Cx, K, XY, T, R);
      Last_Ch := C;
   end LCh;

   procedure LMaj
     (Cx : CE.Context; K : CC.Certificate;
      X, Y, Z : Value; R : out Value)
   is
      P, G, T : Value;
      M : Maj_Rec := Last_Maj with Ghost => Proof_Only;
   begin
      Lxor (Cx, K, X, Y, P);
      M.VP := P;
      Land (Cx, K, X, Y, G);
      M.G := CE.Last_Times;
      M.VG := G;
      Land (Cx, K, P, Z, T);
      M.T := CE.Last_Times;
      M.VT := T;
      Lor_Exclusive (Cx, K, G, T, R);
      Last_Maj := M;
   end LMaj;

   procedure Ch_Word
     (Cx : CE.Context; K : CC.Certificate;
      X, Y, Z : Word; R : out Word)
   is
   begin
      R := [others => CV.Zero_Value];
      for I in 0 .. 31 loop
         pragma Loop_Invariant (Ok (Cx, K) and then All_Valid (R));
         pragma Loop_Invariant
           (Proof_Only => Wit (Cx, K) and then Kept (E.St'Loop_Entry));
         pragma Loop_Invariant
           (Proof_Only =>
              (if E.St = CE.Running then
                 (for all I2 in 0 .. I - 1 =>
                    Ch_Ok (Last_Chs (I2), X (I2), Y (I2), Z (I2), R (I2),
                           Cx))));
         LCh (Cx, K, X (I), Y (I), Z (I), R (I));
         Last_Chs (I) := Last_Ch;
      end loop;
   end Ch_Word;

   procedure Maj_Word
     (Cx : CE.Context; K : CC.Certificate;
      X, Y, Z : Word; R : out Word)
   is
   begin
      R := [others => CV.Zero_Value];
      for I in 0 .. 31 loop
         pragma Loop_Invariant (Ok (Cx, K) and then All_Valid (R));
         pragma Loop_Invariant
           (Proof_Only => Wit (Cx, K) and then Kept (E.St'Loop_Entry));
         pragma Loop_Invariant
           (Proof_Only =>
              (if E.St = CE.Running then
                 (for all I2 in 0 .. I - 1 =>
                    Maj_Ok (Last_Majs (I2), X (I2), Y (I2), Z (I2),
                            R (I2), Cx))));
         LMaj (Cx, K, X (I), Y (I), Z (I), R (I));
         Last_Majs (I) := Last_Maj;
      end loop;
   end Maj_Word;

   procedure Vbit (V : Unsigned_64; A : out Bit_Vector)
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

   procedure Eq_Reduce
     (Cx : CE.Context; K : CC.Certificate;
      I0, I1 : Natural; A, B : Bit_Vector; R : out Value)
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
         Lxor (Cx, K, A (I0), B (I0), X);
         C.VX := X;
         Lnot (Cx, K, X, R);
         C.N := Last_Not;
         C.R := R;
         pragma Assert
           (Proof_Only =>
              (if E.St = CE.Running then Eq_Leaf_Ok (C, A (I0), B (I0))));
         Lemma_Eq_Leaf (Last_Eq, I0, C, A, B, Cx);
         Last_Eq := Eq_Put (Last_Eq, I0, I1, C);
      else
         Im := I0 + (I1 - I0) / 2;
         Eq_Reduce (Cx, K, I0, Im, A, B, L);
         Lo := Last_Eq;
         Eq_Reduce (Cx, K, Im, I1, A, B, H);
         Land (Cx, K, L, H, R);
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

   procedure Lt_Reduce
     (Cx : CE.Context; K : CC.Certificate;
      I0, I1 : Natural; A, B : Bit_Vector; Eq, Lt : out Value)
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
         Lt_Reduce (Cx, K, I0, Im, A, B, Eq0, Lt0);
         Lo := Last_Lt;
         Lt_Reduce (Cx, K, Im, I1, A, B, Eq1, Lt1);
         Land (Cx, K, Eq1, Eq0, Eq);
         C.TE := CE.Last_Times;
         Land (Cx, K, Eq1, Lt0, T);
         C.TL := CE.Last_Times;
         Lor_Exclusive (Cx, K, Lt1, T, Lt);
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
         Lxor (Cx, K, A (I0), B (I0), AXB);
         C.VX := AXB;
         Lnot (Cx, K, A (I0), NA);
         C.NA := Last_Not;
         C.VNA := NA;
         Lnot (Cx, K, AXB, Eq);
         C.NE := Last_Not;
         Land (Cx, K, NA, B (I0), Lt);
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

   procedure Veq
     (Cx : CE.Context; K : CC.Certificate;
      A : Bit_Vector; V : Unsigned_64; R : out Value)
   is
      B : Bit_Vector (0 .. A'Last);
   begin
      Vbit (V, B);
      Eq_Reduce (Cx, K, 0, A'Last + 1, A, B, R);
      Last_Veq := (B => B, Tb => Last_Eq);
   end Veq;

   procedure Vlt
     (Cx : CE.Context; K : CC.Certificate;
      A, B : Bit_Vector; R : out Value)
   is
      Eq : Value;
   begin
      if A'Length = 0 then
         R := Bit (False);
      else
         Lt_Reduce (Cx, K, 0, A'Length, A, B, Eq, R);
      end if;
   end Vlt;

   procedure Vleq
     (Cx : CE.Context; K : CC.Certificate;
      A : Bit_Vector; V : Unsigned_64; R : out Value)
   is
      B : Bit_Vector (0 .. A'Last);
      T : Value;
      Q : Vleq_Rec := Last_Vleq with Ghost => Proof_Only;
   begin
      Vbit (V, B);
      Vlt (Cx, K, B, A, T);
      Q.B := B;
      Q.Tb := Last_Lt;
      Q.VT := T;
      Lnot (Cx, K, T, R);
      Q.N := Last_Not;
      Last_Vleq := Q;
   end Vleq;

   procedure Assert1
     (Cx : CE.Context; K : CC.Certificate;
      X : Value)
   is
      T : Value;
      R : A1_Rec := No_A1 with Ghost => Proof_Only;
   begin
      Lnot (Cx, K, X, T);
      R.N := Last_Not;
      R.VT := T;
      Assert0 (Cx, K, T);
      R.A := CE.Last_Assert;
      Last_A1 := R;
   end Assert1;

   procedure Assert_Eq
     (Cx : CE.Context; K : CC.Certificate;
      A, B : Value)
   is
      T : Value;
   begin
      Lxor (Cx, K, A, B, T);
      Last_AEq.VT := T;
      Assert0 (Cx, K, T);
      Last_AEq.A := CE.Last_Assert;
   end Assert_Eq;

   procedure Assert_Implies
     (Cx : CE.Context; K : CC.Certificate;
      A, B : Value)
   is
      NA, T : Value;
      R : Imp_Rec := Last_Imp with Ghost => Proof_Only;
   begin
      Lnot (Cx, K, A, NA);
      R.NA := Last_Not;
      R.VNA := NA;
      Lor (Cx, K, NA, B, T);
      R.O := Last_Or;
      R.VT := T;
      Assert1 (Cx, K, T);
      R.A1 := Last_A1;
      Last_Imp := R;
   end Assert_Implies;

   procedure Assert_Is_Bit
     (Cx : CE.Context; K : CC.Certificate;
      V : Value)
   is
      VV, T : Value;
   begin
      Times (Cx, K, V, V, VV);
      Bit_Done.V := V;
      Bit_Done.VV := CE.Last_Times;
      Bit_Done.P := VV;
      Sub (Cx, K, V, VV, T);
      Bit_Done.Ng := Last_Ng;
      Bit_Done.T := T;
      Assert0 (Cx, K, T);
      Bit_Done.A := CE.Last_Assert;
   end Assert_Is_Bit;

   procedure As_Field_Element_Range
     (Cx : CE.Context; K : CC.Certificate;
      I0, I1 : Natural; V : Word; R : out Value)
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
         Scale (Cx, K, A2I (I0), V (I0), Cif);
         C.Cif := Cif;
         Sub (Cx, K, Bit (True), V (I0), Ciff);
         C.Ng := Last_Ng;
         C.Ciff := Ciff;
         Add (Cx, K, Cif, Ciff, R);
         C.R := R;
         pragma Assert
           (Proof_Only =>
              (if E.St = CE.Running then Afe_Leaf_Ok (C, I0, V (I0))));
         Lemma_Afe_Leaf (Last_Afe, I0, C, V, Cx);
         Last_Afe := Afe_Put (Last_Afe, I0, I1, C);
      else
         Im := I0 + (I1 - I0) / 2;
         As_Field_Element_Range (Cx, K, I0, Im, V, L);
         Lo := Last_Afe;
         As_Field_Element_Range (Cx, K, Im, I1, V, H);
         Times_Cell (Cx, K, L, H, R);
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

   procedure As_Field_Element
     (Cx : CE.Context; K : CC.Certificate;
      V : Word; R : out Value)
   is
   begin
      As_Field_Element_Range (Cx, K, 0, 32, V, R);
   end As_Field_Element;

   procedure Add_List_Range
     (Cx : CE.Context; K : CC.Certificate;
      I0, I1 : Natural; L : Word_Array; R : out Value)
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
         As_Field_Element (Cx, K, L (I0), R);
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
         Add_List_Range (Cx, K, I0, Im, L, A);
         Lo := Last_Add;
         Add_List_Range (Cx, K, Im, I1, L, B);
         Times_Cell (Cx, K, A, B, R);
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

   procedure Eqmod_Range
     (Cx : CE.Context; K : CC.Certificate;
      I0, I1 : Natural; B, AA : Value; R : out Value)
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
         Scale (Cx, K, Gadgets.Words.Shift (I0), AA, T);
         C.T := T;
         pragma Assert
           (Proof_Only =>
              (if E.St = CE.Running then
                 CV.Is_Scaled (C.T, Gadgets.Words.Shift (I0), AA)));
         Sub (Cx, K, B, T, R);
         C.Ng := Last_Ng;
         C.R := R;
         pragma Assert
           (Proof_Only =>
              (if E.St = CE.Running then Eqm_Leaf_Ok (C, I0, B, AA)));
         Lemma_Eqm_Leaf (Last_Eqm, I0, C, B, AA, Cx);
         Last_Eqm := Eqm_Put (Last_Eqm, I0, I1, C);
      else
         Im := I0 + (I1 - I0) / 2;
         Eqmod_Range (Cx, K, I0, Im, B, AA, L);
         Lo := Last_Eqm;
         Eqmod_Range (Cx, K, Im, I1, B, AA, H);
         Times_Cell (Cx, K, L, H, R);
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

   procedure Assert_Eqmod
     (Cx : CE.Context; K : CC.Certificate;
      A : Word; B : Value; N : Natural)
   is
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Afe_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Eqm_Ok);
      AA, Prod : Value;
   begin
      As_Field_Element (Cx, K, A, AA);
      Last_Eqmod.Afe := Last_Afe;
      Last_Eqmod.AA := AA;
      Eqmod_Range (Cx, K, 0, N, B, AA, Prod);
      Last_Eqmod.Eqm := Last_Eqm;
      Last_Eqmod.Prod := Prod;
      Assert0 (Cx, K, Prod);
      Last_Eqmod.Ad := CE.Last_Assert;
   end Assert_Eqmod;

   procedure Powers_Of_X
     (Cx : CE.Context; K : CC.Certificate;
      X : Value; Xi : out Power_Values; Points : Boolean)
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
           (Ok (Cx, K) and then (for all I in Xi'Range => CV.Valid (Xi (I))));
         pragma Loop_Invariant
           (Proof_Only => Wit (Cx, K) and then Kept (E.St'Loop_Entry));
         pragma Loop_Invariant
           (Proof_Only =>
              CV.Same_Value (Xi (0), CV.Const (SA.One))
              and then CV.Same_Value (Xi (1), X)
              and then
              (if E.St = CE.Running then
                 Pow_Below_Ok (R, Xi, J, True, Cx)));
         Times_Cell (Cx, K, Xi (J - J / 2), Xi (J / 2), T,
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

   procedure Pluck_Row_Of
     (Cx : CE.Context; K : CC.Certificate;
      KB : Natural; Xi : Power_Values; Out_Bit : out Value)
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
         pragma Loop_Invariant (Ok (Cx, K) and then CV.Valid (R));
         pragma Loop_Invariant
           (Proof_Only => Wit (Cx, K) and then Kept (E.St'Loop_Entry));
         pragma Loop_Invariant
           (Proof_Only =>
              (if E.St = CE.Running then
                 CV.Model_Fits
                 and then Row_Below_Ok (Rw, Coef, Xi, KB, I)
                 and then
                 CV.Same_Value
                   (R, (if I = 0 then CV.Const (SA.Zero)
                        else Rw.Acc (I - 1)))));
         Pluck_Term (Cx, K, Coef (KB, I), Xi (I), R, T, S);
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

   procedure Bits_Of_Powers
     (Cx : CE.Context; K : CC.Certificate;
      Xi : Power_Values; Out_Bits : out Four_Bits)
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
           (Ok (Cx, K) and then
            (for all I in Out_Bits'Range => CV.Valid (Out_Bits (I))));
         pragma Loop_Invariant
           (Proof_Only => Wit (Cx, K) and then Kept (E.St'Loop_Entry));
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
         Pluck_Row_Of (Cx, K, KB, Xi, B);
         Out_Bits (KB) := B;
         Q (KB) := Last_Row;
      end loop;
      pragma Assert
        (Proof_Only =>
           (if E.St = CE.Running then CV.Model_Fits));
      Last_Pluck := Q;
   end Bits_Of_Powers;

   procedure Plucker_Bits
     (Cx : CE.Context; K : CC.Certificate;
      X : Value; Out_Bits : out Four_Bits)
   is
      Xi : Power_Values;
   begin
      Powers_Of_X (Cx, K, X, Xi, True);
      Bits_Of_Powers (Cx, K, Xi, Out_Bits);
      Last_Elem := (Xi => Xi, T => Last_Powers, Q => Last_Pluck);
   end Plucker_Bits;

end Catalogue_Hash.Templates;
