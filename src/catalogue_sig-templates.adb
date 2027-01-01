pragma SPARK_Mode (On);

package body Catalogue_Sig.Templates is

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
      Scale (Cx, K, SA.Neg (SA.One), Y, T);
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
      Sub (Cx, K, Const (SA.One), X, R);
      Last_Not := (Ng => Last_Ng);
   end Lnot;

   procedure Land
     (Cx : CE.Context; K : CC.Certificate;
      A, B : Value; R : out Value)
   is
   begin
      Times (Cx, K, A, B, R);
   end Land;

   --  rebase (one, mtwo, a) and rebase (one, mtwo, b), their product,
   --  then rebase (half, mhalf, p): logic.h 1071 to 1081.
   procedure Lxor
     (Cx : CE.Context; K : CC.Certificate;
      A, B : Value; R : out Value)
   is
      SA1, A1, SB1, B1, P, SP : Value;
      X : Xor_Rec := No_Xor with Ghost => Proof_Only;
   begin
      Scale (Cx, K, M_Two, A, SA1);
      X.SA1 := SA1;
      Add (Cx, K, Const (SA.One), SA1, A1);
      X.A1 := A1;
      Scale (Cx, K, M_Two, B, SB1);
      X.SB1 := SB1;
      Add (Cx, K, Const (SA.One), SB1, B1);
      X.B1 := B1;
      Times (Cx, K, A1, B1, P);
      X.T := CE.Last_Times;
      X.P := P;
      Scale (Cx, K, M_Half, P, SP);
      X.SP := SP;
      Add (Cx, K, Const (Half), SP, R);
      if E.St = CE.Running then
         Lemma_Xor_Intro (X, A, B, R, Cx);
      end if;
      Last_Xor := X;
   end Lxor;

   procedure Assert_Eq_Bit
     (Cx : CE.Context; K : CC.Certificate;
      A, B : Value)
   is
      T : Value;
      Q : Eqb_Rec := No_Eqb with Ghost => Proof_Only;
   begin
      Lxor (Cx, K, A, B, T);
      Q.X := Last_Xor;
      Q.VT := T;
      Assert0 (Cx, K, T);
      Q.A0 := CE.Last_Assert;
      Last_Eqb := Q;
   end Assert_Eq_Bit;

   procedure Narrow
     (Cx : CE.Context; K : CC.Certificate;
      X : Value; R : out CN.Value)
   is
   begin
      if X.N <= CN.Value_Index'Last then
         R := (N => X.N,
               T => [for I in CN.Value_Index =>
                       (if I <= X.N then X.T (I) else CN.Blank)]);
      else
         E.St := CE.Claim_Too_Large;
         R := CN.Zero_Value;
      end if;
   end Narrow;

   procedure Lor_Exclusive
     (Cx : CE.Context; K : CC.Certificate;
      A, B : Value; R : out Value)
   is
   begin
      Add (Cx, K, A, B, R);
   end Lor_Exclusive;

   procedure Assert1
     (Cx : CE.Context; K : CC.Certificate;
      X : Value)
   is
      T : Value;
      Q : A1_Rec := No_A1 with Ghost => Proof_Only;
   begin
      Lnot (Cx, K, X, T);
      Q.N := Last_Not;
      Q.VT := T;
      Assert0 (Cx, K, T);
      Q.A := CE.Last_Assert;
      Last_A1 := Q;
   end Assert1;

   procedure Assert_Eq
     (Cx : CE.Context; K : CC.Certificate;
      A, B : Value)
   is
      D : Value;
      Q : AEq_Rec := No_AEq with Ghost => Proof_Only;
   begin
      Sub (Cx, K, A, B, D);
      Q.Ng := Last_Ng;
      Q.D := D;
      Assert0 (Cx, K, D);
      Q.A := CE.Last_Assert;
      Last_AEq := Q;
   end Assert_Eq;

   procedure Assert_Is_Bit
     (Cx : CE.Context; K : CC.Certificate;
      X : Value)
   is
      VV, D : Value;
      Q : Bit_Rec := No_Bit with Ghost => Proof_Only;
   begin
      Times (Cx, K, X, X, VV);
      Q.T := CE.Last_Times;
      Q.VV := VV;
      Sub (Cx, K, X, VV, D);
      Q.Ng := Last_Ng;
      Q.D := D;
      Assert0 (Cx, K, D);
      Q.A := CE.Last_Assert;
      Last_Bit := Q;
   end Assert_Is_Bit;

   procedure Lt_Leaf
     (Cx : CE.Context; K : CC.Certificate;
      X, Y : CN.Value; Eq, Lt : out CN.Value)
   is
      WX : constant Value := Widen (X);
      WY : constant Value := Widen (Y);
      AXB, NA, QEq, QLt : Value;
      Xr     : Xor_Rec := No_Xor with Ghost => Proof_Only;
      NE, NN : Not_Rec := No_Not with Ghost => Proof_Only;
      TL     : CE.Times_Rec := CE.No_Times with Ghost => Proof_Only;
      C      : LC.Lt_Cell := LC.No_Lt_Cell with Ghost => Proof_Only;
   begin
      Lxor (Cx, K, WX, WY, AXB);
      Xr := Last_Xor;
      Lnot (Cx, K, AXB, QEq);
      NE := Last_Not;
      Lnot (Cx, K, WX, NA);
      NN := Last_Not;
      Land (Cx, K, NA, WY, QLt);
      TL := CE.Last_Times;
      C := LC.Make_Leaf (Xr, AXB, NE, NN, NA, TL, QEq, QLt);
      if E.St = CE.Running then
         LC.Lemma_Make_Leaf (Xr, AXB, NE, NN, NA, TL, QEq, QLt, X, Y, Cx);
      end if;
      Narrow (Cx, K, QEq, Eq);
      Narrow (Cx, K, QLt, Lt);
      if E.St = CE.Running then
         CV.Lemma_Same_Value_Trans (LC.Eq (C), QEq, Widen (Eq));
         CV.Lemma_Same_Value_Trans (LC.Lt (C), QLt, Widen (Lt));
      end if;
      Last_Cell := C;
   end Lt_Leaf;

   procedure Lt_Node
     (Cx : CE.Context; K : CC.Certificate;
      Eq0, Lt0, Eq1, Lt1 : CN.Value; Eq, Lt : out CN.Value)
   is
      WE0 : constant Value := Widen (Eq0);
      WL0 : constant Value := Widen (Lt0);
      WE1 : constant Value := Widen (Eq1);
      WL1 : constant Value := Widen (Lt1);
      T, QEq, QLt : Value;
      TE, TL : CE.Times_Rec := CE.No_Times with Ghost => Proof_Only;
      C      : LC.Lt_Cell := LC.No_Lt_Cell with Ghost => Proof_Only;
   begin
      Land (Cx, K, WE1, WE0, QEq);
      TE := CE.Last_Times;
      Land (Cx, K, WE1, WL0, T);
      TL := CE.Last_Times;
      Lor_Exclusive (Cx, K, WL1, T, QLt);
      C := LC.Make_Node (TE, TL, WE0, WL0, WE1, WL1, T, QEq, QLt);
      if E.St = CE.Running then
         LC.Lemma_Make_Node (TE, TL, WE0, WL0, WE1, WL1, T, QEq, QLt, Cx);
      end if;
      Narrow (Cx, K, QEq, Eq);
      Narrow (Cx, K, QLt, Lt);
      if E.St = CE.Running then
         CV.Lemma_Same_Value_Trans (LC.Eq (C), QEq, Widen (Eq));
         CV.Lemma_Same_Value_Trans (LC.Lt (C), QLt, Widen (Lt));
      end if;
      Last_Cell := C;
   end Lt_Node;

   procedure Lt_Reduce
     (Cx : CE.Context; K : CC.Certificate;
      I0, I1 : Natural; A, B : Bit_Vector; Eq, Lt : out CN.Value)
   is
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Lt_Ok);
      Eq0, Lt0, Eq1, Lt1 : CN.Value;
      Im : Natural;
      Lo : Lt_Table := Last_Lt with Ghost => Proof_Only;
      C  : LC.Lt_Cell := LC.No_Lt_Cell with Ghost => Proof_Only;
   begin
      if I1 - I0 > 1 then
         Im := I0 + (I1 - I0) / 2;
         Lt_Reduce (Cx, K, I0, Im, A, B, Eq0, Lt0);
         Lo := Last_Lt;
         Lt_Reduce (Cx, K, Im, I1, A, B, Eq1, Lt1);
         Lt_Node (Cx, K, Eq0, Lt0, Eq1, Lt1, Eq, Lt);
         C := Last_Cell;
         if E.St = CE.Running then
            LC.Lemma_Node_Cong
              (C, Widen (Eq0), Widen (Lt0), Widen (Eq1), Widen (Lt1),
               LC.Eq (Lo (Im) (I0)), LC.Lt (Lo (Im) (I0)),
               LC.Eq (Last_Lt (I1) (Im)), LC.Lt (Last_Lt (I1) (Im)), Cx);
            pragma Assert
              (Proof_Only =>
                 Lt_Node_Ok (C, Lo (Im) (I0), Last_Lt (I1) (Im), Cx));
         end if;
         Lemma_Lt_Node (Lo, Last_Lt, I0, Im, I1, C, A, B, Cx);
         Last_Lt := Lt_Merge (Lo, Last_Lt, I0, Im, I1, C);
      else
         Lt_Leaf (Cx, K, A (I0), B (I0), Eq, Lt);
         C := Last_Cell;
         Lemma_Lt_Leaf (Last_Lt, I0, C, A, B, Cx);
         Last_Lt := Lt_Put (Last_Lt, I0, I1, C);
      end if;
      if E.St = CE.Running then
         CV.Lemma_Same_Value_Trans
           (LC.Eq (Last_Lt (I1) (I0)), LC.Eq (C), Widen (Eq));
         CV.Lemma_Same_Value_Trans
           (LC.Lt (Last_Lt (I1) (I0)), LC.Lt (C), Widen (Lt));
      end if;
   end Lt_Reduce;

   procedure Vlt
     (Cx : CE.Context; K : CC.Certificate;
      A, B : Bit_Vector; R : out CN.Value)
   is
      Eq : CN.Value;
   begin
      Lt_Reduce (Cx, K, 0, A'Length, A, B, Eq, R);
   end Vlt;

   procedure Par_Leaf
     (Cx : CE.Context; K : CC.Certificate; X : CN.Value; R : out CN.Value)
   is
      C : constant PC.Par_Cell := PC.Make_Leaf (Widen (X))
      with Ghost => Proof_Only;
   begin
      R := X;
      PC.Lemma_Make_Leaf (Widen (X), X);
      Last_Par_Cell := C;
   end Par_Leaf;

   procedure Par_Node
     (Cx : CE.Context; K : CC.Certificate;
      R0, R1 : CN.Value; R : out CN.Value)
   is
      W0 : constant Value := Widen (R0);
      W1 : constant Value := Widen (R1);
      Q  : Value;
      Xr : Xor_Rec := No_Xor with Ghost => Proof_Only;
      C  : PC.Par_Cell := PC.No_Par_Cell with Ghost => Proof_Only;
   begin
      Lxor (Cx, K, W0, W1, Q);
      Xr := Last_Xor;
      C := PC.Make_Node (Xr, W0, W1, Q);
      if E.St = CE.Running then
         PC.Lemma_Make_Node (Xr, W0, W1, Q, Cx);
      end if;
      Narrow (Cx, K, Q, R);
      if E.St = CE.Running then
         CV.Lemma_Same_Value_Trans (PC.R (C), Q, Widen (R));
      end if;
      Last_Par_Cell := C;
   end Par_Node;

   procedure Par_Reduce
     (Cx : CE.Context; K : CC.Certificate;
      I0, I1 : Natural; A : Bit_Vector; R : out CN.Value)
   is
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Par_Ok);
      R0, R1 : CN.Value;
      Im : Natural;
      Lo : Par_Table := Last_Par with Ghost => Proof_Only;
      C  : PC.Par_Cell := PC.No_Par_Cell with Ghost => Proof_Only;
   begin
      if I1 - I0 > 1 then
         Im := I0 + (I1 - I0) / 2;
         Par_Reduce (Cx, K, I0, Im, A, R0);
         Lo := Last_Par;
         Par_Reduce (Cx, K, Im, I1, A, R1);
         Par_Node (Cx, K, R0, R1, R);
         C := Last_Par_Cell;
         if E.St = CE.Running then
            PC.Lemma_Node_Cong
              (C, Widen (R0), Widen (R1),
               PC.R (Lo (Im) (I0)), PC.R (Last_Par (I1) (Im)), Cx);
            pragma Assert
              (Proof_Only =>
                 Par_Node_Ok (C, Lo (Im) (I0), Last_Par (I1) (Im), Cx));
         end if;
         Lemma_Par_Node (Lo, Last_Par, I0, Im, I1, C, A, Cx);
         Last_Par := Par_Merge (Lo, Last_Par, I0, Im, I1, C);
      else
         Par_Leaf (Cx, K, A (I0), R);
         C := Last_Par_Cell;
         Lemma_Par_Leaf (Last_Par, I0, C, A, Cx);
         Last_Par := Par_Put (Last_Par, I0, I1, C);
      end if;
      if E.St = CE.Running then
         CV.Lemma_Same_Value_Trans
           (PC.R (Last_Par (I1) (I0)), PC.R (C), Widen (R));
      end if;
   end Par_Reduce;

   procedure Parity
     (Cx : CE.Context; K : CC.Certificate; A : Bit_Vector; R : out CN.Value)
   is
   begin
      if A'Length = 0 then
         R := CN.Zero_Value;
      else
         Par_Reduce (Cx, K, 0, A'Length, A, R);
      end if;
   end Parity;

   procedure Pluck_Powers
     (Cx : CE.Context; K : CC.Certificate;
      X : Value; Y2, Y3 : out Value)
   is
      T2, T3 : CE.Times_Rec := CE.No_Times with Ghost => Proof_Only;
   begin
      Times (Cx, K, X, X, Y2, [True, True, True]);
      T2 := CE.Last_Times;
      Times (Cx, K, Y2, X, Y3, [True, True, False]);
      T3 := CE.Last_Times;
      Last_Pow := PK.Make_Pow (T2, T3, Y2, Y3);
      if E.St = CE.Running then
         PK.Lemma_Make_Pow (T2, T3, Y2, Y3, X, Cx);
      end if;
   end Pluck_Powers;

   procedure Pluck_Row
     (Cx : CE.Context; K : CC.Certificate;
      Co : Pluck_Coefs; X, Y2, Y3 : Value; B : out CN.Value)
   is
      Sc, Acc : PK.Terms := [others => CV.Zero_Value]
      with Ghost => Proof_Only;
      S0, S1, S2, S3, A0, A1, A2, A3 : Value;
   begin
      Scale (Cx, K, Co (0), Const (SA.One), S0);
      Add (Cx, K, Const (SA.Zero), S0, A0);
      Scale (Cx, K, Co (1), X, S1);
      Add (Cx, K, A0, S1, A1);
      Scale (Cx, K, Co (2), Y2, S2);
      Add (Cx, K, A1, S2, A2);
      Scale (Cx, K, Co (3), Y3, S3);
      Add (Cx, K, A2, S3, A3);
      Assert_Is_Bit (Cx, K, A3);
      Sc := [S0, S1, S2, S3];
      Acc := [A0, A1, A2, A3];
      Last_Row := PK.Make_Row (Sc, Acc, Last_Bit);
      if E.St = CE.Running then
         PK.Lemma_Make_Row (Sc, Acc, Last_Bit, Co, X, Y2, Y3, Cx);
      end if;
      Narrow (Cx, K, A3, B);
      if E.St = CE.Running then
         CV.Lemma_Same_Value_Trans (PK.R (Last_Row), A3, Widen (B));
      end if;
   end Pluck_Row;

   procedure Pluck
     (Cx : CE.Context; K : CC.Certificate;
      Co : Pluck_Table; X : Value; B0, B1 : out CN.Value)
   is
      Y2, Y3 : Value;
      R0     : PK.Row_Cell := PK.No_Row_Cell with Ghost => Proof_Only;
   begin
      Pluck_Powers (Cx, K, X, Y2, Y3);
      Last_Y2 := Y2;
      Last_Y3 := Y3;
      Pluck_Row (Cx, K, Co (0), X, Y2, Y3, B0);
      R0 := Last_Row;
      Pluck_Row (Cx, K, Co (1), X, Y2, Y3, B1);
      Last_Rows := [R0, Last_Row];
   end Pluck;

end Catalogue_Sig.Templates;
