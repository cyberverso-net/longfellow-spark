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

end Catalogue_Sig.Templates;
