pragma SPARK_Mode (On);

with P256_Field;
with Catalogue_Sig.Templates;

package body Catalogue_Sig is

   use type P256_Field.Element;

   --  Zero and one differ.
   procedure Lemma_Zero_One
   with Ghost => Proof_Only, Global => null,
        Post => not SA.Same (SA.Zero, SA.One);

   procedure Lemma_Zero_One is
   begin
      pragma Assert (P256_Field.Zero /= P256_Field.One);
   end Lemma_Zero_One;

   --  The constants of lxor_aux: 1 + (-2) = -1, and 1/2 + 1/2 = 1.
   procedure Lemma_Constants
   with Ghost => Proof_Only, Global => null,
        Post => SA.Same (SA."+" (SA.One, M_Two), SA.Neg (SA.One))
                and then SA.Same (SA."+" (Half, Half), SA.One);

   procedure Lemma_Constants is
   begin
      --  P2 is one plus one, so (1 + 1) + (-2) = 0, and 1 + (-2) is
      --  the opposite of 1.
      P256_Field.Lemma_P2;
      pragma Assert (SA.P2 = P256_Field.Add (SA.One, SA.One));
      SA.Lemma_Ops_Def (SA.One, SA.One);
      pragma Assert (SA.Same (SA.P2, SA."+" (SA.One, SA.One)));
      SA.Lemma_Add_Neg (SA.P2);
      SA.Lemma_Add_Assoc (SA.One, SA.One, M_Two);
      pragma Assert
        (SA.Same (SA."+" (SA.One, SA."+" (SA.One, M_Two)), SA.Zero));
      SA.RL.Lemma_Neg_Unique (SA.One, SA."+" (SA.One, M_Two));
      --  Half is the element of Half_Limbs, whose double is one.
      P256_Field.Lemma_Half;
      pragma Assert
        (Half = P256_Field.From_Canonical (P256_Field.Half_Limbs));
      SA.Lemma_Ops_Def (Half, Half);
   end Lemma_Constants;

   --  The opposite of the opposite.
   procedure Lemma_Neg_Neg (X : Element)
   with Ghost => Proof_Only, Global => null,
        Post => SA.Same (SA.Neg (SA.Neg (X)), X);

   procedure Lemma_Neg_Neg (X : Element) is
   begin
      SA.Lemma_Add_Neg (X);
      SA.Lemma_Add_Comm (X, SA.Neg (X));
      SA.RL.Lemma_Neg_Unique (SA.Neg (X), X);
   end Lemma_Neg_Neg;

   --  A bit in the xor basis: 1 + (-2) a is 1 for a = 0, -1 for a = 1.
   procedure Lemma_Rebase (A, A1 : Element)
   with Ghost => Proof_Only, Global => null,
        Pre  => Is_B (A)
                and then SA.Same (A1, SA."+" (SA.One, SA."*" (M_Two, A))),
        Post => (if SA.Same (A, SA.Zero) then SA.Same (A1, SA.One)
                 else SA.Same (A1, SA.Neg (SA.One)));

   procedure Lemma_Rebase (A, A1 : Element) is
   begin
      Lemma_Constants;
      if SA.Same (A, SA.Zero) then
         SA.RL.Lemma_Mul_Zero (M_Two);
         SA.Lemma_Add_Zero (SA.One);
      else
         SA.Lemma_Mul_One (M_Two);
      end if;
   end Lemma_Rebase;

   procedure Lemma_Not_B (A, R : Element) is
      M1 : constant Element := SA.Neg (SA.One);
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

   procedure Lemma_And_B (A, B, R : Element) is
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

   procedure Lemma_Xor_B (A, B, R : Element) is
      M1 : constant Element := SA.Neg (SA.One);
      A1 : constant Element := SA."+" (SA.One, SA."*" (M_Two, A));
      B1 : constant Element := SA."+" (SA.One, SA."*" (M_Two, B));
      P  : constant Element := SA."*" (A1, B1);
   begin
      Lemma_Zero_One;
      Lemma_Constants;
      Lemma_Rebase (A, A1);
      Lemma_Rebase (B, B1);
      --  The product in the xor basis: 1 when the bits are equal,
      --  -1 when they differ.
      SA.Lemma_Mul_One (SA.One);
      SA.Lemma_Mul_One (M1);
      SA.Lemma_Mul_Comm (SA.One, M1);
      SA.RL.Lemma_Mul_Neg (M1, SA.One);
      Lemma_Neg_Neg (SA.One);
      pragma Assert
        (if B_Of (A) = B_Of (B) then SA.Same (P, SA.One)
         else SA.Same (P, M1));
      --  Back to the standard basis: 1/2 - 1/2 is 0, 1/2 + 1/2 is 1.
      SA.Lemma_Mul_One (M_Half);
      SA.Lemma_Add_Neg (Half);
      SA.RL.Lemma_Mul_Neg (M_Half, SA.One);
      Lemma_Neg_Neg (Half);
      if B_Of (A) = B_Of (B) then
         pragma Assert (SA.Same (R, SA.Zero));
      else
         pragma Assert (SA.Same (SA."*" (M_Half, P), Half));
         pragma Assert (SA.Same (R, SA.One));
      end if;
   end Lemma_Xor_B;

   procedure Lemma_Not_At (N : Not_Rec; X, R : CV.Value;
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
     (T : CE.Times_Rec; X, Y, R : CV.Value; Cx : CE.Context;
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

   procedure Lemma_Xor_Intro
     (Xr : Xor_Rec; X, Y, R : CV.Value; Cx : CE.Context)
   is
      pragma Annotate
        (GNATprove, Unhide_Info, "Expression_Function_Body", Xor_Ok);
   begin
      null;
   end Lemma_Xor_Intro;

   procedure Lemma_Xor_At
     (Xr : Xor_Rec; X, Y, R : CV.Value; Cx : CE.Context;
      V : SA.Element_Array)
   is
      pragma Annotate
        (GNATprove, Unhide_Info, "Expression_Function_Body", Xor_Ok);
      C1 : constant CV.Value := CV.Const (SA.One) with Ghost => Proof_Only;
      CH : constant CV.Value := CV.Const (Half) with Ghost => Proof_Only;
   begin
      pragma Assert (CV.Is_Const (C1) and then CV.Const_Of (C1) = SA.One);
      pragma Assert (CV.Is_Const (CH) and then CV.Const_Of (CH) = Half);
      CV.Lemma_Const_Value (C1, V);
      CV.Lemma_Const_Value (CH, V);
      --  The two rebased operands.
      CV.Lemma_Scaled (Xr.SA1, M_Two, X, V);
      CV.Lemma_Sum (Xr.A1, C1, Xr.SA1, V);
      CV.Lemma_Scaled (Xr.SB1, M_Two, Y, V);
      CV.Lemma_Sum (Xr.B1, C1, Xr.SB1, V);
      --  Their product.
      CE.Lemma_Times_At (Xr.T, Cx, V);
      CV.Lemma_EvalV_Cong (Xr.T.X, Xr.A1, V);
      CV.Lemma_EvalV_Cong (Xr.T.Y, Xr.B1, V);
      CV.Lemma_EvalV_Cong (Xr.T.R, Xr.P, V);
      --  Back to the standard basis.
      CV.Lemma_Scaled (Xr.SP, M_Half, Xr.P, V);
      CV.Lemma_Sum (R, CH, Xr.SP, V);
      pragma Assert
        (SA.Same (CV.EvalV (R, V),
                  Xor_P (CV.EvalV (X, V), CV.EvalV (Y, V))));
      Lemma_Xor_B (CV.EvalV (X, V), CV.EvalV (Y, V), CV.EvalV (R, V));
   end Lemma_Xor_At;

   procedure Lemma_Eqb_At
     (Q : Eqb_Rec; X, Y : CV.Value; Cx : CE.Context;
      V : SA.Element_Array)
   is
   begin
      Lemma_Zero_One;
      Lemma_Xor_At (Q.X, X, Y, Q.VT, Cx, V);
      CE.Lemma_Done_At (Q.A0, Q.VT, Cx, V);
      pragma Assert (not B_Of (CV.EvalV (Q.VT, V)));
   end Lemma_Eqb_At;

   procedure Lemma_Widen (A : CN.Value; V : SA.Element_Array) is
   begin
      pragma Assert (CP.Same_Poly (CV.To_P (Widen (A)), CN.To_P (A)));
      CP.Lemma_Eval_Cong (CV.To_P (Widen (A)), CN.To_P (A), V);
   end Lemma_Widen;

   procedure Lemma_Orx_B (A, B, R : Element) is
   begin
      Lemma_Zero_One;
      if SA.Same (A, SA.Zero) then
         SA.Lemma_Add_Comm (A, B);
         SA.Lemma_Add_Zero (B);
         pragma Assert (SA.Same (R, B));
      else
         pragma Assert (SA.Same (B, SA.Zero));
         SA.Lemma_Add_Zero (A);
         pragma Assert (SA.Same (R, SA.One));
      end if;
   end Lemma_Orx_B;

   procedure Lemma_Orx_At (X, Y, R : CV.Value; V : SA.Element_Array) is
   begin
      CV.Lemma_Sum (R, X, Y, V);
      Lemma_Orx_B (CV.EvalV (X, V), CV.EvalV (Y, V), CV.EvalV (R, V));
   end Lemma_Orx_At;

   procedure Lemma_A1_At
     (Q : A1_Rec; X : CV.Value; Cx : CE.Context; V : SA.Element_Array)
   is
   begin
      Lemma_Zero_One;
      Lemma_Not_At (Q.N, X, Q.VT, V);
      CE.Lemma_Done_At (Q.A, Q.VT, Cx, V);
      pragma Assert (not B_Of (CV.EvalV (Q.VT, V)));
   end Lemma_A1_At;

   procedure Lemma_AEq_At
     (Q : AEq_Rec; X, Y : CV.Value; Cx : CE.Context; V : SA.Element_Array)
   is
      XV : constant Element := CV.EvalV (X, V) with Ghost => Proof_Only;
      YV : constant Element := CV.EvalV (Y, V) with Ghost => Proof_Only;
   begin
      CV.Lemma_Scaled (Q.Ng, SA.Neg (SA.One), Y, V);
      CV.Lemma_Sum (Q.D, X, Q.Ng, V);
      CE.Lemma_Done_At (Q.A, Q.D, Cx, V);
      --  x + (-1) y = 0 and (-1) y = -y, so -y is -x, and y is x.
      SA.Lemma_Mul_Comm (SA.Neg (SA.One), YV);
      SA.RL.Lemma_Mul_Neg (YV, SA.One);
      SA.Lemma_Mul_One (YV);
      pragma Assert (SA.Same (SA."+" (XV, SA.Neg (YV)), SA.Zero));
      SA.RL.Lemma_Neg_Unique (XV, SA.Neg (YV));
      Lemma_Neg_Neg (YV);
      Lemma_Neg_Neg (XV);
   end Lemma_AEq_At;

   procedure Lemma_Bit_At
     (Q : Bit_Rec; X : CV.Value; Cx : CE.Context; V : SA.Element_Array)
   is
   begin
      CE.Lemma_Times_At (Q.T, Cx, V);
      CV.Lemma_EvalV_Cong (Q.T.X, X, V);
      CV.Lemma_EvalV_Cong (Q.T.Y, X, V);
      CV.Lemma_EvalV_Cong (Q.T.R, Q.VV, V);
      Lemma_AEq_At ((Q.Ng, Q.D, Q.A), X, Q.VV, Cx, V);
   end Lemma_Bit_At;

   procedure Templates_Instance
     (E  : in out CE.Engine;
      Cx : CE.Context;
      K  : CC.Certificate;
      A, B : CV.Value;
      R  : out CV.Value)
   is
      package T is new Catalogue_Sig.Templates (E);
   begin
      T.Lxor (Cx, K, A, B, R);
      T.Assert_Eq_Bit (Cx, K, A, B);
   end Templates_Instance;

end Catalogue_Sig;
