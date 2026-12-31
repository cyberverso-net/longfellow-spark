pragma SPARK_Mode (On);

package body Catalogue_Sig.Pluck_Cells is

   procedure Lemma_Make_Pow
     (T2, T3 : CE.Times_Rec; Q2, Q3, X : CV.Value; Cx : CE.Context)
   is null;

   procedure Lemma_Make_Row
     (Sc, Acc : Terms; B : Bit_Rec; Co : Pluck_Coefs; X, Y2, Y3 : CV.Value;
      Cx : CE.Context)
   is null;

   procedure Lemma_Pow_At
     (C : Pow_Cell; X : CV.Value; Cx : CE.Context; V : SA.Element_Array)
   is
   begin
      CE.Lemma_Times_At (C.T2, Cx, V);
      CV.Lemma_EvalV_Cong (C.T2.X, X, V);
      CV.Lemma_EvalV_Cong (C.T2.Y, X, V);
      CV.Lemma_EvalV_Cong (C.T2.R, C.Q2, V);
      CE.Lemma_Times_At (C.T3, Cx, V);
      CV.Lemma_EvalV_Cong (C.T3.X, C.Q2, V);
      CV.Lemma_EvalV_Cong (C.T3.Y, X, V);
      CV.Lemma_EvalV_Cong (C.T3.R, C.Q3, V);
   end Lemma_Pow_At;

   procedure Lemma_Row_At
     (C : Row_Cell; Co : Pluck_Coefs; X, Y2, Y3 : CV.Value;
      Cx : CE.Context; V : SA.Element_Array)
   is
   begin
      CV.Lemma_Const_Value (CV.Const (SA.One), V);
      CV.Lemma_Const_Value (CV.Const (SA.Zero), V);
      CV.Lemma_Scaled (C.Sc (0), Co (0), CV.Const (SA.One), V);
      CV.Lemma_Sum (C.Acc (0), CV.Const (SA.Zero), C.Sc (0), V);
      CV.Lemma_Scaled (C.Sc (1), Co (1), X, V);
      CV.Lemma_Sum (C.Acc (1), C.Acc (0), C.Sc (1), V);
      CV.Lemma_Scaled (C.Sc (2), Co (2), Y2, V);
      CV.Lemma_Sum (C.Acc (2), C.Acc (1), C.Sc (2), V);
      CV.Lemma_Scaled (C.Sc (3), Co (3), Y3, V);
      CV.Lemma_Sum (C.Acc (3), C.Acc (2), C.Sc (3), V);
      Lemma_Bit_At (C.B, C.Acc (3), Cx, V);
   end Lemma_Row_At;

   procedure Lemma_Pluck_At
     (P : Pow_Cell; C : Row_Cell; Co : Pluck_Coefs; X, Y2, Y3 : CV.Value;
      Cx : CE.Context; V : SA.Element_Array)
   is
   begin
      Lemma_Pow_At (P, X, Cx, V);
      CV.Lemma_EvalV_Cong (Y2, X2 (P), V);
      CV.Lemma_EvalV_Cong (Y3, X3 (P), V);
      Lemma_Row_At (C, Co, X, Y2, Y3, Cx, V);
   end Lemma_Pluck_At;

end Catalogue_Sig.Pluck_Cells;
