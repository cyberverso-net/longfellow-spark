pragma SPARK_Mode (On);

package body Catalogue_Sig.Par_Cells is

   procedure Lemma_Make_Leaf (Q : CV.Value; X : CN.Value) is null;

   procedure Lemma_Make_Node
     (Xr : Xor_Rec; R0, R1, Q : CV.Value; Cx : CE.Context)
   is null;

   procedure Lemma_Node_Cong
     (C : Par_Cell; LR, HR, LR2, HR2 : CV.Value; Cx : CE.Context)
   is
   begin
      CV.Lemma_Same_Value_Trans (LR2, LR, C.R0);
      CV.Lemma_Same_Value_Trans (HR2, HR, C.R1);
   end Lemma_Node_Cong;

   procedure Lemma_Leaf_At (C : Par_Cell; X : CN.Value; V : SA.Element_Array)
   is
   begin
      Lemma_Widen (X, V);
      CV.Lemma_EvalV_Cong (C.R, Widen (X), V);
   end Lemma_Leaf_At;

   procedure Lemma_Node_At
     (C : Par_Cell; LR, HR : CV.Value; Cx : CE.Context;
      V : SA.Element_Array)
   is
   begin
      CV.Lemma_EvalV_Cong (LR, C.R0, V);
      CV.Lemma_EvalV_Cong (HR, C.R1, V);
      Lemma_Xor_At (C.X, C.R0, C.R1, C.R, Cx, V);
   end Lemma_Node_At;

end Catalogue_Sig.Par_Cells;
