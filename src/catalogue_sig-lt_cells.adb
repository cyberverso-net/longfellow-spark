pragma SPARK_Mode (On);

package body Catalogue_Sig.Lt_Cells is

   procedure Lemma_Make_Leaf
     (Xr : Xor_Rec; VX : CV.Value; NE, NA : Not_Rec; VNA : CV.Value;
      TL : CE.Times_Rec; QEq, QLt : CV.Value; X, Y : CN.Value;
      Cx : CE.Context)
   is null;

   procedure Lemma_Make_Node
     (TE, TL : CE.Times_Rec; E0, L0, E1, L1, VT, QEq, QLt : CV.Value;
      Cx : CE.Context)
   is null;

   procedure Lemma_Node_Cong
     (C : Lt_Cell; LE, LL, HE, HL, LE2, LL2, HE2, HL2 : CV.Value;
      Cx : CE.Context)
   is
   begin
      CV.Lemma_Same_Value_Trans (LE2, LE, C.E0);
      CV.Lemma_Same_Value_Trans (LL2, LL, C.L0);
      CV.Lemma_Same_Value_Trans (HE2, HE, C.E1);
      CV.Lemma_Same_Value_Trans (HL2, HL, C.L1);
   end Lemma_Node_Cong;

   procedure Lemma_Leaf_At
     (C : Lt_Cell; X, Y : CN.Value; Cx : CE.Context;
      V : SA.Element_Array)
   is
   begin
      Lemma_Widen (X, V);
      Lemma_Widen (Y, V);
      Lemma_Xor_At (C.X, Widen (X), Widen (Y), C.VX, Cx, V);
      Lemma_Not_At (C.NE, C.VX, C.Eq, V);
      Lemma_Not_At (C.NA, Widen (X), C.VNA, V);
      Lemma_And_At (C.TL, C.VNA, Widen (Y), C.Lt, Cx, V);
   end Lemma_Leaf_At;

   procedure Lemma_Node_At
     (C : Lt_Cell; LE, LL, HE, HL : CV.Value; Cx : CE.Context;
      V : SA.Element_Array)
   is
   begin
      CV.Lemma_EvalV_Cong (LE, C.E0, V);
      CV.Lemma_EvalV_Cong (LL, C.L0, V);
      CV.Lemma_EvalV_Cong (HE, C.E1, V);
      CV.Lemma_EvalV_Cong (HL, C.L1, V);
      Lemma_And_At (C.TE, C.E1, C.E0, C.Eq, Cx, V);
      Lemma_And_At (C.TL, C.E1, C.L0, C.VT, Cx, V);
      Lemma_Orx_At (C.L1, C.VT, C.Lt, V);
   end Lemma_Node_At;

end Catalogue_Sig.Lt_Cells;
