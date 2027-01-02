pragma SPARK_Mode (On);

with Field_GF2_128.Laws;
with GF2_128;

package body Catalogue_Shift_Cells is

   use type CVG.Value;
   use type GF2_128.Element;

   --  A value has its own terms.
   procedure Lemma_Refl (A : CVG.Value)
   with Global => null, Post => CVG.Same_Value (A, A);

   procedure Lemma_Refl (A : CVG.Value) is
   begin
      for I in 1 .. A.N loop
         Field_GF2_128.Laws.Lemma_Same (A.T (I).C, A.T (I).C);
         pragma Loop_Invariant
           (for all J in 1 .. I => SA.Same (A.T (J).C, A.T (J).C));
      end loop;
   end Lemma_Refl;

   ------------------
   -- Lemma_Value3 --
   ------------------

   procedure Lemma_Value3 (J : Sel_Index; B0, B1, B2 : Boolean) is
   begin
      case J is
         when 0 =>
            pragma Assert
              (not CH.Bit_Set (0, 0) and then not CH.Bit_Set (0, 1)
               and then not CH.Bit_Set (0, 2));
         when 1 =>
            pragma Assert
              (CH.Bit_Set (1, 0) and then not CH.Bit_Set (1, 1)
               and then not CH.Bit_Set (1, 2));
         when 2 =>
            pragma Assert
              (not CH.Bit_Set (2, 0) and then CH.Bit_Set (2, 1)
               and then not CH.Bit_Set (2, 2));
         when 3 =>
            pragma Assert
              (CH.Bit_Set (3, 0) and then CH.Bit_Set (3, 1)
               and then not CH.Bit_Set (3, 2));
         when 4 =>
            pragma Assert
              (not CH.Bit_Set (4, 0) and then not CH.Bit_Set (4, 1)
               and then CH.Bit_Set (4, 2));
         when 5 =>
            pragma Assert
              (CH.Bit_Set (5, 0) and then not CH.Bit_Set (5, 1)
               and then CH.Bit_Set (5, 2));
         when 6 =>
            pragma Assert
              (not CH.Bit_Set (6, 0) and then CH.Bit_Set (6, 1)
               and then CH.Bit_Set (6, 2));
         when 7 =>
            pragma Assert
              (CH.Bit_Set (7, 0) and then CH.Bit_Set (7, 1)
               and then CH.Bit_Set (7, 2));
      end case;
   end Lemma_Value3;

   --------------------
   -- Lemma_Make_Sel --
   --------------------

   procedure Lemma_Make_Sel
     (Cs : Bit3; Tb : CH.Eq_Table; R : CVG.Value; J : Sel_Index; Am : Bit3;
      Cx : CE.Context)
   is
   begin
      Lemma_Refl (R);
   end Lemma_Make_Sel;

   ------------------
   -- Lemma_Sel_At --
   ------------------

   procedure Lemma_Sel_At
     (S : Sel; J : Sel_Index; Am : Bit3; Cx : CE.Context;
      V : SA.Element_Array)
   is
   begin
      Field_GF2_128.Laws.Lemma_Not_Same (SA.Zero, SA.One);
      for I in 0 .. 2 loop
         if CH.Bit_Set (Interfaces.Unsigned_64 (J), I) then
            pragma Assert (CVG.Is_Const (CVG.Const (SA.One)));
            pragma Assert (CVG.Const_Of (CVG.Const (SA.One)) = SA.One);
            CVG.Lemma_Const_Value (CVG.Const (SA.One), V);
         else
            pragma Assert (CVG.Const (SA.Zero) = CVG.Zero_Value);
            CVG.Lemma_Const_Value (CVG.Zero_Value, V);
         end if;
         CVG.Lemma_EvalV_Cong
           (S.Cs (I), CH.VBit_Of (Interfaces.Unsigned_64 (J), I), V);
         pragma Loop_Invariant
           (for all I2 in 0 .. I =>
              CH.Is_B (CVG.EvalV (S.Cs (I2), V))
              and then CH.B_Of (CVG.EvalV (S.Cs (I2), V))
                       = CH.Bit_Set (Interfaces.Unsigned_64 (J), I2));
      end loop;
      CH.Lemma_Eq_At (S.Tb, 0, 3, S.Cs, Am, Cx, V);
      CVG.Lemma_EvalV_Cong (S.Tb (3) (0).R, S.R, V);
      pragma Assert
        (CH.Eq_Of (S.Cs, Am, 0, 3, V)
         = (CH.Bit_Set (Interfaces.Unsigned_64 (J), 0)
              = CH.B_Of (CVG.EvalV (Am (0), V))
            and then CH.Bit_Set (Interfaces.Unsigned_64 (J), 1)
                     = CH.B_Of (CVG.EvalV (Am (1), V))
            and then CH.Bit_Set (Interfaces.Unsigned_64 (J), 2)
                     = CH.B_Of (CVG.EvalV (Am (2), V))));
      Lemma_Value3
        (J, CH.B_Of (CVG.EvalV (Am (0), V)), CH.B_Of (CVG.EvalV (Am (1), V)),
         CH.B_Of (CVG.EvalV (Am (2), V)));
   end Lemma_Sel_At;

   ---------------------
   -- Lemma_Make_Cell --
   ---------------------

   procedure Lemma_Make_Cell
     (P : Prods; Pv : Sel_Values; Sm : Sums; S, X : Sel_Values;
      Cx : CE.Context)
   is
   begin
      Lemma_Refl (Sm (8));
   end Lemma_Make_Cell;

   ---------------------
   -- Lemma_Cell_Cong --
   ---------------------

   procedure Lemma_Cell_Cong
     (C : Cell; S, X, S2, X2 : Sel_Values; Cx : CE.Context)
   is
   begin
      for J in Sel_Index loop
         CVG.Lemma_Same_Value_Trans (C.P (J).X, S (J), S2 (J));
         CVG.Lemma_Same_Value_Trans (C.P (J).Y, X (J), X2 (J));
         pragma Loop_Invariant
           (for all J2 in 0 .. J =>
              CH.And_Ok (C.P (J2), S2 (J2), X2 (J2), C.Pv (J2), Cx));
      end loop;
   end Lemma_Cell_Cong;

   -------------------
   -- Lemma_Cell_At --
   -------------------

   procedure Lemma_Cell_At
     (C : Cell; S, X : Sel_Values; A : Sel_Index; Cx : CE.Context;
      V : SA.Element_Array)
   is
   begin
      Field_GF2_128.Laws.Lemma_Not_Same (SA.Zero, SA.One);
      CVG.Lemma_EvalV_Cong (C.Sm (0), CVG.Zero_Value, V);
      CVG.Lemma_Const_Value (CVG.Zero_Value, V);
      pragma Assert (CH.Is_B (CVG.EvalV (C.Sm (0), V))
                     and then not CH.B_Of (CVG.EvalV (C.Sm (0), V)));
      for J in Sel_Index loop
         CH.Lemma_And_At (C.P (J), S (J), X (J), C.Pv (J), Cx, V);
         CH.Lemma_Xor_At (C.Sm (J), C.Pv (J), C.Sm (J + 1), V);
         pragma Loop_Invariant
           (CH.Is_B (CVG.EvalV (C.Sm (J + 1), V))
            and then CH.B_Of (CVG.EvalV (C.Sm (J + 1), V))
                     = (A <= J and then CH.B_Of (CVG.EvalV (X (A), V))));
      end loop;
   end Lemma_Cell_At;

end Catalogue_Shift_Cells;
