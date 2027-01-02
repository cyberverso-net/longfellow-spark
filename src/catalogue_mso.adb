pragma SPARK_Mode (On);

with Ada.Unchecked_Deallocation;
with Interfaces;     use Interfaces;
with GF2_128;
with Gadgets.Bits;
with Catalogue_Forms_GF2_128;
with Catalogue_Unfolding_GF2_128;
with Circuit_Reader_GF2_128;
with Circuit_Status;
with Catalogue_Mso.Templates;
with Field_GF2_128.Laws;

package body Catalogue_Mso is

   package CF renames Catalogue_Forms_GF2_128;
   package CV renames CH.CVG;

   use type CF.Pool_Access;
   use type CF.Start_Access;
   use type CF.Assert_Access;
   use type CF.Forms_Status;

   package CU renames Catalogue_Unfolding_GF2_128;
   use type CPG.Monomial;

   -------------------------
   -- Lemma_Same_Value_Eq --
   -------------------------

   procedure Lemma_Same_Value_Eq (A, B : CVG.Value) is
   begin
      for I in 1 .. A.N loop
         Field_GF2_128.Laws.Lemma_Same (A.T (I).C, B.T (I).C);
         pragma Loop_Invariant
           (for all J in 1 .. I =>
              A.T (J).M = B.T (J).M
              and then SA.Same (A.T (J).C, B.T (J).C));
      end loop;
   end Lemma_Same_Value_Eq;

   ---------------------------
   -- Lemma_Same_Value_Refl --
   ---------------------------

   procedure Lemma_Same_Value_Refl (A : CVG.Value) is
   begin
      for I in 1 .. A.N loop
         Field_GF2_128.Laws.Lemma_Same (A.T (I).C, A.T (I).C);
         pragma Loop_Invariant
           (for all J in 1 .. I => SA.Same (A.T (J).C, A.T (J).C));
      end loop;
   end Lemma_Same_Value_Refl;

   ----------------------
   -- Lemma_Place_None --
   ----------------------

   procedure Lemma_Place_None (Pl : CE.Place_Rec; Cx : CE.Context) is
   begin
      if not Pl.Made then
         Lemma_Same_Value_Eq (Pl.After, Pl.Before);
      end if;
   end Lemma_Place_None;

   ---------------------
   -- Lemma_Same_Vars --
   ---------------------

   procedure Lemma_Same_Vars (Ix : CH.Bit_Vector; Pos : Natural) is
   begin
      for J in 0 .. 11 loop
         Lemma_Same_Value_Eq (Ix (J), CV.Var (CH.Public_Count + Pos + J));
         pragma Loop_Invariant
           (for all I in 0 .. J =>
              CV.Same_Value (Ix (I), CV.Var (CH.Public_Count + Pos + I)));
      end loop;
   end Lemma_Same_Vars;

   -------------------
   -- Lemma_Sh_Refl --
   -------------------

   procedure Lemma_Sh_Refl (Tb : Sh_Table; Rows : Natural) is
   begin
      for I in 0 .. Rows - 1 loop
         for W in Byte_Bit loop
            Lemma_Same_Value_Refl (Tb (I) (W));
            pragma Loop_Invariant
              (for all W2 in 0 .. W =>
                 CVG.Same_Value (Tb (I) (W2), Tb (I) (W2)));
         end loop;
         pragma Loop_Invariant
           (for all I2 in 0 .. I =>
              (for all W in Byte_Bit =>
                 CVG.Same_Value (Tb (I2) (W), Tb (I2) (W))));
      end loop;
   end Lemma_Sh_Refl;

   --------------------
   -- Lemma_Am_Intro --
   --------------------

   procedure Lemma_Am_Intro (Am : CH.Bit_Vector; S : Date_Site) is null;

   ----------------------
   -- Lemma_Rows_Intro --
   ----------------------

   procedure Lemma_Rows_Intro
     (Am : CH.Bit_Vector; Sh : Shift_Rec; Cb : Sh_Table; S : Date_Site;
      Cx : CE.Context)
   is null;

   ---------------------
   -- Lemma_Now_Intro --
   ---------------------

   procedure Lemma_Now_Intro (Nw : Sh_Table) is null;

   ---------------------
   -- Lemma_Srcs_Same --
   ---------------------

   procedure Lemma_Srcs_Same
     (Xs : SC.Sel_Values; Tb : Sh_Table; Rows, N, First, Sh, I : Natural;
      W : Byte_Bit)
   is null;

   ---------------------
   -- Lemma_Sels_Same --
   ---------------------

   procedure Lemma_Sels_Same (S : SC.Sel_Values; Sl : Sh_Sel_Row) is null;

   ---------------------
   -- Lemma_And_Intro --
   ---------------------

   procedure Lemma_And_Intro
     (T : CE.Times_Rec; X, Y, R : CVG.Value; Cx : CE.Context)
   is null;

   ----------------------
   -- Lemma_Index_Vars --
   ----------------------

   procedure Lemma_Index_Vars
     (R : Index_Rec; Pos : Natural; Hs : CH.Shape_State; Cx : CE.Context)
   is null;

   -----------------------
   -- Lemma_Round_Intro --
   -----------------------

   procedure Lemma_Round_Intro
     (Rd : Sh_Round_Rec; R : Sh_Round; Prev, Next : Sh_Table;
      Count, N, First : Natural; Cx : CE.Context)
   is null;

   ----------------------
   -- Lemma_Round_Sels --
   ----------------------

   procedure Lemma_Round_Sels
     (Rd : Sh_Round_Rec; R : Sh_Round; Prev, Next : Sh_Table;
      Count, N, First : Natural; Cx : CE.Context)
   is null;

   ----------------------
   -- Lemma_Round_Elim --
   ----------------------

   procedure Lemma_Round_Elim
     (Rd : Sh_Round_Rec; R : Sh_Round; Prev, Next : Sh_Table;
      Count, N, First : Natural; Cx : CE.Context; I : Natural;
      W : Byte_Bit)
   is null;

   ----------------------
   -- Lemma_Date_Intro --
   ----------------------

   procedure Lemma_Date_Intro
     (D : Date_Rec; S : Date_Site; Nw : Sh_Table; Cx : CE.Context)
   is null;

   -----------------------
   -- Lemma_Dates_Intro --
   -----------------------

   procedure Lemma_Dates_Intro
     (Sm : Shape_State; Cx : CE.Context; On : Boolean)
   is null;

   --------------------
   -- Lemma_Place_At --
   --------------------

   procedure Lemma_Place_At
     (Pl : CE.Place_Rec; Cx : CE.Context; V : SA.Element_Array)
   is
   begin
      if Pl.Made and then Pl.Pt.Var /= 0 then
         CU.Lemma_Closed
           (CV.To_P (Pl.Pt.D), Cx.Pool.all, Cx.Start.all, Cx.First, V);
         CV.Lemma_Point_Claim
           (Pl.Pt.Expr, Pl.Pt.Var, Pl.Pt.Ng, Pl.Pt.D, V);
         CV.Lemma_Var (Pl.Pt.Var, V);
         pragma Assert (CV.Same_Value (Pl.After, CV.Var (Pl.Pt.Var)));
         CV.Lemma_EvalV_Cong (Pl.After, CV.Var (Pl.Pt.Var), V);
         CV.Lemma_EvalV_Cong (Pl.Pt.Expr, Pl.Before, V);
         pragma Assert
           (SA.Same (CV.EvalV (Pl.After, V), CPG.V_At (V, Pl.Pt.Var)));
      else
         pragma Assert (CV.Same_Value (Pl.After, Pl.Before));
         CV.Lemma_EvalV_Cong (Pl.After, Pl.Before, V);
      end if;
   end Lemma_Place_At;

   ---------------------------------
   -- The comparisons, by halves --
   ---------------------------------

   procedure Lemma_Wlt_Step
     (Tb : Wlt_Table; I0, I1 : Wide_Pos; A, B : CH.Bit_Vector;
      Cx : CE.Context)
   is null;

   procedure Lemma_Wlt_Lo_Leaf
     (Lo, Hi : Wlt_Table; I0, Im, I1 : Wide_Pos; C : Wlt_Cell;
      J0, J1 : Wide_Pos; A, B : CH.Bit_Vector; Cx : CE.Context)
   is
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", CH.Xor_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", CH.Not_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", CH.And_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", CE.Place_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Wlt_Leaf_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Wlt_Node_Ok);
      M : constant Wlt_Table := Wlt_Merge (Lo, Hi, I0, Im, I1, C);
   begin
      --  Rows up to the middle are Lo's.
      pragma Assert
        (Wlt_Leaf_Ok (M (J1) (J0), A (J0), B (J0), Cx)
         = Wlt_Leaf_Ok (Lo (J1) (J0), A (J0), B (J0), Cx));
   end Lemma_Wlt_Lo_Leaf;

   procedure Lemma_Wlt_Lo_Node
     (Lo, Hi : Wlt_Table; I0, Im, I1 : Wide_Pos; C : Wlt_Cell;
      J0, J1 : Wide_Pos; A, B : CH.Bit_Vector; Cx : CE.Context)
   is
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", CH.Xor_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", CH.Not_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", CH.And_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", CE.Place_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Wlt_Leaf_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Wlt_Node_Ok);
      M  : constant Wlt_Table := Wlt_Merge (Lo, Hi, I0, Im, I1, C);
      Jm : constant Wide_Pos := Wmid (J0, J1);
   begin
      --  Rows up to the middle are Lo's.
      pragma Assert (Jm < J1);
      pragma Assert
        (Wlt_Node_Ok (M (J1) (J0), M (Jm) (J0), M (J1) (Jm), Cx)
         = Wlt_Node_Ok (Lo (J1) (J0), M (Jm) (J0), M (J1) (Jm), Cx));
      pragma Assert
        (Wlt_Node_Ok (Lo (J1) (J0), M (Jm) (J0), M (J1) (Jm), Cx)
         = Wlt_Node_Ok (Lo (J1) (J0), Lo (Jm) (J0), Lo (J1) (Jm), Cx));
   end Lemma_Wlt_Lo_Node;

   procedure Lemma_Wlt_Hi_Leaf
     (Lo, Hi : Wlt_Table; I0, Im, I1 : Wide_Pos; C : Wlt_Cell;
      J0, J1 : Wide_Pos; A, B : CH.Bit_Vector; Cx : CE.Context)
   is
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", CH.Xor_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", CH.Not_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", CH.And_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", CE.Place_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Wlt_Leaf_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Wlt_Node_Ok);
      M : constant Wlt_Table := Wlt_Merge (Lo, Hi, I0, Im, I1, C);
      S : constant Wlt_Row := Wlt_Set (Hi (I1), I0, C);
   begin
      --  Row I1 of the merge is Hi's with C at column I0, and J0 is
      --  above I0; the other rows above the middle are Hi's.
      pragma Assert (J0 /= I0);
      if J1 = I1 then
         pragma Assert
           (Wlt_Leaf_Ok (M (J1) (J0), A (J0), B (J0), Cx)
            = Wlt_Leaf_Ok (S (J0), A (J0), B (J0), Cx));
         pragma Assert
           (Wlt_Leaf_Ok (S (J0), A (J0), B (J0), Cx)
            = Wlt_Leaf_Ok (Hi (J1) (J0), A (J0), B (J0), Cx));
      else
         pragma Assert
           (Wlt_Leaf_Ok (M (J1) (J0), A (J0), B (J0), Cx)
            = Wlt_Leaf_Ok (Hi (J1) (J0), A (J0), B (J0), Cx));
      end if;
   end Lemma_Wlt_Hi_Leaf;

   procedure Lemma_Wlt_Hi_Node
     (Lo, Hi : Wlt_Table; I0, Im, I1 : Wide_Pos; C : Wlt_Cell;
      J0, J1 : Wide_Pos; A, B : CH.Bit_Vector; Cx : CE.Context)
   is
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", CH.Xor_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", CH.Not_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", CH.And_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", CE.Place_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Wlt_Leaf_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Wlt_Node_Ok);
      M  : constant Wlt_Table := Wlt_Merge (Lo, Hi, I0, Im, I1, C);
      Jm : constant Wide_Pos := Wmid (J0, J1);
      S  : constant Wlt_Row := Wlt_Set (Hi (I1), I0, C);
   begin
      --  A cell at a time: row I1 of the merge is Hi's with C at column
      --  I0, read in two steps; the columns here are above I0.
      pragma Assert (Jm > Im and then Jm < J1 and then Jm < I1);
      pragma Assert (J0 /= I0 and then Jm /= I0);
      if J1 = I1 then
         pragma Assert
           (Wlt_Node_Ok (M (J1) (J0), M (Jm) (J0), M (J1) (Jm), Cx)
            = Wlt_Node_Ok (S (J0), M (Jm) (J0), M (J1) (Jm), Cx));
         pragma Assert
           (Wlt_Node_Ok (S (J0), M (Jm) (J0), M (J1) (Jm), Cx)
            = Wlt_Node_Ok (Hi (J1) (J0), M (Jm) (J0), M (J1) (Jm),
                           Cx));
         pragma Assert
           (Wlt_Node_Ok (Hi (J1) (J0), M (Jm) (J0), M (J1) (Jm), Cx)
            = Wlt_Node_Ok (Hi (J1) (J0), M (Jm) (J0), S (Jm), Cx));
         pragma Assert
           (Wlt_Node_Ok (Hi (J1) (J0), M (Jm) (J0), S (Jm), Cx)
            = Wlt_Node_Ok (Hi (J1) (J0), M (Jm) (J0), Hi (J1) (Jm),
                           Cx));
      else
         pragma Assert
           (Wlt_Node_Ok (M (J1) (J0), M (Jm) (J0), M (J1) (Jm), Cx)
            = Wlt_Node_Ok (Hi (J1) (J0), M (Jm) (J0), M (J1) (Jm),
                           Cx));
         pragma Assert
           (Wlt_Node_Ok (Hi (J1) (J0), M (Jm) (J0), M (J1) (Jm), Cx)
            = Wlt_Node_Ok (Hi (J1) (J0), M (Jm) (J0), Hi (J1) (Jm),
                           Cx));
      end if;
      pragma Assert
        (Wlt_Node_Ok (Hi (J1) (J0), M (Jm) (J0), Hi (J1) (Jm), Cx)
         = Wlt_Node_Ok (Hi (J1) (J0), Hi (Jm) (J0), Hi (J1) (Jm),
                        Cx));
   end Lemma_Wlt_Hi_Node;

   procedure Lemma_Wlt_Node_Cells
     (Lo, Hi : Wlt_Table; I0, Im, I1 : Wide_Pos; C : Wlt_Cell;
      Cx : CE.Context)
   is
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", CH.Xor_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", CH.Not_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", CH.And_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", CE.Place_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Wlt_Leaf_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Wlt_Node_Ok);
      M : constant Wlt_Table := Wlt_Merge (Lo, Hi, I0, Im, I1, C);
      S : constant Wlt_Row := Wlt_Set (Hi (I1), I0, C);
   begin
      --  A cell at a time, as in Lemma_Wlt_Hi_Node: row I1 of the
      --  merge is Hi's with C at column I0, and Im is not I0.
      pragma Assert (Im /= I0);
      pragma Assert
        (Wlt_Node_Ok (M (I1) (I0), M (Im) (I0), M (I1) (Im), Cx)
         = Wlt_Node_Ok (C, M (Im) (I0), M (I1) (Im), Cx));
      pragma Assert
        (Wlt_Node_Ok (C, M (Im) (I0), M (I1) (Im), Cx)
         = Wlt_Node_Ok (C, Lo (Im) (I0), S (Im), Cx));
      pragma Assert
        (Wlt_Node_Ok (C, Lo (Im) (I0), S (Im), Cx)
         = Wlt_Node_Ok (C, Lo (Im) (I0), Hi (I1) (Im), Cx));
      Lemma_Same_Value_Refl (C.Eq);
      Lemma_Same_Value_Refl (C.Lt);
   end Lemma_Wlt_Node_Cells;

   procedure Lemma_Wlt_Leaf
     (Tb : Wlt_Table; I0 : Wide_Pos; C : Wlt_Cell; A, B : CH.Bit_Vector;
      Cx : CE.Context)
   is
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", CH.Xor_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", CH.Not_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", CH.And_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", CE.Place_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Wlt_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Wlt_Leaf_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Wlt_Node_Ok);
   begin
      Lemma_Wlt_Step (Wlt_Put (Tb, I0, I0 + 1, C), I0, I0 + 1, A, B, Cx);
   end Lemma_Wlt_Leaf;

   procedure Lemma_Wlt_Node
     (Lo, Hi : Wlt_Table; I0, Im, I1 : Wide_Pos; C : Wlt_Cell;
      A, B : CH.Bit_Vector; Cx : CE.Context)
   is
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", CH.Xor_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", CH.Not_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", CH.And_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", CE.Place_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Wlt_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Wlt_Leaf_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Wlt_Node_Ok);
   begin
      Lemma_Wlt_Lo (Lo, Hi, I0, Im, I1, C, I0, Im, A, B, Cx);
      Lemma_Wlt_Hi (Lo, Hi, I0, Im, I1, C, Im, I1, A, B, Cx);
      Lemma_Wlt_Node_Cells (Lo, Hi, I0, Im, I1, C, Cx);
      Lemma_Wlt_Step (Wlt_Merge (Lo, Hi, I0, Im, I1, C), I0, I1, A, B, Cx);
   end Lemma_Wlt_Node;

   procedure Lemma_Wlt_Lo
     (Lo, Hi : Wlt_Table; I0, Im, I1 : Wide_Pos; C : Wlt_Cell;
      J0, J1 : Wide_Pos; A, B : CH.Bit_Vector; Cx : CE.Context)
   is
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", CH.Xor_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", CH.Not_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", CH.And_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", CE.Place_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Wlt_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Wlt_Leaf_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Wlt_Node_Ok);
   begin
      if J1 /= J0 + 1 then
         Lemma_Wlt_Lo (Lo, Hi, I0, Im, I1, C, J0, Wmid (J0, J1), A, B, Cx);
         Lemma_Wlt_Lo (Lo, Hi, I0, Im, I1, C, Wmid (J0, J1), J1, A, B, Cx);
         Lemma_Wlt_Lo_Node (Lo, Hi, I0, Im, I1, C, J0, J1, A, B, Cx);
      else
         Lemma_Wlt_Lo_Leaf (Lo, Hi, I0, Im, I1, C, J0, J1, A, B, Cx);
      end if;
      Lemma_Wlt_Step (Lo, J0, J1, A, B, Cx);
      Lemma_Wlt_Step (Wlt_Merge (Lo, Hi, I0, Im, I1, C), J0, J1, A, B, Cx);
   end Lemma_Wlt_Lo;

   procedure Lemma_Wlt_Hi
     (Lo, Hi : Wlt_Table; I0, Im, I1 : Wide_Pos; C : Wlt_Cell;
      J0, J1 : Wide_Pos; A, B : CH.Bit_Vector; Cx : CE.Context)
   is
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", CH.Xor_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", CH.Not_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", CH.And_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", CE.Place_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Wlt_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Wlt_Leaf_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Wlt_Node_Ok);
   begin
      if J1 /= J0 + 1 then
         Lemma_Wlt_Hi (Lo, Hi, I0, Im, I1, C, J0, Wmid (J0, J1), A, B, Cx);
         Lemma_Wlt_Hi (Lo, Hi, I0, Im, I1, C, Wmid (J0, J1), J1, A, B, Cx);
      end if;
      if J1 = J0 + 1 then
         Lemma_Wlt_Hi_Leaf (Lo, Hi, I0, Im, I1, C, J0, J1, A, B, Cx);
      else
         Lemma_Wlt_Hi_Node (Lo, Hi, I0, Im, I1, C, J0, J1, A, B, Cx);
      end if;
      Lemma_Wlt_Step (Hi, J0, J1, A, B, Cx);
      Lemma_Wlt_Step (Wlt_Merge (Lo, Hi, I0, Im, I1, C), J0, J1, A, B, Cx);
   end Lemma_Wlt_Hi;

   procedure Lemma_Wlt_Split
     (A, B : CH.Bit_Vector; I0, Im, I1 : Wide_Pos; V : SA.Element_Array)
   is
   begin
      pragma Assert
        (Weq_Of (A, B, I0, I1, V)
         = (Weq_Of (A, B, I0, Im, V) and then Weq_Of (A, B, Im, I1, V)));

      --  Below in the high half: the two halves do not agree there.
      for K in Im .. I1 - 1 loop
         pragma Loop_Invariant
           (for all J in Im .. K - 1 =>
              (if Wlt_At (A, B, J, I1, V) then
                 not Weq_Of (A, B, Im, I1, V)
                 and then Wlt_Of (A, B, I0, I1, V)));
         if Wlt_At (A, B, K, I1, V) then
            pragma Assert
              (CH.B_Of (CV.EvalV (A (K), V))
               /= CH.B_Of (CV.EvalV (B (K), V)));
            pragma Assert (not Weq_Of (A, B, Im, I1, V));
            pragma Assert (Wlt_Of (A, B, I0, I1, V));
         end if;
      end loop;

      --  Below in the low half, the high half agreeing.
      for K in I0 .. Im - 1 loop
         pragma Loop_Invariant
           (for all J in I0 .. K - 1 =>
              (if Wlt_At (A, B, J, Im, V) and then Weq_Of (A, B, Im, I1, V)
               then Wlt_Of (A, B, I0, I1, V)));
         if Wlt_At (A, B, K, Im, V) and then Weq_Of (A, B, Im, I1, V) then
            pragma Assert
              (Weq_Of (A, B, K + 1, I1, V)
               = (Weq_Of (A, B, K + 1, Im, V)
                  and then Weq_Of (A, B, Im, I1, V)));
            pragma Assert (Wlt_At (A, B, K, I1, V));
            pragma Assert (Wlt_Of (A, B, I0, I1, V));
         end if;
      end loop;

      --  Conversely, the witness of the whole range is in one half.
      for K in I0 .. I1 - 1 loop
         pragma Loop_Invariant
           (for all J in I0 .. K - 1 =>
              (if Wlt_At (A, B, J, I1, V) then
                 Wlt_Of (A, B, Im, I1, V)
                 or else (Weq_Of (A, B, Im, I1, V)
                          and then Wlt_Of (A, B, I0, Im, V))));
         if Wlt_At (A, B, K, I1, V) then
            if K >= Im then
               pragma Assert (Wlt_Of (A, B, Im, I1, V));
            else
               pragma Assert
                 (Weq_Of (A, B, K + 1, I1, V)
                  = (Weq_Of (A, B, K + 1, Im, V)
                     and then Weq_Of (A, B, Im, I1, V)));
               pragma Assert (Wlt_At (A, B, K, Im, V));
               pragma Assert (Wlt_Of (A, B, I0, Im, V));
            end if;
         end if;
      end loop;
   end Lemma_Wlt_Split;

   procedure Lemma_Wlt_At
     (Tb : Wlt_Table; I0, I1 : Wide_Pos; A, B : CH.Bit_Vector;
      Cx : CE.Context; V : SA.Element_Array)
   is
      C : constant Wlt_Cell := Tb (I1) (I0);
   begin
      if I1 = I0 + 1 then
         CH.Lemma_Xor_At (A (I0), B (I0), C.VX, V);
         Lemma_Place_At (C.PL, Cx, V);
         CV.Lemma_EvalV_Cong (C.PL.Before, C.VX, V);
         CH.Lemma_Not_At (C.NE, C.PL.After, C.Eq, V);
         CH.Lemma_Not_At (C.NA, A (I0), C.VNA, V);
         CH.Lemma_And_At (C.TL, C.VNA, B (I0), C.Lt, Cx, V);
         pragma Assert
           (Weq_Of (A, B, I0, I1, V)
            = (CH.B_Of (CV.EvalV (A (I0), V))
               = CH.B_Of (CV.EvalV (B (I0), V))));
         pragma Assert (Weq_Of (A, B, I1, I1, V));
         pragma Assert
           (Wlt_At (A, B, I0, I1, V)
            = (not CH.B_Of (CV.EvalV (A (I0), V))
               and then CH.B_Of (CV.EvalV (B (I0), V))));
         pragma Assert
           (Wlt_Of (A, B, I0, I1, V) = Wlt_At (A, B, I0, I1, V));
      else
         declare
            Im : constant Wide_Pos := Wmid (I0, I1);
         begin
            Lemma_Wlt_At (Tb, I0, Im, A, B, Cx, V);
            Lemma_Wlt_At (Tb, Im, I1, A, B, Cx, V);
            CV.Lemma_EvalV_Cong (Tb (Im) (I0).Eq, C.E0, V);
            CV.Lemma_EvalV_Cong (Tb (Im) (I0).Lt, C.L0, V);
            CV.Lemma_EvalV_Cong (Tb (I1) (Im).Eq, C.E1, V);
            CV.Lemma_EvalV_Cong (Tb (I1) (Im).Lt, C.L1, V);
            CH.Lemma_And_At (C.TE, C.E1, C.E0, C.Eq, Cx, V);
            CH.Lemma_And_At (C.TL, C.E1, C.L0, C.VT, Cx, V);
            CH.Lemma_Xor_At (C.L1, C.VT, C.Lt, V);
            Lemma_Wlt_Split (A, B, I0, Im, I1, V);
         end;
      end if;
   end Lemma_Wlt_At;

   ---------
   -- Run --
   ---------

   procedure Run
     (Cx : CE.Context;
      K  : CC.Certificate;
      E  : in out CE.Engine;
      Lb : CH.Len_Values)
   is
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Index_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Shift_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Bytes_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Leq_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Date_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Shape_Dates);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Am_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Rows_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Now_Ok);
      package T is new Catalogue_Mso.Templates (E);
      package Gd renames T.Gd;

      subtype Value is CV.Value;
      subtype Len_Bits is T.Len_Bits;
      subtype Byte_Bits is T.Byte_Bits;
      use type CH.Bit_Vector;
      use type T.Table_Ptr;
      use type T.Vector_Ptr;

      type Len_Table is array (Natural range <>) of Len_Bits;
      type Len_Ptr is access Len_Table;

      procedure Free is new Ada.Unchecked_Deallocation
        (T.Byte_Table, T.Table_Ptr);
      procedure Free is new Ada.Unchecked_Deallocation
        (CH.Bit_Vector, T.Vector_Ptr);
      procedure Free is new Ada.Unchecked_Deallocation
        (Len_Table, Len_Ptr);

      function Bit (B : Boolean) return Value is
        (CV.Const (if B then GF2_128.One else GF2_128.Zero))
      with Post => CV.Valid (Bit'Result);

      function Var (I : Natural) return Value is (CV.Var (I))
      with Post => CV.Valid (Var'Result);

      --  The item's bytes, its 128 first ones.
      Item_First : constant := CH.Public_Count + CH.W_Item;

      --  The prefixes of format_element, 330 to 342: the CBOR head of a
      --  text of 17 bytes, then elementIdentifier; of 12, then
      --  elementValue.
      Prefix_Id    : constant Byte_List :=
        [16#71#, 16#65#, 16#6C#, 16#65#, 16#6D#, 16#65#, 16#6E#, 16#74#,
         16#49#, 16#64#, 16#65#, 16#6E#, 16#74#, 16#69#, 16#66#, 16#69#,
         16#65#, 16#72#];
      Prefix_Value : constant Byte_List :=
        [16#6C#, 16#65#, 16#6C#, 16#65#, 16#6D#, 16#65#, 16#6E#, 16#74#,
         16#56#, 16#61#, 16#6C#, 16#75#, 16#65#];

      --  Bit I of byte J of the prefix of slot Slot.
      function Prefix_Bit (Slot, J, I : Natural) return Boolean is
        ((Shift_Right
            (Unsigned_8'(if Slot = 2 then Prefix_Id (J)
                         else Prefix_Value (J)), I) and 1) = 1)
      with Pre => Slot in 2 .. 3 and then I <= 7
                  and then (if Slot = 2 then J <= Prefix_Id'Last
                            else J <= Prefix_Value'Last);

      --  Twelve bits of private input variables from Pos.
      function Ind (Pos : Natural) return Len_Bits is
        ([for J in Len_Bits'Range => Var (CH.Public_Count + Pos + J)])
      with Pre => Pos <= CH.W_Pads;

      --  Eight bits of input variables from Pos.
      function Byte_At (Pos : Natural) return Byte_Bits is
        ([for J in Byte_Bits'Range => Var (Pos + J)])
      with Pre => Pos <= Natural'Last - 8;

      --  check_index, 316 to 320, with extract_vind, 299 to 312, of Lb.
      --  Its assertions of the length's bits 0 to 2 and 15 to 63 are
      --  those of the first run's clause Length, not made again. The
      --  record of site S is stored in Shape; the others are kept.
      procedure Check_Index (S : Index_Site; Index : Len_Bits)
      with Pre  =>
             (Proof_Only =>
                T.Ok (Cx, K) and then T.Wit (Cx, K)
                and then T.All_Valid (Index)
                and then Index = Ind (Index_Pos (S))
                and then (for all J in Lb'Range => CV.Valid (Lb (J)))
                and then
                (if E.St = CE.Running then CH.Lengths_Are (Lb, CH.Shape))),
           Post =>
             (Proof_Only =>
                T.Ok (Cx, K) and then T.Wit (Cx, K)
                and then T.Kept (E.St'Old)
                and then
                (for all S2 in Index_Site =>
                   (if S2 /= S
                      and then Index_Ok
                                 (Shape.Ix'Old (S2), Index_Pos (S2),
                                  CH.Shape, Cx)
                    then
                      Index_Ok
                        (Shape.Ix (S2), Index_Pos (S2), CH.Shape, Cx)))
                and then
                (if E.St = CE.Running then
                   Index_Ok (Shape.Ix (S), Index_Pos (S), CH.Shape, Cx)))
      is
         pragma Annotate
           (GNATprove, Hide_Info, "Expression_Function_Body", Wlt_Ok);
         pragma Annotate
           (GNATprove, Hide_Info, "Expression_Function_Body", CE.Place_Ok);
         pragma Annotate
           (GNATprove, Hide_Info, "Expression_Function_Body", CH.Is_Bit_Ok);
         pragma Annotate
           (GNATprove, Hide_Info, "Expression_Function_Body", CH.A1_Ok);
         Mid : Len_Bits := [others => CV.Zero_Value];
         R   : Value;
         X   : Value;
         Rc  : Index_Rec := No_Index_Rec with Ghost => Proof_Only;
      begin
         Rc.Ix := Index;
         for J in Len_Bits'Range loop
            Gd.Assert_Is_Bit (Cx, K, Index (J));
            Rc.Bt (J) := Gd.Bit_Done;
            pragma Loop_Invariant
              (Proof_Only =>
                 T.Ok (Cx, K) and then T.Wit (Cx, K)
                 and then T.Kept (E.St'Loop_Entry)
                 and then Rc.Ix = Index
                 and then
                 (if E.St = CE.Running then
                    CH.Lengths_Are (Lb, CH.Shape)
                    and then
                    (for all I in 0 .. J =>
                       CV.Same_Value (Rc.Bt (I).V, Index (I))
                       and then CH.Is_Bit_Ok (Rc.Bt (I), Cx))));
         end loop;
         --  A place: each of the twelve length bits, where it is read.
         for J in Len_Bits'Range loop
            X := Lb (J + 3);
            T.Place (Cx, K, X);
            Rc.Pl (J) := T.Last_Place;
            Mid (J) := X;
            if E.St = CE.Running then
               CV.Lemma_Same_Value_Trans
                 (Rc.Pl (J).Before, Lb (J + 3),
                  CH.Shape.Lg.Ln (CH.Max_Blocks - 1, J + 3).S);
            end if;
            pragma Loop_Invariant
              (Proof_Only =>
                 T.Ok (Cx, K) and then T.Wit (Cx, K)
                 and then T.Kept (E.St'Loop_Entry)
                 and then T.All_Valid (Mid)
                 and then Rc.Ix = Index
                 and then
                 (if E.St = CE.Running then
                    CH.Lengths_Are (Lb, CH.Shape)
                    and then
                    (for all I in Ix_Bit =>
                       CV.Same_Value (Rc.Bt (I).V, Index (I))
                       and then CH.Is_Bit_Ok (Rc.Bt (I), Cx))
                    and then
                    (for all I in 0 .. J =>
                       CV.Same_Value
                         (Rc.Pl (I).Before,
                          CH.Shape.Lg.Ln (CH.Max_Blocks - 1, I + 3).S)
                       and then CE.Place_Ok (Rc.Pl (I), Cx)
                       and then CV.Same_Value (Rc.Pl (I).After, Mid (I)))));
         end loop;
         --  A place: the comparison's leaf.
         T.Vlt (Cx, K, Index, Mid, True, R);
         Rc.Mid := Mid;
         Rc.Tb := T.Last_Wlt;
         Rc.R := R;
         Gd.Assert1 (Cx, K, R);
         Rc.A1 := Gd.Last_A1;
         Shape.Ix (S) := Rc;
         Lemma_Same_Vars (Rc.Ix, Index_Pos (S));
         pragma Assert
           (Proof_Only =>
              (if E.St = CE.Running then
                 (for all J in Ix_Bit =>
                    CV.Same_Value
                      (Rc.Ix (J),
                       CV.Var (CH.Public_Count + Index_Pos (S) + J)))
                 and then Wlt_Ok (Rc.Tb, 0, 12, Rc.Ix, Rc.Mid, Cx)));
      end Check_Index;

      --  Memcmp::leq, memcmp.h 48 to 54, of twenty bytes each, A from
      --  row Fa of Ta, B from row Fb of Tb: arrange, 57 to 64, puts the
      --  last byte first. Then assert1. The records are Last_Leq's.
      Last_Leq : Leq_Rec := No_Leq_Rec with Ghost => Proof_Only;

      procedure Assert_Leq
        (Ta : T.Byte_Table; Fa : Natural; Tb : T.Byte_Table; Fb : Natural)
      with Pre  =>
             (Proof_Only =>
                T.Ok (Cx, K) and then T.Wit (Cx, K)
                and then T.All_Valid (Ta) and then T.All_Valid (Tb)
                and then Fa >= Ta'First and then Fa <= 4096
                and then Fa + 19 <= Ta'Last
                and then Fb >= Tb'First and then Fb <= 4096
                and then Fb + 19 <= Tb'Last
                and then Fa + 19 <= Sh_Row'Last
                and then Fb + 19 <= Sh_Row'Last),
           Post =>
             (Proof_Only =>
                T.Ok (Cx, K) and then T.Wit (Cx, K)
                and then T.Kept (E.St'Old)
                and then
                (if E.St = CE.Running then
                   Leq_Ok (Last_Leq, T.To_Sh (Ta), Fa, T.To_Sh (Tb), Fb,
                           Cx)))
      is
         Ra : T.Vector_Ptr := new CH.Bit_Vector'(0 .. 159 => CV.Zero_Value);
         Rb : T.Vector_Ptr := new CH.Bit_Vector'(0 .. 159 => CV.Zero_Value);
         R, N : Value;
         Lr   : Leq_Rec := No_Leq_Rec with Ghost => Proof_Only;
      begin
         for I in 0 .. 19 loop
            for J in Byte_Bits'Range loop
               Ra (8 * (19 - I) + J) := Ta (Fa + I) (J);
               Rb (8 * (19 - I) + J) := Tb (Fb + I) (J);
               Lemma_Same_Value_Refl (Ta (Fa + I) (J));
               Lemma_Same_Value_Refl (Tb (Fb + I) (J));
               pragma Loop_Invariant
                 (Proof_Only =>
                    Ra /= null and then Ra'First = 0 and then Ra'Last = 159
                    and then Rb /= null and then Rb'First = 0
                    and then Rb'Last = 159
                    and then T.All_Valid (Ra.all)
                    and then T.All_Valid (Rb.all));
               pragma Loop_Invariant
                 (Proof_Only =>
                    (for all I2 in 0 .. I - 1 =>
                       (for all J2 in Byte_Bit =>
                          CV.Same_Value
                            (Ra (8 * (19 - I2) + J2), Ta (Fa + I2) (J2))
                          and then
                          CV.Same_Value
                            (Rb (8 * (19 - I2) + J2), Tb (Fb + I2) (J2))))
                    and then
                    (for all J2 in 0 .. J =>
                       CV.Same_Value
                         (Ra (8 * (19 - I) + J2), Ta (Fa + I) (J2))
                       and then
                       CV.Same_Value
                         (Rb (8 * (19 - I) + J2), Tb (Fb + I) (J2))));
            end loop;
            pragma Loop_Invariant
              (Proof_Only =>
                 Ra /= null and then Ra'First = 0 and then Ra'Last = 159
                 and then Rb /= null and then Rb'First = 0
                 and then Rb'Last = 159
                 and then T.All_Valid (Ra.all)
                 and then T.All_Valid (Rb.all));
            pragma Loop_Invariant
              (Proof_Only =>
                 (for all I2 in 0 .. I =>
                    (for all J2 in Byte_Bit =>
                       CV.Same_Value
                         (Ra (8 * (19 - I2) + J2), Ta (Fa + I2) (J2))
                       and then
                       CV.Same_Value
                         (Rb (8 * (19 - I2) + J2), Tb (Fb + I2) (J2)))));
         end loop;
         T.Vlt (Cx, K, Rb.all, Ra.all, False, R);
         Lr.Ra := Ra.all;
         Lr.Rb := Rb.all;
         Lr.Tb := T.Last_Wlt;
         Lr.R := R;
         Gd.Lnot (Cx, K, R, N);
         Lr.Ng := Gd.Last_Not;
         Lr.N := N;
         Gd.Assert1 (Cx, K, N);
         Lr.A1 := Gd.Last_A1;
         Last_Leq := Lr;
         Free (Ra);
         Free (Rb);
      end Assert_Leq;

      --  assert_key, 492 to 498: bit I of the key is bit I mod 8 of byte
      --  31 - I / 8 of B from row From.
      procedure Assert_Key
        (Key_First : Natural; B : T.Byte_Table; From : Natural)
      with Pre  =>
             (Proof_Only =>
                T.Ok (Cx, K) and then T.Wit (Cx, K)
                and then T.All_Valid (B)
                and then From >= B'First and then From <= 4096
                and then From + 31 <= B'Last
                and then Key_First <= Natural'Last - 256),
           Post =>
             (Proof_Only =>
                T.Ok (Cx, K) and then T.Wit (Cx, K)
                and then T.Kept (E.St'Old))
      is
      begin
         for I in 0 .. 255 loop
            Gd.Assert_Eq
              (Cx, K, B (From + 31 - I / 8) (I mod 8), Var (Key_First + I));
            pragma Loop_Invariant
              (Proof_Only =>
                 T.Ok (Cx, K) and then T.Wit (Cx, K)
                 and then T.Kept (E.St'Loop_Entry));
         end loop;
      end Assert_Key;

      --  mux_offset, 478 to 489: the offset and the length of the field
      --  in slot Slot, from the slots' ends I (1 .. 3) and lengths
      --  L (0 .. 3) in Sv, chosen by two bits of perm.
      procedure Mux_Offset
        (Sv : Len_Table; Perm : Byte_Bits; Slot : Natural;
         Sh, Ln : out Len_Bits)
      with Pre  =>
             (Proof_Only =>
                T.Ok (Cx, K) and then T.Wit (Cx, K)
                and then Sv'First = 0 and then Sv'Last >= 8
                and then (for all I in Sv'Range => T.All_Valid (Sv (I)))
                and then T.All_Valid (Perm) and then Slot <= 3),
           Post =>
             (Proof_Only =>
                T.Ok (Cx, K) and then T.Wit (Cx, K)
                and then T.Kept (E.St'Old)
                and then T.All_Valid (Sh) and then T.All_Valid (Ln))
      is
         Hi : constant Value := Perm (2 * Slot + 1);
         Lo : constant Value := Perm (2 * Slot);
         T0, T1 : Len_Bits;
      begin
         T.Vmux (Cx, K, Hi, Sv (1), Sv (8), T0);
         T.Vmux (Cx, K, Hi, Sv (2), Sv (0), T1);
         T.Vmux (Cx, K, Lo, T1, T0, Sh);
         T.Vmux (Cx, K, Hi, Sv (5), Sv (3), T0);
         T.Vmux (Cx, K, Hi, Sv (6), Sv (4), T1);
         T.Vmux (Cx, K, Lo, T1, T0, Ln);
      end Mux_Offset;

      --  assert_message_hash (2, two, attrb, mm, attr_sha), 273 to 275:
      --  its assert_hash, flatsha256_circuit.h 236 to 262, with nb the
      --  constant two. The blocks' transforms are the first run's; the
      --  zero padding (267 to 278) has every selector the constant zero
      --  and asserts nothing; the plucked bits of the selected state are
      --  left out, as in the chain (ADR 0099).
      procedure Item_Digest (Mm : CH.Bit_Vector)
      with Pre  =>
             (Proof_Only =>
                T.Ok (Cx, K) and then T.Wit (Cx, K)
                and then Mm'First = 0 and then Mm'Last = 255
                and then T.All_Valid (Mm)),
           Post =>
             (Proof_Only =>
                T.Ok (Cx, K) and then T.Wit (Cx, K)
                and then T.Kept (E.St'Old))
      is
         Nb   : Byte_Bits;
         Bt   : Value;
         M, S : Value;
         Sel  : T.Table_Ptr :=
           new T.Byte_Table'(0 .. 7 => [others => CV.Zero_Value]);
         Hj   : T.Vector_Ptr :=
           new CH.Bit_Vector'(0 .. 31 => CV.Zero_Value);
         Four : Gd.Four_Bits;
         Base : Natural;

         function Sel_Ok return Boolean is
           (Sel /= null and then Sel'First = 0 and then Sel'Last = 7
            and then T.All_Valid (Sel.all))
         with Ghost => Proof_Only;

         function Hj_Ok return Boolean is
           (Hj /= null and then Hj'First = 0 and then Hj'Last = 31
            and then T.All_Valid (Hj.all))
         with Ghost => Proof_Only;
      begin
         Gd.Vbit (2, Nb);
         for Bk in 0 .. 1 loop
            Gd.Veq (Cx, K, Nb, Unsigned_64 (Bk + 1), Bt);
            Base := CH.Public_Count + CH.W_Item_Blocks
              + CH.Trace_Size * Bk + 1408;
            for I in 0 .. 7 loop
               for J in 0 .. 7 loop
                  Gd.Times (Cx, K, Bt, Var (Base + 8 * I + J), M);
                  if Bk = 0 then
                     Sel (I) (J) := M;
                  else
                     Gd.Add (Cx, K, Sel (I) (J), M, S);
                     Sel (I) (J) := S;
                  end if;
                  pragma Loop_Invariant
                    (Proof_Only =>
                       T.Ok (Cx, K) and then T.Wit (Cx, K)
                       and then T.Kept (E.St'Loop_Entry)
                       and then CV.Valid (Bt)
                       and then Sel_Ok);
               end loop;
               pragma Loop_Invariant
                 (Proof_Only =>
                    T.Ok (Cx, K) and then T.Wit (Cx, K)
                    and then T.Kept (E.St'Loop_Entry)
                    and then CV.Valid (Bt)
                    and then Sel_Ok);
            end loop;
            pragma Loop_Invariant
              (Proof_Only =>
                 T.Ok (Cx, K) and then T.Wit (Cx, K)
                 and then T.Kept (E.St'Loop_Entry)
                 and then Sel_Ok);
         end loop;
         for J in 0 .. 7 loop
            for Q in 0 .. 7 loop
               Gd.Plucker_Bits (Cx, K, Sel (J) (Q), Four);
               for B in 0 .. 3 loop
                  Hj (4 * Q + B) := Four (B);
                  pragma Loop_Invariant (Proof_Only => Hj_Ok);
               end loop;
               pragma Loop_Invariant
                 (Proof_Only =>
                    T.Ok (Cx, K) and then T.Wit (Cx, K)
                    and then T.Kept (E.St'Loop_Entry)
                    and then Sel_Ok
                    and then Hj_Ok);
            end loop;
            for Q in 0 .. 31 loop
               Gd.Assert_Eq (Cx, K, Hj (Q), Mm ((7 - J) * 32 + Q));
               pragma Loop_Invariant
                 (Proof_Only =>
                    T.Ok (Cx, K) and then T.Wit (Cx, K)
                    and then T.Kept (E.St'Loop_Entry)
                    and then Sel_Ok
                    and then Hj_Ok);
            end loop;
            pragma Loop_Invariant
              (Proof_Only =>
                 T.Ok (Cx, K) and then T.Wit (Cx, K)
                 and then T.Kept (E.St'Loop_Entry)
                 and then Sel_Ok
                 and then Hj_Ok);
         end loop;
         Free (Sel);
         Free (Hj);
      end Item_Digest;

      --  find_len (2, attrb, two), 278; flatsha256_circuit.h 282 to 296:
      --  with nb the constant two, the length is block 1's last eight
      --  bytes.
      procedure Item_Len (Ln : in out CH.Bit_Vector)
      with Pre  =>
             (Proof_Only =>
                T.Ok (Cx, K) and then T.Wit (Cx, K)
                and then Ln'First = 0 and then Ln'Last = 63),
           Post =>
             (Proof_Only =>
                T.Ok (Cx, K) and then T.Wit (Cx, K)
                and then T.Kept (E.St'Old)
                and then T.All_Valid (Ln))
      is
         Nb        : Byte_Bits;
         Isblk     : Value;
         Tm, S     : Value;
      begin
         Gd.Vbit (2, Nb);
         for J in 0 .. 63 loop
            Ln (J) := Bit (False);
            pragma Loop_Invariant
              (Proof_Only => (for all I in 0 .. J => CV.Valid (Ln (I))));
         end loop;
         for I in 0 .. 1 loop
            Gd.Veq (Cx, K, Nb, Unsigned_64 (I + 1), Isblk);
            for J in 0 .. 63 loop
               Gd.Land
                 (Cx, K, Isblk,
                  Var (Item_First + 8 * (64 * I + 63 - J / 8) + J mod 8),
                  Tm);
               Gd.Lor_Exclusive (Cx, K, Ln (J), Tm, S);
               Ln (J) := S;
               pragma Loop_Invariant
                 (Proof_Only =>
                    T.Ok (Cx, K) and then T.Wit (Cx, K)
                    and then T.Kept (E.St'Loop_Entry)
                    and then CV.Valid (Isblk)
                    and then T.All_Valid (Ln));
            end loop;
            pragma Loop_Invariant
              (Proof_Only =>
                 T.Ok (Cx, K) and then T.Wit (Cx, K)
                 and then T.Kept (E.St'Loop_Entry)
                 and then T.All_Valid (Ln));
         end loop;
         for J in 0 .. 63 loop
            Gd.Assert_Is_Bit (Cx, K, Ln (J));
            pragma Loop_Invariant
              (Proof_Only =>
                 T.Ok (Cx, K) and then T.Wit (Cx, K)
                 and then T.Kept (E.St'Loop_Entry)
                 and then T.All_Valid (Ln));
         end loop;
      end Item_Len;

      --  format_element's byte J of slot Slot, 330 to 342, against G,
      --  the byte J of the shifted item: under the comparison Lj
      --  (j < len), bit by bit, eq_reduce of one bit and
      --  assert_implies.
      procedure Assert_Byte
        (Slot, J, Np : Natural; G : Byte_Bits; Lj : Value)
      with Pre  =>
             (Proof_Only =>
                T.Ok (Cx, K) and then T.Wit (Cx, K)
                and then CV.Valid (Lj) and then T.All_Valid (G)
                and then Slot in 2 .. 3 and then Np in 13 .. 18
                and then (if Slot = 2 then Np = 18 else Np = 13)
                and then J <= Np + 63),
           Post =>
             (Proof_Only =>
                T.Ok (Cx, K) and then T.Wit (Cx, K)
                and then T.Kept (E.St'Old))
      is
         A1, B1 : CH.Bit_Vector (0 .. 0) := [others => CV.Zero_Value];
         Want   : Value;
         Same   : Value;
      begin
         for I in Byte_Bits'Range loop
            if J >= Np then
               Want :=
                 (if Slot = 2
                  then Var (CH.X_Id + 8 * (J - Np) + I)
                  else Var (X_Value + 8 * (J - Np) + I));
            else
               Want := Bit (Prefix_Bit (Slot, J, I));
            end if;
            A1 (0) := G (I);
            B1 (0) := Want;
            Gd.Eq_Reduce (Cx, K, 0, 1, A1, B1, Same);
            Gd.Assert_Implies (Cx, K, Lj, Same);
            pragma Loop_Invariant
              (Proof_Only =>
                 T.Ok (Cx, K) and then T.Wit (Cx, K)
                 and then T.Kept (E.St'Loop_Entry));
         end loop;
      end Assert_Byte;

      --  assert_attribute (128, attrb, salted_hashes, oa, salted_len),
      --  392 to 476.
      procedure Assert_Attribute (Salted_Len : CH.Bit_Vector)
      with Pre  =>
             (Proof_Only =>
                T.Ok (Cx, K) and then T.Wit (Cx, K)
                and then Salted_Len'First = 0
                and then Salted_Len'Last = 63
                and then T.All_Valid (Salted_Len)),
           Post =>
             (Proof_Only =>
                T.Ok (Cx, K) and then T.Wit (Cx, K)
                and then T.Kept (E.St'Old))
      is
         Buf  : T.Table_Ptr :=
           new T.Byte_Table'(0 .. 127 => [others => CV.Zero_Value]);
         --  0 .. 2: i1 to i3; 3 .. 6: l (0 .. 3); 7: the length's bits
         --  3 to 14; 8: the constant five.
         Sv   : Len_Ptr :=
           new Len_Table'(0 .. 8 => [others => CV.Zero_Value]);
         Perm : constant Byte_Bits :=
           Byte_At (CH.Public_Count + W_Perm);
         Sh, Ln : Len_Bits;
         Got    : T.Table_Ptr;
         Plen   : Byte_Bits;
         Jb     : Byte_Bits;
         Lj     : Value;
         Mx, Np : Natural;

         function Sv_Ok return Boolean is
           (Sv /= null and then Sv'First = 0 and then Sv'Last = 8
            and then (for all I in Sv'Range => T.All_Valid (Sv (I))))
         with Ghost => Proof_Only;

         function Got_Ok (G : T.Table_Ptr; Mx : Natural) return Boolean
         is (G /= null and then G'First = 0 and then G'Last >= Mx - 1
             and then T.All_Valid (G.all))
         with Ghost => Proof_Only;

         function Buf_Ok return Boolean is
           (Buf /= null and then Buf'First = 0 and then Buf'Last = 127
            and then T.All_Valid (Buf.all))
         with Ghost => Proof_Only;
      begin
         for P in 0 .. 127 loop
            Buf (P) := Byte_At (Item_First + 8 * P);
            pragma Loop_Invariant
              (Proof_Only =>
                 Buf /= null and then Buf'First = 0 and then Buf'Last = 127
                 and then T.All_Valid (Buf.all));
         end loop;
         T.Assert_Bytes_At (Cx, K, Buf.all, 0, [16#D8#, 16#18#, 16#58#]);
         T.Assert_Bytes_At (Cx, K, Buf.all, 4, [0 => 16#A4#]);
         Gd.Vbit (5, Sv (8));
         --  extract_vind (salted_len), 299 to 312.
         for J in 0 .. 63 loop
            if J < 3 or else J >= 15 then
               Gd.Assert0 (Cx, K, Salted_Len (J));
            end if;
            pragma Loop_Invariant
              (Proof_Only =>
                 T.Ok (Cx, K) and then T.Wit (Cx, K)
                 and then T.Kept (E.St'Loop_Entry));
         end loop;
         for J in Len_Bits'Range loop
            Sv (7) (J) := Salted_Len (J + 3);
            pragma Loop_Invariant (Proof_Only => Sv_Ok);
         end loop;
         for S in 0 .. 2 loop
            Sv (S) := Ind (W_Slots + 12 * S);
            pragma Loop_Invariant (Proof_Only => Sv_Ok);
         end loop;
         for S in 0 .. 3 loop
            Sv (3 + S) := Ind (W_Slot_Lengths + 12 * S);
            pragma Loop_Invariant (Proof_Only => Sv_Ok);
         end loop;
         --  The slots contiguous, 418 to 424.
         T.Assert_Sum (Cx, K, Sv (0), Sv (8), Sv (3));
         T.Assert_Sum (Cx, K, Sv (1), Sv (0), Sv (4));
         T.Assert_Sum (Cx, K, Sv (2), Sv (1), Sv (5));
         T.Assert_Sum (Cx, K, Sv (7), Sv (2), Sv (6));

         --  digestID, 427 to 431.
         Mux_Offset (Sv.all, Perm, 0, Sh, Ln);
         T.Shift (Cx, K, Sh, 119, Item_First, 128, Got);
         T.Assert_Bytes_At
           (Cx, K, Got.all, 0,
            [16#68#, 16#64#, 16#69#, 16#67#, 16#65#, 16#73#, 16#74#,
             16#49#, 16#44#]);
         T.Check_Cbor_Length (Cx, K, Got.all, Ln, 9, True);
         Free (Got);

         --  random, 433 to 437.
         Mux_Offset (Sv.all, Perm, 1, Sh, Ln);
         T.Shift (Cx, K, Sh, 119, Item_First, 128, Got);
         T.Assert_Bytes_At
           (Cx, K, Got.all, 0,
            [16#66#, 16#72#, 16#61#, 16#6E#, 16#64#, 16#6F#, 16#6D#]);
         T.Check_Cbor_Length (Cx, K, Got.all, Ln, 7, False);
         Free (Got);

         --  elementIdentifier and elementValue, 439 to 476, each
         --  against format_element, 330 to 342: its prefix, then the
         --  public bytes, up to Mx bytes.
         for Slot in 2 .. 3 loop
            Mux_Offset (Sv.all, Perm, Slot, Sh, Ln);
            T.Shift (Cx, K, Sh, 119, Item_First, 128, Got);
            if Slot = 2 then
               Plen := Byte_At (X_Id_Len);
               Mx := 1 + 17 + 32;
               Np := 1 + 17;
            else
               Plen := Byte_At (X_Value_Len);
               Mx := 1 + 12 + 64;
               Np := 1 + 12;
            end if;
            for J in 0 .. Mx - 1 loop
               Gd.Vbit (Unsigned_64 (J), Jb);
               Gd.Vlt (Cx, K, Jb, Plen, Lj);
               --  A place: the comparison j < len, whatever its length.
               CE.Point (E, Cx, K, Lj);
               Assert_Byte (Slot, J, Np, Got (J), Lj);
               pragma Loop_Invariant
                 (Proof_Only =>
                    T.Ok (Cx, K) and then T.Wit (Cx, K)
                    and then T.Kept (E.St'Loop_Entry)
                    and then Got_Ok (Got, Mx)
                    and then Sv_Ok
                    and then Buf_Ok
                    and then T.All_Valid (Ln)
                    and then T.All_Valid (Plen));
            end loop;
            for J in Byte_Bits'Range loop
               Gd.Assert_Eq (Cx, K, Ln (J), Plen (J));
               pragma Loop_Invariant
                 (Proof_Only =>
                    T.Ok (Cx, K) and then T.Wit (Cx, K)
                    and then T.Kept (E.St'Loop_Entry)
                    and then Got_Ok (Got, Mx)
                    and then Sv_Ok
                    and then Buf_Ok
                    and then T.All_Valid (Ln)
                    and then T.All_Valid (Plen));
            end loop;
            Free (Got);
            pragma Loop_Invariant
              (Proof_Only =>
                 T.Ok (Cx, K) and then T.Wit (Cx, K)
                 and then T.Kept (E.St'Loop_Entry)
                 and then Sv_Ok
                 and then Buf_Ok
                 and then Got = null);
         end loop;
         Free (Buf);
         Free (Sv);
      end Assert_Attribute;

      Cb         : T.Table_Ptr;
      Now        : T.Table_Ptr :=
        new T.Byte_Table'(0 .. 19 => [others => CV.Zero_Value]);
      Mm         : T.Vector_Ptr :=
        new CH.Bit_Vector'(0 .. 255 => CV.Zero_Value);
      Salted_Len : T.Vector_Ptr :=
        new CH.Bit_Vector'(0 .. 63 => CV.Zero_Value);
      Index      : Len_Bits;
      Tags       : constant array (0 .. 2) of Natural :=
        [CH.W_E, W_Dpk_X, W_Dpk_Y];
      --  The records of the dates and of now's bits, stored in Shape at
      --  the end: Check_Index writes Shape.
      Dts        : Date_Recs := [others => No_Date_Rec]
      with Ghost => Proof_Only;
      Nws        : Sh_Table := [others => [others => CV.Zero_Value]]
      with Ghost => Proof_Only;
      --  The status after the five check_index.
      Ix_St      : CE.Status := E.St with Ghost => Proof_Only;
   begin
      for I in 0 .. 19 loop
         Now (I) := Byte_At (X_Now + 8 * I);
         for W in Byte_Bit loop
            Lemma_Same_Value_Refl (Now (I) (W));
            pragma Loop_Invariant
              (Proof_Only =>
                 (for all W2 in 0 .. W =>
                    CV.Same_Value
                      (Now (I) (W2), CV.Var (X_Now + 8 * I + W2))));
         end loop;
         pragma Loop_Invariant
           (Proof_Only =>
              Now /= null and then Now'First = 0 and then Now'Last = 19
              and then T.All_Valid (Now.all));
         pragma Loop_Invariant
           (Proof_Only =>
              (for all I2 in 0 .. I =>
                 (for all W2 in Byte_Bit =>
                    CV.Same_Value
                      (Now (I2) (W2), CV.Var (X_Now + 8 * I2 + W2)))));
      end loop;
      Nws := T.To_Sh (Now.all);
      pragma Assert
        (Proof_Only =>
           (for all I in 0 .. 19 =>
              (for all W in Byte_Bit =>
                 CV.Same_Value (Nws (I) (W), CV.Var (X_Now + 8 * I + W)))));
      Lemma_Now_Intro (Nws);

      --  validFrom, 202 to 208.
      Index := Ind (CH.W_Valid_From);
      Check_Index (0, Index);
      Dts (0).Am := Index;
      Lemma_Same_Vars (Dts (0).Am, Index_Pos (0));
      Lemma_Am_Intro (Dts (0).Am, 0);
      T.Shift (Cx, K, Index, 12 + 20, Mso_First, Mso_Count, Cb);
      Dts (0).Sh := T.Last_Shift;
      Dts (0).Cb := T.To_Sh (Cb.all);
      pragma Assert
        (Proof_Only =>
           (if E.St = CE.Running then
              Shift_Ok (Dts (0).Sh, Dts (0).Am, Date_Count (0),
                        Mso_Count, Mso_First, Cx)
              and then
              (for all I in 0 .. Date_Count (0) - 1 =>
                 (for all W in Byte_Bit =>
                    CV.Same_Value
                      (Dts (0).Cb (I) (W),
                       Dts (0).Sh.Sn (4) (I) (W))))));
      if E.St = CE.Running then
         Lemma_Rows_Intro
           (Dts (0).Am, Dts (0).Sh, Dts (0).Cb, 0, Cx);
      end if;
      T.Assert_Bytes_At (Cx, K, Cb.all, 0, Valid_From_Key);
      Dts (0).Ab := T.Last_Bytes;
      Assert_Leq (Cb.all, 12, Now.all, 0);
      Dts (0).Lq := Last_Leq;
      Free (Cb);
      if E.St = CE.Running then
         Lemma_Date_Intro (Dts (0), 0, Nws, Cx);
      end if;

      --  validUntil, 210 to 216.
      Index := Ind (W_Valid_Until);
      Check_Index (1, Index);
      pragma Assert
        (Proof_Only =>
           (if E.St = CE.Running then
              Index_Ok (Shape.Ix (0), Index_Pos (0), CH.Shape, Cx)
              and then Index_Ok (Shape.Ix (1), Index_Pos (1), CH.Shape, Cx)));
      Dts (1).Am := Index;
      Lemma_Same_Vars (Dts (1).Am, Index_Pos (1));
      Lemma_Am_Intro (Dts (1).Am, 1);
      T.Shift (Cx, K, Index, 13 + 20, Mso_First, Mso_Count, Cb);
      Dts (1).Sh := T.Last_Shift;
      Dts (1).Cb := T.To_Sh (Cb.all);
      pragma Assert
        (Proof_Only =>
           (if E.St = CE.Running then
              Shift_Ok (Dts (1).Sh, Dts (1).Am, Date_Count (1),
                        Mso_Count, Mso_First, Cx)
              and then
              (for all I in 0 .. Date_Count (1) - 1 =>
                 (for all W in Byte_Bit =>
                    CV.Same_Value
                      (Dts (1).Cb (I) (W),
                       Dts (1).Sh.Sn (4) (I) (W))))));
      if E.St = CE.Running then
         Lemma_Rows_Intro
           (Dts (1).Am, Dts (1).Sh, Dts (1).Cb, 1, Cx);
      end if;
      T.Assert_Bytes_At (Cx, K, Cb.all, 0, Valid_Until_Key);
      Dts (1).Ab := T.Last_Bytes;
      Assert_Leq (Now.all, 0, Cb.all, 13);
      Dts (1).Lq := Last_Leq;
      Free (Cb);
      if E.St = CE.Running then
         Lemma_Date_Intro (Dts (1), 1, Nws, Cx);
      end if;
      pragma Assert
        (Proof_Only =>
           (if E.St = CE.Running then
              Date_Ok (Dts (0), 0, Nws, Cx)
              and then Date_Ok (Dts (1), 1, Nws, Cx)));

      --  deviceKeyInfo, 218 to 227.
      Index := Ind (W_Device_Key);
      Check_Index (2, Index);
      pragma Assert
        (Proof_Only =>
           (if E.St = CE.Running then
              Index_Ok (Shape.Ix (0), Index_Pos (0), CH.Shape, Cx)
              and then Index_Ok (Shape.Ix (1), Index_Pos (1), CH.Shape, Cx)
              and then Index_Ok (Shape.Ix (2), Index_Pos (2), CH.Shape, Cx)));
      T.Shift (Cx, K, Index, 33 + 3 + 32 + 32, Mso_First, Mso_Count, Cb);
      T.Assert_Bytes_At
        (Cx, K, Cb.all, 0,
         [16#6D#, 16#64#, 16#65#, 16#76#, 16#69#, 16#63#, 16#65#, 16#4B#,
          16#65#, 16#79#, 16#49#, 16#6E#, 16#66#, 16#6F#, 16#A1#, 16#69#,
          16#64#, 16#65#, 16#76#, 16#69#, 16#63#, 16#65#, 16#4B#, 16#65#,
          16#79#, 16#A4#, 16#01#, 16#02#, 16#20#, 16#01#, 16#21#, 16#58#,
          16#20#]);
      T.Assert_Bytes_At (Cx, K, Cb.all, 65, [16#22#, 16#58#, 16#20#]);
      Assert_Key (CH.Public_Count + W_Dpk_X, Cb.all, 33);
      Assert_Key (CH.Public_Count + W_Dpk_Y, Cb.all, 68);
      Free (Cb);

      --  valueDigests, 229 to 234.
      Index := Ind (W_Value_Digests);
      Check_Index (3, Index);
      pragma Assert
        (Proof_Only =>
           (if E.St = CE.Running then
              Index_Ok (Shape.Ix (0), Index_Pos (0), CH.Shape, Cx)
              and then Index_Ok (Shape.Ix (1), Index_Pos (1), CH.Shape, Cx)
              and then Index_Ok (Shape.Ix (2), Index_Pos (2), CH.Shape, Cx)
              and then Index_Ok (Shape.Ix (3), Index_Pos (3), CH.Shape, Cx)));
      T.Shift (Cx, K, Index, 13, Mso_First, Mso_Count, Cb);
      T.Assert_Bytes_At
        (Cx, K, Cb.all, 0,
         [16#6C#, 16#76#, 16#61#, 16#6C#, 16#75#, 16#65#, 16#44#, 16#69#,
          16#67#, 16#65#, 16#73#, 16#74#, 16#73#]);
      Free (Cb);

      --  The item's digest in the MSO, 258 to 276.
      Index := Ind (CH.W_Digest_Index);
      Check_Index (4, Index);
      Ix_St := E.St;
      Shape.Dt := Dts;
      Shape.Nw := Nws;
      Lemma_Dates_Intro (Shape, Cx, Ix_St = CE.Running);
      pragma Assert
        (Proof_Only =>
           (if Ix_St = CE.Running then
              Shape_Index (Shape, CH.Shape, Cx)
              and then Shape_Dates (Shape, Cx)));
      T.Shift (Cx, K, Index, 2 + 32, Mso_First, Mso_Count, Cb);
      T.Assert_Bytes_At (Cx, K, Cb.all, 0, [16#58#, 16#20#]);
      for J in 0 .. 255 loop
         Mm (J) := Cb (2 + (255 - J) / 8) (J mod 8);
         pragma Loop_Invariant
           (Proof_Only =>
              Mm /= null and then Mm'First = 0 and then Mm'Last = 255
              and then T.All_Valid (Mm.all));
      end loop;
      Free (Cb);
      for J in 0 .. 255 loop
         Gd.Assert_Is_Bit (Cx, K, Mm (J));
         pragma Loop_Invariant
           (Proof_Only =>
              T.Ok (Cx, K) and then T.Wit (Cx, K)
              and then T.Kept (E.St'Loop_Entry)
              and then Mm /= null
              and then Mm'First = 0
              and then Mm'Last = 255
              and then T.All_Valid (Mm.all));
      end loop;
      Item_Digest (Mm.all);
      Item_Len (Salted_Len.all);

      --  The item's fields.
      Assert_Attribute (Salted_Len.all);

      --  The MAC, mdoc_generate_circuit.cc 166 to 169: the tags of e,
      --  dpkx and dpky, each with its two pads.
      for I in 0 .. 2 loop
         T.Verify_Mac
           (Cx, K,
            Var (CH.X_Tags + 2 * I), Var (CH.X_Tags + 2 * I + 1),
            Var (X_Av),
            Var (CH.Public_Count + CH.W_Pads + 2 * I),
            Var (CH.Public_Count + CH.W_Pads + 2 * I + 1),
            CH.Public_Count + Tags (I));
         pragma Loop_Invariant
           (Proof_Only =>
              T.Ok (Cx, K) and then T.Wit (Cx, K)
              and then T.Kept (E.St'Loop_Entry));
      end loop;

      pragma Assert
        (Proof_Only => (if E.St = CE.Running then Ix_St = CE.Running));
      Free (Now);
      Free (Mm);
      Free (Salted_Len);
   end Run;

   -----------
   -- Check --
   -----------

   function Of_Engine (S : CE.Status) return CH.Status is
     (case S is
         when CE.Running                => CH.Accepted,
         when CE.Claim_Too_Large        => CH.Claim_Too_Large,
         when CE.Claim_Too_Deep         => CH.Claim_Too_Deep,
         when CE.Too_Many_Substitutions => CH.Too_Many_Substitutions,
         when CE.Claim_Mismatch         => CH.Claim_Mismatch,
         when CE.Bad_Binding            => CH.Bad_Binding,
         when CE.Not_An_Assertion       => CH.Not_An_Assertion,
         when CE.Bindings_Short         => CH.Bindings_Short);

   procedure Check
     (P  : PC.Packed_Circuit;
      K  : CC.Certificate;
      Cx : CE.Context;
      St : out CH.Status)
   is
      Coef : constant Gadgets.Bits.Coefficients := Gadgets.Bits.Interpolate;
      E    : CE.Engine;
      Lb   : CH.Len_Values;
   begin
      if not CH.Plucker_Ok (Coef) then
         St := CH.Bad_Plucker;
         return;
      end if;
      CE.Start_Run (E);
      CH.Run (Cx, K, E, Lb);
      Run (Cx, K, E, Lb);
      if E.St /= CE.Running then
         St := Of_Engine (E.St);
      elsif not CE.Section_Read (E, K) then
         St := CH.Bindings_Left;
      else
         St := CH.Accepted;
      end if;
      CE.End_Run (E);
   end Check;

   --  The forms and the assertion table, then the check.
   procedure Check_Built
     (P  : PC.Packed_Circuit;
      K  : CC.Certificate;
      St : out CH.Status)
   with
     Global =>
       (In_Out => (CE.Run, CE.Last_Times, CE.Last_Assert, CH.Shape,
                   Shape)),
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
      procedure Free is new Ada.Unchecked_Deallocation
        (Catalogue_Unfolding_GF2_128.Slot_Pool, CF.Pool_Access);
      procedure Free is new Ada.Unchecked_Deallocation
        (Catalogue_Unfolding_GF2_128.Start_Array, CF.Start_Access);
      procedure Free is new Ada.Unchecked_Deallocation
        (CF.Assert_Table, CF.Assert_Access);

      Pool    : CF.Pool_Access;
      Start   : CF.Start_Access;
      Asserts : CF.Assert_Access;
      FSt     : CF.Forms_Status;
   begin
      CF.Build (P, K, Pool, Start, Asserts, FSt);
      if FSt /= CF.Built then
         St := CH.Forms_Too_Large;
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
            Boundary_Ok   => False,
            Catalogue_Run => False,
            Catalogue     => CH.Bindings_Short);
      CR.Read_Packed (Circuit_File, False, No_Pin, P, H, CSt);
      R.Walk.Circuit := CSt;
      if CSt /= Circuit_Status.Ok then
         return;
      end if;
      R.Walk.Id := H.Id;
      R.Boundary_Ok := H.Subfield_Boundary = Subfield_Boundary;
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
         --  inputs and its subfield boundary (ADR 0099, point 10).
         if K.NL = P.Last_Layer + 1 and then P.Ninput = CH.Input_Count
           and then P.Npublic = CH.Public_Count and then R.Boundary_Ok
         then
            Check_Built (P.all, K.all, R.Catalogue);
            R.Catalogue_Run := True;
         end if;
      end if;
      CC.Free (K);
      CR.Free_Packed (P);
   end Check_Files;

end Catalogue_Mso;
