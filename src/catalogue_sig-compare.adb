pragma SPARK_Mode (On);

package body Catalogue_Sig.Compare is

   procedure Lemma_Lt_Step
     (Tb : Lt_Table; I0, I1 : Red_Pos; A, B : Bit_Vector; Cx : CE.Context)
   is null;

   procedure Lemma_Lt_Hi_Cells
     (Lo, Hi : Lt_Table; I0, Im, I1 : Red_Pos; C : LC.Lt_Cell;
      J0, J1 : Red_Pos; A, B : Bit_Vector; Cx : CE.Context)
   is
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
     (Lo, Hi : Lt_Table; I0, Im, I1 : Red_Pos; C : LC.Lt_Cell;
      Cx : CE.Context)
   is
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
     (Tb : Lt_Table; I0 : Red_Pos; C : LC.Lt_Cell; A, B : Bit_Vector;
      Cx : CE.Context)
   is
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
     (Lo, Hi : Lt_Table; I0, Im, I1 : Red_Pos; C : LC.Lt_Cell;
      A, B : Bit_Vector; Cx : CE.Context)
   is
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

   procedure Lemma_Lt_Lo
     (Lo, Hi : Lt_Table; I0, Im, I1 : Red_Pos; C : LC.Lt_Cell;
      J0, J1 : Red_Pos; A, B : Bit_Vector; Cx : CE.Context)
   is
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
     (Lo, Hi : Lt_Table; I0, Im, I1 : Red_Pos; C : LC.Lt_Cell;
      J0, J1 : Red_Pos; A, B : Bit_Vector; Cx : CE.Context)
   is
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
              (B_Of (CN.EvalV (A (K), V)) /= B_Of (CN.EvalV (B (K), V)));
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
      C : constant LC.Lt_Cell := Tb (I1) (I0) with Ghost => Proof_Only;
   begin
      if I1 = I0 + 1 then
         LC.Lemma_Leaf_At (C, A (I0), B (I0), Cx, V);
         pragma Assert
           (Eq_Of (A, B, I0, I1, V)
            = (B_Of (CN.EvalV (A (I0), V)) = B_Of (CN.EvalV (B (I0), V))));
         pragma Assert (Eq_Of (A, B, I1, I1, V));
         pragma Assert
           (Lt_At (A, B, I0, I1, V)
            = (not B_Of (CN.EvalV (A (I0), V))
               and then B_Of (CN.EvalV (B (I0), V))));
         pragma Assert (Lt_Of (A, B, I0, I1, V) = Lt_At (A, B, I0, I1, V));
      else
         declare
            Im : constant Red_Pos := Mid (I0, I1);
            Lo : constant LC.Lt_Cell := Tb (Im) (I0) with Ghost => Proof_Only;
            Hi : constant LC.Lt_Cell := Tb (I1) (Im) with Ghost => Proof_Only;
         begin
            Lemma_Lt_At (Tb, I0, Im, A, B, Cx, V);
            Lemma_Lt_At (Tb, Im, I1, A, B, Cx, V);
            Lemma_Lt_Split (A, B, I0, Im, I1, V);
            LC.Lemma_Node_At
              (C, LC.Eq (Lo), LC.Lt (Lo), LC.Eq (Hi), LC.Lt (Hi), Cx, V);
         end;
      end if;
   end Lemma_Lt_At;

   procedure Lemma_Par_Step
     (Tb : Par_Table; I0, I1 : Red_Pos; A : Bit_Vector; Cx : CE.Context)
   is null;

   procedure Lemma_Par_Hi_Cells
     (Lo, Hi : Par_Table; I0, Im, I1 : Red_Pos; C : PC.Par_Cell;
      J0, J1 : Red_Pos; A : Bit_Vector; Cx : CE.Context)
   is
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Par_Leaf_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Par_Node_Ok);
   begin
      --  A cell at a time: as in Lemma_Lt_Hi_Cells. Row I1 of
      --  the merge is Hi's with C at column I0, read in two steps; the
      --  columns here are above I0.
      if J1 /= J0 + 1 then
         declare
            M  : constant Par_Table := Par_Merge (Lo, Hi, I0, Im, I1, C);
            Jm : constant Red_Pos := Mid (J0, J1);
            S  : constant Par_Row := Par_Set (Hi (I1), I0, C);
         begin
            pragma Assert (Jm > Im and then Jm < J1 and then Jm < I1);
            pragma Assert (J0 /= I0 and then Jm /= I0);
            if J1 = I1 then
               pragma Assert
                 (Par_Node_Ok (M (J1) (J0), M (Jm) (J0), M (J1) (Jm), Cx)
                  = Par_Node_Ok (S (J0), M (Jm) (J0), M (J1) (Jm), Cx));
               pragma Assert
                 (Par_Node_Ok (S (J0), M (Jm) (J0), M (J1) (Jm), Cx)
                  = Par_Node_Ok (Hi (J1) (J0), M (Jm) (J0), M (J1) (Jm),
                                Cx));
               pragma Assert
                 (Par_Node_Ok (Hi (J1) (J0), M (Jm) (J0), M (J1) (Jm), Cx)
                  = Par_Node_Ok (Hi (J1) (J0), M (Jm) (J0), S (Jm), Cx));
               pragma Assert
                 (Par_Node_Ok (Hi (J1) (J0), M (Jm) (J0), S (Jm), Cx)
                  = Par_Node_Ok (Hi (J1) (J0), M (Jm) (J0), Hi (J1) (Jm),
                                Cx));
            else
               pragma Assert
                 (Par_Node_Ok (M (J1) (J0), M (Jm) (J0), M (J1) (Jm), Cx)
                  = Par_Node_Ok (Hi (J1) (J0), M (Jm) (J0), M (J1) (Jm),
                                Cx));
               pragma Assert
                 (Par_Node_Ok (Hi (J1) (J0), M (Jm) (J0), M (J1) (Jm), Cx)
                  = Par_Node_Ok (Hi (J1) (J0), M (Jm) (J0), Hi (J1) (Jm),
                                Cx));
            end if;
            pragma Assert
              (Par_Node_Ok (Hi (J1) (J0), M (Jm) (J0), Hi (J1) (Jm), Cx)
               = Par_Node_Ok (Hi (J1) (J0), Hi (Jm) (J0), Hi (J1) (Jm),
                             Cx));
         end;
      end if;
   end Lemma_Par_Hi_Cells;

   procedure Lemma_Par_Node_Cells
     (Lo, Hi : Par_Table; I0, Im, I1 : Red_Pos; C : PC.Par_Cell;
      Cx : CE.Context)
   is
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Par_Leaf_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Par_Node_Ok);
   begin
      --  A cell at a time, as in Lemma_Par_Hi_Cells.
      pragma Assert
        (Par_Node_Ok
           (Par_Merge (Lo, Hi, I0, Im, I1, C) (I1) (I0),
            Par_Merge (Lo, Hi, I0, Im, I1, C) (Im) (I0),
            Par_Merge (Lo, Hi, I0, Im, I1, C) (I1) (Im), Cx)
         = Par_Node_Ok
             (C, Par_Merge (Lo, Hi, I0, Im, I1, C) (Im) (I0),
              Par_Merge (Lo, Hi, I0, Im, I1, C) (I1) (Im), Cx));
      pragma Assert
        (Par_Node_Ok
           (C, Par_Merge (Lo, Hi, I0, Im, I1, C) (Im) (I0),
            Par_Merge (Lo, Hi, I0, Im, I1, C) (I1) (Im), Cx)
         = Par_Node_Ok
             (C, Lo (Im) (I0), Par_Merge (Lo, Hi, I0, Im, I1, C) (I1) (Im),
              Cx));
      --  Row I1 of the merge is Hi's with C at column I0; Im is not I0.
      pragma Assert (Im /= I0);
      pragma Assert
        (Par_Node_Ok
           (C, Lo (Im) (I0), Par_Merge (Lo, Hi, I0, Im, I1, C) (I1) (Im),
            Cx)
         = Par_Node_Ok
             (C, Lo (Im) (I0), Par_Set (Hi (I1), I0, C) (Im), Cx));
      pragma Assert
        (Par_Node_Ok
           (C, Lo (Im) (I0), Par_Set (Hi (I1), I0, C) (Im), Cx)
         = Par_Node_Ok (C, Lo (Im) (I0), Hi (I1) (Im), Cx));
   end Lemma_Par_Node_Cells;

   procedure Lemma_Par_Leaf
     (Tb : Par_Table; I0 : Red_Pos; C : PC.Par_Cell; A : Bit_Vector;
      Cx : CE.Context)
   is
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Par_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Par_Leaf_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Par_Node_Ok);
   begin
      Lemma_Par_Step (Par_Put (Tb, I0, I0 + 1, C), I0, I0 + 1, A, Cx);
   end Lemma_Par_Leaf;

   procedure Lemma_Par_Node
     (Lo, Hi : Par_Table; I0, Im, I1 : Red_Pos; C : PC.Par_Cell;
      A : Bit_Vector; Cx : CE.Context)
   is
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Par_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Par_Leaf_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Par_Node_Ok);
   begin
      Lemma_Par_Lo (Lo, Hi, I0, Im, I1, C, I0, Im, A, Cx);
      Lemma_Par_Hi (Lo, Hi, I0, Im, I1, C, Im, I1, A, Cx);
      Lemma_Par_Node_Cells (Lo, Hi, I0, Im, I1, C, Cx);
      Lemma_Par_Step (Par_Merge (Lo, Hi, I0, Im, I1, C), I0, I1, A, Cx);
   end Lemma_Par_Node;

   procedure Lemma_Par_Lo
     (Lo, Hi : Par_Table; I0, Im, I1 : Red_Pos; C : PC.Par_Cell;
      J0, J1 : Red_Pos; A : Bit_Vector; Cx : CE.Context)
   is
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Par_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Par_Leaf_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Par_Node_Ok);
   begin
      if J1 /= J0 + 1 then
         Lemma_Par_Lo (Lo, Hi, I0, Im, I1, C, J0, Mid (J0, J1), A, Cx);
         Lemma_Par_Lo (Lo, Hi, I0, Im, I1, C, Mid (J0, J1), J1, A, Cx);
      end if;
      Lemma_Par_Step (Lo, J0, J1, A, Cx);
      Lemma_Par_Step (Par_Merge (Lo, Hi, I0, Im, I1, C), J0, J1, A, Cx);
   end Lemma_Par_Lo;

   procedure Lemma_Par_Hi
     (Lo, Hi : Par_Table; I0, Im, I1 : Red_Pos; C : PC.Par_Cell;
      J0, J1 : Red_Pos; A : Bit_Vector; Cx : CE.Context)
   is
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Par_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Par_Leaf_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Par_Node_Ok);
   begin
      if J1 /= J0 + 1 then
         Lemma_Par_Hi (Lo, Hi, I0, Im, I1, C, J0, Mid (J0, J1), A, Cx);
         Lemma_Par_Hi (Lo, Hi, I0, Im, I1, C, Mid (J0, J1), J1, A, Cx);
      end if;
      Lemma_Par_Hi_Cells (Lo, Hi, I0, Im, I1, C, J0, J1, A, Cx);
      Lemma_Par_Step (Hi, J0, J1, A, Cx);
      Lemma_Par_Step (Par_Merge (Lo, Hi, I0, Im, I1, C), J0, J1, A, Cx);
   end Lemma_Par_Hi;

   procedure Lemma_Par_Split
     (A : Bit_Vector; I0, Im, I1 : Red_Pos; V : SA.Element_Array)
   is
   begin
      if I1 > Im then
         Lemma_Par_Split (A, I0, Im, I1 - 1, V);
      end if;
   end Lemma_Par_Split;

   procedure Lemma_Par_At
     (Tb : Par_Table; I0, I1 : Red_Pos; A : Bit_Vector; Cx : CE.Context;
      V : SA.Element_Array)
   is
      C : constant PC.Par_Cell := Tb (I1) (I0) with Ghost => Proof_Only;
   begin
      if I1 = I0 + 1 then
         PC.Lemma_Leaf_At (C, A (I0), V);
         pragma Assert
           (Par_Of (A, I0, I1, V) = B_Of (CN.EvalV (A (I0), V)));
      else
         declare
            Im : constant Red_Pos := Mid (I0, I1);
         begin
            Lemma_Par_At (Tb, I0, Im, A, Cx, V);
            Lemma_Par_At (Tb, Im, I1, A, Cx, V);
            Lemma_Par_Split (A, I0, Im, I1, V);
            PC.Lemma_Node_At
              (C, PC.R (Tb (Im) (I0)), PC.R (Tb (I1) (Im)), Cx, V);
         end;
      end if;
   end Lemma_Par_At;

end Catalogue_Sig.Compare;
