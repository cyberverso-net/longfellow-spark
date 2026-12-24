pragma SPARK_Mode (On);

with Catalogue_Hash.Blocks;
with Catalogue_Hash.Chain;
with Catalogue_Hash.Tail;
with Catalogue_Unfolding_GF2_128;

package body Catalogue_Hash.Theorem is

   package C renames Catalogue_Hash.Chain;
   package T renames Catalogue_Hash.Tail;

   -----------------
   -- Lemma_Facts --
   -----------------

   --  As in the body of Lemma_Hash_Bits, whose postcondition states only
   --  the clause Bits.
   procedure Lemma_Facts
     (P  : PC.Packed_Circuit; K : CC.Certificate; Cx : CE.Context;
      X, W : SA.Element_Array; Wr : SA.Seg_Array;
      V  : out SA.Element_Array)
   is
      Inp : constant SA.Element_Array (0 .. Input_Count - 1) :=
        [for I in 0 .. Input_Count - 1 =>
           (if I < Public_Count then X (I) else W (I - Public_Count))];
   begin
      V := [others => SA.Zero];
      CK.Lemma_Accepts (P, K, Inp, Wr, V);
      --  The variable of input I holds input I.
      pragma Assert
        (for all I in 0 .. Input_Count - 1 =>
           SA.Same (CK.V_At (V, I),
                    SA.W_At (Wr (P.Last_Layer + 1).all, I)));
      pragma Assert
        (for all I in 0 .. Input_Count - 1 =>
           SA.Same (SA.W_At (Wr (P.Last_Layer + 1).all, I),
                    Wr (P.Last_Layer + 1) (I)));
      pragma Assert
        (for all I in 0 .. Input_Count - 1 =>
           SA.Same (CPG.V_At (V, I), CK.V_At (V, I)));
      pragma Assert
        (for all I in 0 .. Input_Count - 1 =>
           SA.Same (CPG.V_At (V, I), Wr (P.Last_Layer + 1) (I)));
      pragma Assert
        (for all I in Public_Count .. Input_Count - 1 =>
           SA.Same (Wr (P.Last_Layer + 1) (I), W (I - Public_Count)));
      pragma Assert
        (for all I in Public_Count .. Input_Count - 1 =>
           SA.Same (CPG.V_At (V, I), W (I - Public_Count)));
      pragma Assert
        (for all I in W'Range =>
           SA.Same (CPG.V_At (V, Public_Count + I), W (I)));
      pragma Assert
        (for all I in 0 .. Public_Count - 1 =>
           SA.Same (Wr (P.Last_Layer + 1) (I), X (I)));
      pragma Assert
        (for all I in 0 .. Public_Count - 1 =>
           SA.Same (CPG.V_At (V, I), X (I)));
      pragma Assert (SA.Same (CPG.V_At (V, 0), SA.One));
      CF.Lemma_Forms_Hold (P, K, Cx.Pool.all, Cx.Start.all, V);
      pragma Assert
        (Catalogue_Unfolding_GF2_128.Forms_Hold
           (Cx.Pool.all, Cx.Start.all, Cx.First, V));
      for I in Cx.Asserts'Range loop
         CF.Lemma_Entry_Zero (P, K, Cx.Asserts (I), V);
         pragma Loop_Invariant
           (for all J in Cx.Asserts'First .. I =>
              SA.Same
                (SA."*" (CF.Meaning_At (Cx.Asserts (J).A, V),
                         CF.Meaning_At (Cx.Asserts (J).B, V)),
                 SA.Zero));
      end loop;
   end Lemma_Facts;

   ---------------------------
   -- Lemma_Hash_Circuit_At --
   ---------------------------

   procedure Lemma_Hash_Circuit_At
     (P  : PC.Packed_Circuit; K : CC.Certificate; Cx : CE.Context;
      Wt : CE.Witness; Sh : Shape_State;
      X, W : SA.Element_Array; Wr : SA.Seg_Array;
      V  : SA.Element_Array)
   is
      --  Lemma_Hash_Bits's own valuation, of which only the clause Bits,
      --  on the inputs alone, is used.
      Vb : SA.Element_Array (0 .. Max_Vars - 1);
   begin
      --  Bits, on the inputs alone.
      Lemma_Hash_Bits (P, K, Cx, Wt, Sh, X, W, Wr, Vb);
      pragma Assert (MH.Bits_In (W, MH.W_E, MH.W_Blocks - MH.W_E));

      --  The run's records from the witness.
      pragma Assert (Run_Shape (Sh, Cx));
      pragma Assert (Catalogue_Hash.Blocks.Shape_Block_Ok (Sh, Cx));
      pragma Assert (Shape_Chain (Sh, Cx));
      pragma Assert (Shape_Zero (Sh, Cx));
      pragma Assert (Shape_Length (Sh, Cx));
      pragma Assert (Plucker_Ok (Gadgets.Bits.Interpolate));

      --  Chain, Zero_Tail and Length.
      C.Lemma_Assert_Hash (Sh, Cx, V, W);
      T.Lemma_Zero_Padding (Sh, Cx, V, W);
      T.Lemma_Extract_Vind (Sh, Cx, V, W);
   end Lemma_Hash_Circuit_At;

   ------------------------
   -- Lemma_Hash_Circuit --
   ------------------------

   procedure Lemma_Hash_Circuit
     (P  : PC.Packed_Circuit; K : CC.Certificate; Cx : CE.Context;
      Wt : CE.Witness; Sh : Shape_State;
      X, W : SA.Element_Array; Wr : SA.Seg_Array;
      V  : out SA.Element_Array)
   is
   begin
      Lemma_Facts (P, K, Cx, X, W, Wr, V);
      Lemma_Hash_Circuit_At (P, K, Cx, Wt, Sh, X, W, Wr, V);
   end Lemma_Hash_Circuit;

end Catalogue_Hash.Theorem;
