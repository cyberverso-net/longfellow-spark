pragma SPARK_Mode (On);

with Catalogue_Hash.Blocks;
with Catalogue_Hash.Chain;
with Catalogue_Hash.Tail;
with Catalogue_Unfolding_GF2_128;

package body Catalogue_Hash.Theorem is

   package C renames Catalogue_Hash.Chain;
   package T renames Catalogue_Hash.Tail;

   --  The valuation of the walk's lemma for the evaluation: the facts of
   --  the walk hold at V, and the variable of private input I holds
   --  W (I). As in the body of Lemma_Hash_Bits, whose postcondition
   --  states only the clause Bits.
   procedure Lemma_Facts
     (P  : PC.Packed_Circuit; K : CC.Certificate; Cx : CE.Context;
      X, W : SA.Element_Array; Wr : SA.Seg_Array;
      V  : out SA.Element_Array)
   with
     Global => null,
     Pre    =>
       PC.Valid (P) and then SA.Well_Formed (PC.Expand (P))
       and then CK.Accepts (P, K)
       and then CE.Context_Ok (Cx)
       and then Forms_Of (P, K, Cx)
       and then Evaluated_Ok (P, X, W, Wr)
       and then V'First = 0 and then V'Length = Max_Vars,
     Post   =>
       Facts_At (Cx, V)
       and then W'First = 0 and then W'Last = MH.Private_Count - 1
       and then C.W_Is_V (W, V);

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
      --  Bits, on the inputs alone.
      Lemma_Hash_Bits (P, K, Cx, Wt, Sh, X, W, Wr, V);
      pragma Assert (MH.Bits_In (W, MH.W_E, MH.W_Blocks - MH.W_E));

      --  The valuation, and the run's records from the witness.
      Lemma_Facts (P, K, Cx, X, W, Wr, V);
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
   end Lemma_Hash_Circuit;

end Catalogue_Hash.Theorem;
