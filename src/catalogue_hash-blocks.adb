pragma SPARK_Mode (On);

with Field_GF2_128.Laws;

package body Catalogue_Hash.Blocks is

   --  Zero is not one, and one plus one is zero (as in the body of
   --  Catalogue_Hash, whose lemma the child does not see).
   procedure Lemma_Zero_One
   with Global => null,
        Post => not SA.Same (SA.Zero, SA.One)
                and then SA.Same (SA."+" (SA.One, SA.One), SA.Zero);

   procedure Lemma_Zero_One is
   begin
      pragma Assert (GF2_128.Zero /= GF2_128.One);
      Field_GF2_128.Laws.Lemma_Not_Same (GF2_128.Zero, GF2_128.One);
      SA.Lemma_Ops_Def (SA.One, SA.One);
      pragma Assert (GF2_128.Add (GF2_128.One, GF2_128.One) = GF2_128.Zero);
      Field_GF2_128.Laws.Lemma_Same
        (GF2_128.Add (GF2_128.One, GF2_128.One), GF2_128.Zero);
   end Lemma_Zero_One;

   --  Zero times B and one times B, on the model's product.
   procedure Lemma_Mul_Bit (A, B : SA.Element)
   with Global => null,
        Pre  => Is_B (A),
        Post => SA.Same (G.Mul (A, B),
                         (if B_Of (A) then B else SA.Zero));

   procedure Lemma_Mul_Bit (A, B : SA.Element) is
   begin
      SA.Lemma_Ops_Def (A, B);
      SA.Lemma_Mul_Comm (A, B);
      if B_Of (A) then
         SA.Lemma_Mul_One (B);
      else
         SA.RL.Lemma_Mul_Zero (B);
      end if;
   end Lemma_Mul_Bit;

   --  A plus B on bits, on the model's sum.
   procedure Lemma_Add_Bit (A, B : SA.Element)
   with Global => null,
        Pre  => Is_B (A),
        Post => SA.Same (G.Add (A, B),
                         (if B_Of (A) then SA."+" (SA.One, B) else B));

   procedure Lemma_Add_Bit (A, B : SA.Element) is
   begin
      SA.Lemma_Ops_Def (A, B);
      if not B_Of (A) then
         SA.RL.Lemma_Zero_Add (B);
      end if;
   end Lemma_Add_Bit;

   --------------------
   -- Lemma_Ch_Model --
   --------------------

   procedure Lemma_Ch_Model (A, B, C, R : SA.Element) is
   begin
      Lemma_Zero_One;
      Lemma_Mul_Bit (A, B);
      Lemma_Add_Bit (A, SA.One);
      SA.Lemma_Ops_Def (SA.One, A);
      SA.Lemma_Add_Comm (SA.One, A);
      if B_Of (A) then
         --  1 + a is zero: b + 0 c.
         pragma Assert (SA.Same (G.Not_Bit (A), SA.Zero));
         Lemma_Mul_Bit (G.Not_Bit (A), C);
         SA.Lemma_Ops_Def (B, SA.Zero);
         SA.Lemma_Add_Zero (B);
         pragma Assert (SA.Same (G.Ch_Bit (A, B, C), B));
      else
         --  1 + a is one: 0 + c.
         SA.Lemma_Add_Zero (SA.One);
         pragma Assert (SA.Same (G.Not_Bit (A), SA.One));
         Lemma_Mul_Bit (G.Not_Bit (A), C);
         SA.Lemma_Ops_Def (SA.Zero, C);
         SA.RL.Lemma_Zero_Add (C);
         pragma Assert (SA.Same (G.Ch_Bit (A, B, C), C));
      end if;
   end Lemma_Ch_Model;

   ---------------------
   -- Lemma_Maj_Model --
   ---------------------

   procedure Lemma_Maj_Model (A, B, C, R : SA.Element) is
      AB : constant SA.Element := G.Add (A, B);
   begin
      Lemma_Zero_One;
      Lemma_Mul_Bit (A, B);
      Lemma_Add_Bit (A, B);
      if B_Of (A) = B_Of (B) then
         --  a + b is zero: a b + 0 c, and a b is a.
         pragma Assert (SA.Same (AB, SA.Zero));
         Lemma_Mul_Bit (AB, C);
         SA.Lemma_Ops_Def (G.Mul (A, B), SA.Zero);
         SA.Lemma_Add_Zero (G.Mul (A, B));
         pragma Assert (SA.Same (G.Maj_Bit (A, B, C), A));
      else
         --  a + b is one and a b is zero: 0 + c.
         SA.Lemma_Add_Zero (SA.One);
         pragma Assert (SA.Same (AB, SA.One));
         Lemma_Mul_Bit (AB, C);
         SA.Lemma_Ops_Def (SA.Zero, C);
         SA.RL.Lemma_Zero_Add (C);
         pragma Assert (SA.Same (G.Maj_Bit (A, B, C), C));
      end if;
   end Lemma_Maj_Model;

   --  One bit of Lemma_Xor3_At.
   procedure Lemma_Xor3_Bit
     (Q  : Xor3_Rec; X : Word; R1, R2, R3 : Natural; Shr : Boolean;
      W  : Word; V : SA.Element_Array; I : Gadgets.Bit_Index)
   with Global => null,
        Pre  => CVG.Model_Fits
                and then R1 < 32 and then R2 < 32 and then R3 < 32
                and then Xor3_Ok (Q, X, R1, R2, R3, Shr, W),
        Post => SA.Same
                  (Word_At (W, V) (I),
                   G.Xor3 (G.Rotr (Word_At (X, V), R1, I),
                           G.Rotr (Word_At (X, V), R2, I),
                           Xor3_Third (Word_At (X, V), R3, Shr, I)));

   procedure Lemma_Xor3_Bit
     (Q  : Xor3_Rec; X : Word; R1, R2, R3 : Natural; Shr : Boolean;
      W  : Word; V : SA.Element_Array; I : Gadgets.Bit_Index)
   is
      A  : constant SA.Element := CVG.EvalV (X ((I + R1) mod 32), V);
      B  : constant SA.Element := CVG.EvalV (X ((I + R2) mod 32), V);
      C  : constant SA.Element := CVG.EvalV (Xor3_C (X, R3, Shr, I), V);
      QI : constant SA.Element := CVG.EvalV (Q (I), V);
   begin
      CVG.Lemma_Sum (Q (I), X ((I + R1) mod 32), X ((I + R2) mod 32), V);
      SA.Lemma_Ops_Def (A, B);
      pragma Assert (SA.Same (QI, G.Add (A, B)));
      CVG.Lemma_Sum (W (I), Q (I), Xor3_C (X, R3, Shr, I), V);
      SA.Lemma_Ops_Def (QI, C);
      pragma Assert
        (SA.Same (CVG.EvalV (W (I), V), G.Add (G.Add (A, B), C)));
      if Shr and then I + R3 >= 32 then
         CVG.Lemma_Const_Value (CVG.Const (SA.Zero), V);
         pragma Assert (SA.Same (C, SA.Zero));
      end if;
      pragma Assert (SA.Same (C, Xor3_Third (Word_At (X, V), R3, Shr, I)));
      pragma Assert (SA.Same (A, G.Rotr (Word_At (X, V), R1, I)));
      pragma Assert (SA.Same (B, G.Rotr (Word_At (X, V), R2, I)));
   end Lemma_Xor3_Bit;

   -------------------
   -- Lemma_Xor3_At --
   -------------------

   procedure Lemma_Xor3_At
     (Q  : Xor3_Rec; X : Word; R1, R2, R3 : Natural; Shr : Boolean;
      W  : Word; V : SA.Element_Array)
   is
   begin
      for I in Gadgets.Bit_Index loop
         Lemma_Xor3_Bit (Q, X, R1, R2, R3, Shr, W, V, I);
         pragma Loop_Invariant
           (for all J in 0 .. I =>
              SA.Same
                (Word_At (W, V) (J),
                 G.Xor3 (G.Rotr (Word_At (X, V), R1, J),
                         G.Rotr (Word_At (X, V), R2, J),
                         Xor3_Third (Word_At (X, V), R3, Shr, J))));
      end loop;
   end Lemma_Xor3_At;

   --------------------
   -- Lemma_Sched_At --
   --------------------

   procedure Lemma_Sched_At
     (R : Sched_Rec; Cx : CE.Context; V : SA.Element_Array)
   is
   begin
      --  The add at V is the product of the four words' elements, in a
      --  row, as the model's Product_Upto takes it.
      Lemma_Add_At (R.Ad, 0, 4, R.L, Cx, V);
      Lemma_Tree_Row (Encodes_Of (R.L, V), 0, 4);
      Lemma_Product_Row (R.L, V, 4);
      CVG.Lemma_EvalV_Cong (R.Ad (4) (0).R, R.Sm, V);
      --  So assert_eqmod's assertion is the model's, zero.
      Lemma_Eqmod_Grouping
        (R.Eq, R.Outw, R.Sm, 4, List_At (R.L, V), Cx, V);
      --  The two sigmas.
      Lemma_Xor3_At (R.Q1, R.In2, 17, 19, 10, True, R.L (0), V);
      Lemma_Xor3_At (R.Q2, R.In15, 7, 18, 3, True, R.L (2), V);
   end Lemma_Sched_At;

   ---------------------
   -- Lemma_Row_Agree --
   ---------------------

   procedure Lemma_Row_Agree (F1, F2 : Factor_Array; I0, I1 : Fac_Pos) is
   begin
      if I1 > I0 then
         Lemma_Row_Agree (F1, F2, I0, I1 - 1);
      end if;
   end Lemma_Row_Agree;

   --------------------
   -- Lemma_Round_At --
   --------------------

   procedure Lemma_Round_At
     (R : Round_Rec; Cx : CE.Context; V : SA.Element_Array)
   is
      E  : constant Word_Array := E_Terms (R);
      A  : constant Word_Array := A_Terms (R);
      FL : constant Factor_Array := Encodes_Of (R.L, V);
      FE : constant Factor_Array := Encodes_Of (E, V);
      FA : constant Factor_Array := Encodes_Of (A, V);
      X  : GF2_128.Element;
   begin
      --  Sigma_1 (e) and Sigma_0 (a).
      Lemma_Xor3_At (R.Q1, R.Sv (4), 6, 11, 25, False, R.L (1), V);
      Lemma_Xor3_At (R.Q0, R.Sv (0), 2, 13, 22, False, R.S0, V);

      --  Ch (e, f, g) and Maj (a, b, c), bit by bit.
      for I in Gadgets.Bit_Index loop
         Lemma_Ch_At (R.Chs (I), R.Sv (4) (I), R.Sv (5) (I), R.Sv (6) (I),
                      R.L (2) (I), Cx, V);
         Lemma_Ch_Model
           (CVG.EvalV (R.Sv (4) (I), V), CVG.EvalV (R.Sv (5) (I), V),
            CVG.EvalV (R.Sv (6) (I), V), CVG.EvalV (R.L (2) (I), V));
         Lemma_Maj_At (R.Mjs (I), R.Sv (0) (I), R.Sv (1) (I), R.Sv (2) (I),
                       R.Mj (I), Cx, V);
         Lemma_Maj_Model
           (CVG.EvalV (R.Sv (0) (I), V), CVG.EvalV (R.Sv (1) (I), V),
            CVG.EvalV (R.Sv (2) (I), V), CVG.EvalV (R.Mj (I), V));
         pragma Loop_Invariant
           (for all J in 0 .. I =>
              SA.Same (Word_At (R.L (2), V) (J),
                       G.Ch_Form (Word_At (R.Sv (4), V),
                                  Word_At (R.Sv (5), V),
                                  Word_At (R.Sv (6), V)) (J))
              and then
              SA.Same (Word_At (R.Mj, V) (J),
                       G.Maj_Form (Word_At (R.Sv (0), V),
                                   Word_At (R.Sv (1), V),
                                   Word_At (R.Sv (2), V)) (J)));
      end loop;

      --  t1: the add of its five words, in a row.
      Lemma_Add_At (R.Ad, 0, 5, R.L, Cx, V);
      Lemma_Tree_Row (FL, 0, 5);
      CVG.Lemma_EvalV_Cong (R.Ad (5) (0).R, R.T1, V);
      X := Row_Prod (FL, 0, 5);
      pragma Assert (SA.Same (CVG.EvalV (R.T1, V), X));

      --  The elements of d, Sigma_0 (a) and Maj (a, b, c).
      Lemma_Afe_Word (R.Afd, R.Sv (3), Cx, V);
      CVG.Lemma_EvalV_Cong (R.Afd (32) (0).R, R.Vd, V);
      Lemma_Afe_Word (R.Af0, R.S0, Cx, V);
      CVG.Lemma_EvalV_Cong (R.Af0 (32) (0).R, R.V0, V);
      Lemma_Afe_Word (R.Afm, R.Mj, Cx, V);
      CVG.Lemma_EvalV_Cong (R.Afm (32) (0).R, R.Vm, V);

      --  The three products.
      CE.Lemma_Times_At (R.Tm2, Cx, V);
      CVG.Lemma_EvalV_Cong (R.Tm2.X, R.V0, V);
      CVG.Lemma_EvalV_Cong (R.Tm2.Y, R.Vm, V);
      CVG.Lemma_EvalV_Cong (R.Tm2.R, R.T2, V);
      CE.Lemma_Times_At (R.Tme, Cx, V);
      CVG.Lemma_EvalV_Cong (R.Tme.X, R.T1, V);
      CVG.Lemma_EvalV_Cong (R.Tme.Y, R.Vd, V);
      CVG.Lemma_EvalV_Cong (R.Tme.R, R.Pe, V);
      CE.Lemma_Times_At (R.Tma, Cx, V);
      CVG.Lemma_EvalV_Cong (R.Tma.X, R.T1, V);
      CVG.Lemma_EvalV_Cong (R.Tma.Y, R.T2, V);
      CVG.Lemma_EvalV_Cong (R.Tma.R, R.Pa, V);

      --  e: t1 times d is the model's product of E_Words.
      Lemma_Product_Row (E, V, 6);
      Lemma_Row_Agree (FE, FL, 0, 5);
      SA.Lemma_Ops_Def (X, FE (5));
      pragma Assert (SA.Same (CVG.EvalV (R.Pe, V),
                              Gadgets.Words.Product_Upto
                                (List_At (E, V), 6)));
      Lemma_Eqmod_Grouping (R.Eqe, R.Oe, R.Pe, 6, List_At (E, V), Cx, V);

      --  a: t1 times (Sigma_0 (a) times Maj) is the model's product of
      --  A_Words, by associativity.
      Lemma_Product_Row (A, V, 7);
      Lemma_Row_Agree (FA, FL, 0, 5);
      SA.Lemma_Ops_Def (FA (5), FA (6));
      SA.Lemma_Ops_Def (X, SA."*" (FA (5), FA (6)));
      SA.Lemma_Ops_Def (X, FA (5));
      SA.Lemma_Ops_Def (SA."*" (X, FA (5)), FA (6));
      SA.Lemma_Mul_Assoc (X, FA (5), FA (6));
      pragma Assert (SA.Same (CVG.EvalV (R.Pa, V),
                              Gadgets.Words.Product_Upto
                                (List_At (A, V), 7)));
      Lemma_Eqmod_Grouping (R.Eqa, R.Oa, R.Pa, 7, List_At (A, V), Cx, V);
   end Lemma_Round_At;

   --------------------
   -- Lemma_Final_At --
   --------------------

   procedure Lemma_Final_At
     (R : Final_Rec; Cx : CE.Context; V : SA.Element_Array)
   is
      F  : constant Word_Array := F_Terms (R);
      FF : constant Factor_Array := Encodes_Of (F, V);
   begin
      Lemma_Afe_Word (R.AfH, R.Hi, Cx, V);
      CVG.Lemma_EvalV_Cong (R.AfH (32) (0).R, R.Vh, V);
      Lemma_Afe_Word (R.AfS, R.Si, Cx, V);
      CVG.Lemma_EvalV_Cong (R.AfS (32) (0).R, R.Vs, V);
      CE.Lemma_Times_At (R.Tm, Cx, V);
      CVG.Lemma_EvalV_Cong (R.Tm.X, R.Vh, V);
      CVG.Lemma_EvalV_Cong (R.Tm.Y, R.Vs, V);
      CVG.Lemma_EvalV_Cong (R.Tm.R, R.P, V);
      --  The model's product of the two words: (1 h) s.
      Lemma_Product_Row (F, V, 2);
      SA.Lemma_Ops_Def (SA.One, FF (0));
      SA.Lemma_Mul_Comm (SA.One, FF (0));
      SA.Lemma_Mul_One (FF (0));
      SA.Lemma_Ops_Def (FF (0), FF (1));
      pragma Assert (SA.Same (CVG.EvalV (R.P, V),
                              Gadgets.Words.Product_Upto
                                (List_At (F, V), 2)));
      Lemma_Eqmod_Grouping (R.Eq, R.Outw, R.P, 2, List_At (F, V), Cx, V);
   end Lemma_Final_At;

   ------------------------
   -- Lemma_Same_Word_At --
   ------------------------

   procedure Lemma_Same_Word_At (A, B : Word; V : SA.Element_Array) is
   begin
      for J in Gadgets.Bit_Index loop
         CVG.Lemma_EvalV_Cong (A (J), B (J), V);
         pragma Loop_Invariant
           (for all K in 0 .. J =>
              SA.Same (Word_At (A, V) (K), Word_At (B, V) (K)));
      end loop;
   end Lemma_Same_Word_At;

   ---------------------
   -- Lemma_W_Port_At --
   ---------------------

   procedure Lemma_W_Port_At
     (Tw : Trace_Recs; Bk : Block_Index; I : Natural; V : SA.Element_Array)
   is null;

   ---------------------
   -- Lemma_S_Port_At --
   ---------------------

   procedure Lemma_S_Port_At
     (Tw : Trace_Recs; Hw : H0_Recs; Bk : Block_Index; T : Natural;
      P  : State_Word; V : SA.Element_Array)
   is null;

   ---------------------
   -- Lemma_K_Port_At --
   ---------------------

   procedure Lemma_K_Port_At (T : Round_Index; V : SA.Element_Array) is
      K : constant Word := K_Port (T);
      C : constant Interfaces.Unsigned_32 := Sha256.Round_Constant (T);
      use type Interfaces.Unsigned_32;
   begin
      for J in Gadgets.Bit_Index loop
         CVG.Lemma_Const_Value (K (J), V);
         pragma Assert
           (Bit_Set (Interfaces.Unsigned_64 (C), J)
            = ((Interfaces.Shift_Right (C, J) and 1) = 1));
         pragma Loop_Invariant
           (for all I in 0 .. J =>
              SA.Same (Word_At (K, V) (I), Gadgets.Bits_Of (C) (I)));
      end loop;
   end Lemma_K_Port_At;

   ---------------------
   -- Lemma_List_Same --
   ---------------------

   procedure Lemma_List_Same (L1, L2 : Gadgets.Words.Word_List) is
   begin
      for J in Gadgets.Words.Term_Index loop
         for I in Gadgets.Bit_Index loop
            Field_GF2_128.Laws.Lemma_Same (L1 (J) (I), L2 (J) (I));
            pragma Loop_Invariant
              (for all K in 0 .. I => SA.Same (L1 (J) (K), L2 (J) (K)));
         end loop;
         pragma Loop_Invariant
           (for all J2 in 0 .. J => Same_Bits (L1 (J2), L2 (J2)));
      end loop;
   end Lemma_List_Same;

   ---------------------------
   -- Lemma_Assertion_Agree --
   ---------------------------

   procedure Lemma_Encode_Agree
     (W1, W2 : Gadgets.Word_Bits; N : Gadgets.Bit_Count)
   with Global => null,
        Pre  => (for all I in 0 .. N - 1 => SA.Same (W1 (I), W2 (I))),
        Post => SA.Same (Gadgets.Words.Encode_Upto (W1, N),
                         Gadgets.Words.Encode_Upto (W2, N)),
        Subprogram_Variant => (Decreases => N);

   procedure Lemma_Encode_Agree
     (W1, W2 : Gadgets.Word_Bits; N : Gadgets.Bit_Count) is
   begin
      if N > 0 then
         Lemma_Encode_Agree (W1, W2, N - 1);
      end if;
   end Lemma_Encode_Agree;

   procedure Lemma_Product_Agree
     (L1, L2 : Gadgets.Words.Word_List; N : Gadgets.Words.Term_Upto)
   with Global => null,
        Pre  => (for all J in 0 .. N - 1 => Same_Bits (L1 (J), L2 (J))),
        Post => SA.Same (Gadgets.Words.Product_Upto (L1, N),
                         Gadgets.Words.Product_Upto (L2, N)),
        Subprogram_Variant => (Decreases => N);

   procedure Lemma_Product_Agree
     (L1, L2 : Gadgets.Words.Word_List; N : Gadgets.Words.Term_Upto) is
   begin
      if N > 0 then
         Lemma_Product_Agree (L1, L2, N - 1);
         Lemma_Encode_Agree (L1 (N - 1), L2 (N - 1), 32);
      end if;
   end Lemma_Product_Agree;

   procedure Lemma_Assertion_Upto_Agree
     (L1, L2 : Gadgets.Words.Word_List; K : Gadgets.Words.Term_Count;
      A1, A2 : Gadgets.Word_Bits; N : Gadgets.Words.Term_Upto)
   with Global => null,
        Pre  => SA.Same (Gadgets.Words.Product_Upto (L1, K),
                         Gadgets.Words.Product_Upto (L2, K))
                and then SA.Same (Gadgets.Words.Encode (A1),
                                  Gadgets.Words.Encode (A2)),
        Post => SA.Same (Gadgets.Words.Assertion_Upto (L1, K, A1, N),
                         Gadgets.Words.Assertion_Upto (L2, K, A2, N)),
        Subprogram_Variant => (Decreases => N);

   procedure Lemma_Assertion_Upto_Agree
     (L1, L2 : Gadgets.Words.Word_List; K : Gadgets.Words.Term_Count;
      A1, A2 : Gadgets.Word_Bits; N : Gadgets.Words.Term_Upto) is
   begin
      if N > 0 then
         Lemma_Assertion_Upto_Agree (L1, L2, K, A1, A2, N - 1);
      end if;
   end Lemma_Assertion_Upto_Agree;

   procedure Lemma_Same_Upto
     (L1, L2 : Gadgets.Words.Word_List; K : Gadgets.Words.Term_Upto)
   with Global => null,
        Pre  => Same_Upto (L1, L2, K),
        Post => (for all J in 0 .. K - 1 => Same_Bits (L1 (J), L2 (J))),
        Subprogram_Variant => (Decreases => K);

   procedure Lemma_Same_Upto
     (L1, L2 : Gadgets.Words.Word_List; K : Gadgets.Words.Term_Upto) is
   begin
      if K > 0 then
         Lemma_Same_Upto (L1, L2, K - 1);
      end if;
   end Lemma_Same_Upto;

   procedure Lemma_Assertion_Agree
     (L1, L2 : Gadgets.Words.Word_List; K : Gadgets.Words.Term_Count;
      A1, A2 : Gadgets.Word_Bits) is
   begin
      Lemma_Same_Upto (L1, L2, K);
      Lemma_Product_Agree (L1, L2, K);
      Lemma_Encode_Agree (A1, A2, 32);
      Lemma_Assertion_Upto_Agree (L1, L2, K, A1, A2, K);
   end Lemma_Assertion_Agree;

   -----------------------
   -- Lemma_Sched_Words --
   -----------------------

   procedure Lemma_Sched_Words
     (R  : Sched_Rec; Tw : Trace_Recs; Bk : Block_Index; I : Sched_Index;
      Cx : CE.Context; V : SA.Element_Array)
   is
      M : G.Message_Bits;
      X : G.Block_Witness;
   begin
      Lemma_Sched_At (R, Cx, V);
      M := Block_M (Bk, V);
      X := Block_X (Tw, Bk, V);
      Lemma_Same_Word_At (R.In2, W_Port (Tw, Bk, I - 2), V);
      Lemma_W_Port_At (Tw, Bk, I - 2, V);
      Lemma_Same_Word_At (R.L (1), W_Port (Tw, Bk, I - 7), V);
      Lemma_W_Port_At (Tw, Bk, I - 7, V);
      Lemma_Same_Word_At (R.In15, W_Port (Tw, Bk, I - 15), V);
      Lemma_W_Port_At (Tw, Bk, I - 15, V);
      Lemma_Same_Word_At (R.L (3), W_Port (Tw, Bk, I - 16), V);
      Lemma_W_Port_At (Tw, Bk, I - 16, V);
      Lemma_Same_Word_At (R.Outw, W_Port (Tw, Bk, I), V);
      pragma Assert (Same_Bits (Word_At (R.Outw, V), X.W (I)));
      pragma Assert
        (Same_Bits (Word_At (R.L (0), V),
                    G.Small_1_Form (G.W_Bits (M, X, I - 2))));
      pragma Assert
        (Same_Bits (Word_At (R.L (2), V),
                    G.Small_0_Form (G.W_Bits (M, X, I - 15))));
      pragma Assert
        (for all J in 0 .. 3 =>
           Same_Bits (List_At (R.L, V) (J),
                      G.Schedule_Words (M, X, I) (J)));
      pragma Assert
        (Same_Upto (List_At (R.L, V), G.Schedule_Words (M, X, I), 4));
      Lemma_Assertion_Agree
        (List_At (R.L, V), G.Schedule_Words (M, X, I), 4,
         Word_At (R.Outw, V), X.W (I));
   end Lemma_Sched_Words;

   -------------------
   -- Lemma_Round_E --
   -------------------

   procedure Lemma_Round_E
     (R  : Round_Rec; Tw : Trace_Recs; Hw : H0_Recs; Bk : Block_Index;
      T  : Round_Index; Cx : CE.Context; V : SA.Element_Array)
   is
      M  : G.Message_Bits;
      H0 : G.State_Bits;
      X  : G.Block_Witness;
   begin
      Lemma_Round_At (R, Cx, V);
      M := Block_M (Bk, V);
      H0 := Block_H0 (Hw, Bk, V);
      X := Block_X (Tw, Bk, V);
      for P in 3 .. 7 loop
         Lemma_Same_Word_At (R.Sv (P), S_Port (Tw, Hw, Bk, T, P), V);
         Lemma_S_Port_At (Tw, Hw, Bk, T, P, V);
         pragma Loop_Invariant
           (for all Q in 3 .. P =>
              Same_Bits (Word_At (R.Sv (Q), V),
                         G.Var_Bits (H0, X, T, Sha256.Word_Index (Q))));
      end loop;
      Lemma_Same_Word_At (R.L (0), S_Port (Tw, Hw, Bk, T, 7), V);
      Lemma_S_Port_At (Tw, Hw, Bk, T, 7, V);
      Lemma_Same_Word_At (R.L (3), K_Port (T), V);
      Lemma_K_Port_At (T, V);
      Lemma_Same_Word_At (R.L (4), W_Port (Tw, Bk, T), V);
      Lemma_W_Port_At (Tw, Bk, T, V);
      Lemma_Same_Word_At (R.Oe, Tw (Bk, 48 + 2 * T).W, V);
      G.Lemma_E_Words (M, H0, X, T);
      Lemma_List_Same (G.E_Words (M, H0, X, T), E_Model (M, H0, X, T));
      pragma Assert
        (Same_Bits (Word_At (R.L (1), V),
                    G.Sigma_1_Form (G.Var_Bits (H0, X, T, 4))));
      pragma Assert
        (Same_Bits (Word_At (R.L (2), V),
                    G.Ch_Form (G.Var_Bits (H0, X, T, 4),
                               G.Var_Bits (H0, X, T, 5),
                               G.Var_Bits (H0, X, T, 6))));
      pragma Assert
        (Same_Bits (List_At (E_Terms (R), V) (0),
                    E_Model (M, H0, X, T) (0)));
      pragma Assert
        (Same_Bits (List_At (E_Terms (R), V) (1),
                    E_Model (M, H0, X, T) (1)));
      pragma Assert
        (Same_Bits (List_At (E_Terms (R), V) (2),
                    E_Model (M, H0, X, T) (2)));
      pragma Assert
        (Same_Bits (List_At (E_Terms (R), V) (3),
                    E_Model (M, H0, X, T) (3)));
      pragma Assert
        (Same_Bits (List_At (E_Terms (R), V) (4),
                    E_Model (M, H0, X, T) (4)));
      pragma Assert
        (Same_Bits (List_At (E_Terms (R), V) (5),
                    E_Model (M, H0, X, T) (5)));
      pragma Assert
        (Same_Bits (List_At (E_Terms (R), V) (0),
                    G.E_Words (M, H0, X, T) (0)));
      pragma Assert
        (Same_Upto (List_At (E_Terms (R), V), G.E_Words (M, H0, X, T), 1));
      pragma Assert
        (Same_Bits (List_At (E_Terms (R), V) (1),
                    G.E_Words (M, H0, X, T) (1)));
      pragma Assert
        (Same_Upto (List_At (E_Terms (R), V), G.E_Words (M, H0, X, T), 2));
      pragma Assert
        (Same_Bits (List_At (E_Terms (R), V) (2),
                    G.E_Words (M, H0, X, T) (2)));
      pragma Assert
        (Same_Upto (List_At (E_Terms (R), V), G.E_Words (M, H0, X, T), 3));
      pragma Assert
        (Same_Bits (List_At (E_Terms (R), V) (3),
                    G.E_Words (M, H0, X, T) (3)));
      pragma Assert
        (Same_Upto (List_At (E_Terms (R), V), G.E_Words (M, H0, X, T), 4));
      pragma Assert
        (Same_Bits (List_At (E_Terms (R), V) (4),
                    G.E_Words (M, H0, X, T) (4)));
      pragma Assert
        (Same_Upto (List_At (E_Terms (R), V), G.E_Words (M, H0, X, T), 5));
      pragma Assert
        (Same_Bits (List_At (E_Terms (R), V) (5),
                    G.E_Words (M, H0, X, T) (5)));
      pragma Assert
        (Same_Upto (List_At (E_Terms (R), V), G.E_Words (M, H0, X, T), 6));
      pragma Assert
        (Same_Bits (X.E (T), Word_At (Tw (Bk, 48 + 2 * T).W, V)));
      pragma Assert (Same_Bits (Word_At (R.Oe, V), X.E (T)));
      Lemma_Assertion_Agree
        (List_At (E_Terms (R), V), G.E_Words (M, H0, X, T), 6,
         Word_At (R.Oe, V), X.E (T));
   end Lemma_Round_E;

   -------------------
   -- Lemma_Round_A --
   -------------------

   procedure Lemma_Round_A
     (R  : Round_Rec; Tw : Trace_Recs; Hw : H0_Recs; Bk : Block_Index;
      T  : Round_Index; Cx : CE.Context; V : SA.Element_Array)
   is
      M  : G.Message_Bits;
      H0 : G.State_Bits;
      X  : G.Block_Witness;
   begin
      Lemma_Round_At (R, Cx, V);
      M := Block_M (Bk, V);
      H0 := Block_H0 (Hw, Bk, V);
      X := Block_X (Tw, Bk, V);
      for P in State_Word loop
         Lemma_Same_Word_At (R.Sv (P), S_Port (Tw, Hw, Bk, T, P), V);
         Lemma_S_Port_At (Tw, Hw, Bk, T, P, V);
         pragma Loop_Invariant
           (for all Q in 0 .. P =>
              Same_Bits (Word_At (R.Sv (Q), V),
                         G.Var_Bits (H0, X, T, Sha256.Word_Index (Q))));
      end loop;
      Lemma_Same_Word_At (R.L (0), S_Port (Tw, Hw, Bk, T, 7), V);
      Lemma_S_Port_At (Tw, Hw, Bk, T, 7, V);
      Lemma_Same_Word_At (R.L (3), K_Port (T), V);
      Lemma_K_Port_At (T, V);
      Lemma_Same_Word_At (R.L (4), W_Port (Tw, Bk, T), V);
      Lemma_W_Port_At (Tw, Bk, T, V);
      Lemma_Same_Word_At (R.Oa, Tw (Bk, 49 + 2 * T).W, V);
      G.Lemma_A_Words (M, H0, X, T);
      Lemma_List_Same (G.A_Words (M, H0, X, T), A_Model (M, H0, X, T));
      pragma Assert
        (Same_Bits (Word_At (R.L (1), V),
                    G.Sigma_1_Form (G.Var_Bits (H0, X, T, 4))));
      pragma Assert
        (Same_Bits (Word_At (R.L (2), V),
                    G.Ch_Form (G.Var_Bits (H0, X, T, 4),
                               G.Var_Bits (H0, X, T, 5),
                               G.Var_Bits (H0, X, T, 6))));
      pragma Assert
        (Same_Bits (Word_At (R.S0, V),
                    G.Sigma_0_Form (G.Var_Bits (H0, X, T, 0))));
      pragma Assert
        (Same_Bits (Word_At (R.Mj, V),
                    G.Maj_Form (G.Var_Bits (H0, X, T, 0),
                                G.Var_Bits (H0, X, T, 1),
                                G.Var_Bits (H0, X, T, 2))));
      pragma Assert
        (Same_Bits (List_At (A_Terms (R), V) (0),
                    A_Model (M, H0, X, T) (0)));
      pragma Assert
        (Same_Bits (List_At (A_Terms (R), V) (1),
                    A_Model (M, H0, X, T) (1)));
      pragma Assert
        (Same_Bits (List_At (A_Terms (R), V) (2),
                    A_Model (M, H0, X, T) (2)));
      pragma Assert
        (Same_Bits (List_At (A_Terms (R), V) (3),
                    A_Model (M, H0, X, T) (3)));
      pragma Assert
        (Same_Bits (List_At (A_Terms (R), V) (4),
                    A_Model (M, H0, X, T) (4)));
      pragma Assert
        (Same_Bits (List_At (A_Terms (R), V) (5),
                    A_Model (M, H0, X, T) (5)));
      pragma Assert
        (Same_Bits (List_At (A_Terms (R), V) (6),
                    A_Model (M, H0, X, T) (6)));
      pragma Assert
        (Same_Bits (List_At (A_Terms (R), V) (0),
                    G.A_Words (M, H0, X, T) (0)));
      pragma Assert
        (Same_Upto (List_At (A_Terms (R), V), G.A_Words (M, H0, X, T), 1));
      pragma Assert
        (Same_Bits (List_At (A_Terms (R), V) (1),
                    G.A_Words (M, H0, X, T) (1)));
      pragma Assert
        (Same_Upto (List_At (A_Terms (R), V), G.A_Words (M, H0, X, T), 2));
      pragma Assert
        (Same_Bits (List_At (A_Terms (R), V) (2),
                    G.A_Words (M, H0, X, T) (2)));
      pragma Assert
        (Same_Upto (List_At (A_Terms (R), V), G.A_Words (M, H0, X, T), 3));
      pragma Assert
        (Same_Bits (List_At (A_Terms (R), V) (3),
                    G.A_Words (M, H0, X, T) (3)));
      pragma Assert
        (Same_Upto (List_At (A_Terms (R), V), G.A_Words (M, H0, X, T), 4));
      pragma Assert
        (Same_Bits (List_At (A_Terms (R), V) (4),
                    G.A_Words (M, H0, X, T) (4)));
      pragma Assert
        (Same_Upto (List_At (A_Terms (R), V), G.A_Words (M, H0, X, T), 5));
      pragma Assert
        (Same_Bits (List_At (A_Terms (R), V) (5),
                    G.A_Words (M, H0, X, T) (5)));
      pragma Assert
        (Same_Upto (List_At (A_Terms (R), V), G.A_Words (M, H0, X, T), 6));
      pragma Assert
        (Same_Bits (List_At (A_Terms (R), V) (6),
                    G.A_Words (M, H0, X, T) (6)));
      pragma Assert
        (Same_Upto (List_At (A_Terms (R), V), G.A_Words (M, H0, X, T), 7));
      pragma Assert
        (Same_Bits (X.A (T), Word_At (Tw (Bk, 49 + 2 * T).W, V)));
      pragma Assert (Same_Bits (Word_At (R.Oa, V), X.A (T)));
      Lemma_Assertion_Agree
        (List_At (A_Terms (R), V), G.A_Words (M, H0, X, T), 7,
         Word_At (R.Oa, V), X.A (T));
   end Lemma_Round_A;

   -----------------------
   -- Lemma_Round_Words --
   -----------------------

   procedure Lemma_Round_Words
     (R  : Round_Rec; Tw : Trace_Recs; Hw : H0_Recs; Bk : Block_Index;
      T  : Round_Index; Cx : CE.Context; V : SA.Element_Array) is
   begin
      Lemma_Round_E (R, Tw, Hw, Bk, T, Cx, V);
      Lemma_Round_A (R, Tw, Hw, Bk, T, Cx, V);
   end Lemma_Round_Words;

   -----------------------
   -- Lemma_Final_Words --
   -----------------------

   procedure Lemma_Final_Words
     (R  : Final_Rec; Tw : Trace_Recs; Hw : H0_Recs; Bk : Block_Index;
      J  : State_Word; Cx : CE.Context; V : SA.Element_Array)
   is
      H0 : G.State_Bits;
      X  : G.Block_Witness;
   begin
      Lemma_Final_At (R, Cx, V);
      H0 := Block_H0 (Hw, Bk, V);
      X := Block_X (Tw, Bk, V);
      Lemma_Same_Word_At (R.Hi, H0_Port (Hw, Bk, J), V);
      Lemma_Same_Word_At (R.Si, S_Port (Tw, Hw, Bk, 64, J), V);
      Lemma_S_Port_At (Tw, Hw, Bk, 64, J, V);
      Lemma_Same_Word_At (R.Outw, Tw (Bk, 176 + J).W, V);
      pragma Assert
        (for all K in 0 .. 1 =>
           Same_Bits (List_At (F_Terms (R), V) (K),
                      G.H_Words (H0, X, Sha256.Word_Index (J)) (K)));
      pragma Assert
        (Same_Upto (List_At (F_Terms (R), V),
                    G.H_Words (H0, X, Sha256.Word_Index (J)), 2));
      Lemma_Assertion_Agree
        (List_At (F_Terms (R), V), G.H_Words (H0, X, Sha256.Word_Index (J)),
         2, Word_At (R.Outw, V), X.H1 (Sha256.Word_Index (J)));
   end Lemma_Final_Words;

   ------------------------
   -- Lemma_Word_Bits_At --
   ------------------------

   procedure Lemma_Word_Bits_At
     (R  : Word_Rec; El : Word_Start; Sh : Shape_State; Cx : CE.Context;
      V  : SA.Element_Array) is
   begin
      Lemma_Unpack_At (R.U, El, R.W, Sh.G1, Cx, V);
   end Lemma_Word_Bits_At;

   ----------------------
   -- Lemma_H0_Bits_At --
   ----------------------

   procedure Lemma_H0_Bits_At
     (Sh : Shape_State; Cx : CE.Context; Bk : Block_Index;
      V  : SA.Element_Array) is
   begin
      pragma Assert (CVG.Model_Fits);
      for I in State_Word loop
         if Bk = 0 then
            for J in Gadgets.Bit_Index loop
               CVG.Lemma_Const_Value (H0_Port (Sh.Hw, Bk, I) (J), V);
               pragma Loop_Invariant
                 (for all K in 0 .. J =>
                    Gadgets.Is_Bit (Word_At (H0_Port (Sh.Hw, Bk, I), V) (K)));
            end loop;
         else
            Lemma_Word_Bits_At (Sh.Hw (Bk, I), H1_El (Bk - 1, I), Sh, Cx, V);
         end if;
         pragma Loop_Invariant
           (for all I2 in 0 .. I =>
              Gadgets.All_Bits (Word_At (H0_Port (Sh.Hw, Bk, I2), V)));
      end loop;
   end Lemma_H0_Bits_At;

   ---------------------
   -- Lemma_X_Bits_At --
   ---------------------

   procedure Lemma_X_Bits_At
     (Sh : Shape_State; Cx : CE.Context; Bk : Block_Index;
      V  : SA.Element_Array) is
   begin
      pragma Assert (CVG.Model_Fits);
      for K in Trace_Word loop
         Lemma_Word_Bits_At (Sh.Tw (Bk, K), Word_El (Bk, K), Sh, Cx, V);
         pragma Loop_Invariant
           (for all K2 in 0 .. K =>
              Gadgets.All_Bits (Word_At (Sh.Tw (Bk, K2).W, V)));
      end loop;
   end Lemma_X_Bits_At;

   --  A bit of the model is a bit as the catalogue states it.
   procedure Lemma_Bit_B (X : SA.Element)
   with Global => null,
        Pre  => Gadgets.Is_Bit (X),
        Post => Is_B (X);

   procedure Lemma_Bit_B (X : SA.Element) is
   begin
      if X = GF2_128.Zero then
         Field_GF2_128.Laws.Lemma_Same (X, GF2_128.Zero);
      else
         Field_GF2_128.Laws.Lemma_Same (X, GF2_128.One);
      end if;
   end Lemma_Bit_B;

   ----------------------
   -- Lemma_State_Bits --
   ----------------------

   procedure Lemma_State_Bits
     (R  : Round_Rec; Sh : Shape_State; Bk : Block_Index; T : Round_Index;
      V  : SA.Element_Array) is
   begin
      for P in State_Word loop
         Lemma_Same_Word_At (R.Sv (P), S_Port (Sh.Tw, Sh.Hw, Bk, T, P), V);
         Lemma_S_Port_At (Sh.Tw, Sh.Hw, Bk, T, P, V);
         pragma Assert
           (Gadgets.All_Bits
              (G.Var_Bits (Block_H0 (Sh.Hw, Bk, V), Block_X (Sh.Tw, Bk, V),
                           T, Sha256.Word_Index (P))));
         for I in Gadgets.Bit_Index loop
            Lemma_Bit_B
              (G.Var_Bits (Block_H0 (Sh.Hw, Bk, V), Block_X (Sh.Tw, Bk, V),
                           T, Sha256.Word_Index (P)) (I));
            pragma Loop_Invariant
              (for all K in 0 .. I => Is_B (CVG.EvalV (R.Sv (P) (K), V)));
         end loop;
         pragma Loop_Invariant
           (for all Q in 0 .. P =>
              (for all I in Gadgets.Bit_Index =>
                 Is_B (CVG.EvalV (R.Sv (Q) (I), V))));
      end loop;
   end Lemma_State_Bits;

   ----------------------------
   -- Lemma_Block_Assertions --
   ----------------------------

   procedure Lemma_Block_Assertions
     (Sh : Shape_State; Cx : CE.Context; Bk : Block_Index;
      V  : SA.Element_Array)
   is
      M  : G.Message_Bits;
      H0 : G.State_Bits;
      X  : G.Block_Witness;
   begin
      Lemma_X_Bits_At (Sh, Cx, Bk, V);
      Lemma_H0_Bits_At (Sh, Cx, Bk, V);
      M := Block_M (Bk, V);
      H0 := Block_H0 (Sh.Hw, Bk, V);
      X := Block_X (Sh.Tw, Bk, V);
      for I in Sched_Index loop
         Lemma_Sched_Words (Sh.Sc (Bk, I), Sh.Tw, Bk, I, Cx, V);
         pragma Loop_Invariant
           (for all I2 in 16 .. I =>
              Gadgets.Words.Assertion (G.Schedule_Words (M, X, I2), 4,
                                       X.W (I2))
              = GF2_128.Zero);
      end loop;
      for T in Round_Index loop
         Lemma_State_Bits (Sh.Rd (Bk, T), Sh, Bk, T, V);
         Lemma_Round_Words (Sh.Rd (Bk, T), Sh.Tw, Sh.Hw, Bk, T, Cx, V);
         pragma Loop_Invariant
           (for all T2 in 0 .. T =>
              Gadgets.Words.Assertion (G.E_Words (M, H0, X, T2), 6,
                                       X.E (T2))
              = GF2_128.Zero
              and then
              Gadgets.Words.Assertion (G.A_Words (M, H0, X, T2), 7,
                                       X.A (T2))
              = GF2_128.Zero);
      end loop;
      for J in State_Word loop
         Lemma_Final_Words (Sh.Fn (Bk, J), Sh.Tw, Sh.Hw, Bk, J, Cx, V);
         pragma Loop_Invariant
           (for all J2 in 0 .. J =>
              Gadgets.Words.Assertion
                (G.H_Words (H0, X, Sha256.Word_Index (J2)), 2,
                 X.H1 (Sha256.Word_Index (J2)))
              = GF2_128.Zero);
      end loop;
   end Lemma_Block_Assertions;

   ---------------------------
   -- Lemma_Transform_Block --
   ---------------------------

   procedure Lemma_Transform_Block
     (Sh : Shape_State; Cx : CE.Context; Bk : Block_Index;
      V  : SA.Element_Array; S : Sha256.State; Block : Bytes.Bytes_64) is
   begin
      Lemma_Block_Assertions (Sh, Cx, Bk, V);
      G.Lemma_Block (Block_M (Bk, V), Block_H0 (Sh.Hw, Bk, V),
                     Block_X (Sh.Tw, Bk, V), S, Block);
   end Lemma_Transform_Block;

end Catalogue_Hash.Blocks;
