pragma SPARK_Mode (On);

with Field_GF2_128.Laws;

package body Catalogue_Hash.Chain is

   ---------------------
   -- Lemma_Byte_Bits --
   ---------------------

   procedure Lemma_Byte_Bits (A : SA.Element_Array; Pos : Natural) is
      Byte : constant Interfaces.Unsigned_8 := MH.Byte_At (A, Pos);
   begin
      for K in 0 .. 7 loop
         pragma Assert
           ((Interfaces.Shift_Right (Byte, K) and 1)
            = MH.Bit_Value (A (Pos + K)));
         pragma Loop_Invariant
           (for all L in 0 .. K =>
              (Interfaces.Shift_Right (Byte, L) and 1)
              = MH.Bit_Value (A (Pos + L)));
      end loop;
   end Lemma_Byte_Bits;

   --------------------
   -- Lemma_Word_Bit --
   --------------------

   procedure Lemma_Word_Bit
     (Blk : Bytes.Bytes_64; I : Natural; J : Gadgets.Bit_Index)
   is null;

   --  The prefix's bytes as the catalogue's constants: the same values.
   procedure Lemma_Prefix_Bytes
   with Global => null,
        Post => (for all P in 0 .. Prefix_Length - 1 =>
                   Interfaces.Unsigned_64 (MH.Prefix (P)) = Prefix_Bytes (P));

   procedure Lemma_Prefix_Bytes is null;

   --  Bit J of message word I of block Bk at V.
   procedure Lemma_M_Bit
     (Bk : Block_Index; I : Natural; J : Gadgets.Bit_Index;
      V, W : SA.Element_Array)
   with Global => null,
        Pre  => I <= 15 and then CVG.Model_Fits
                and then W'First = 0 and then W'Last = MH.Private_Count - 1
                and then W_At_V (W, V)
                and then MH.Bits_In (W, MH.W_Message, 8 * MH.Message_Bytes),
        Post => B.Block_M (Bk, V) (I) (J)
                = Gadgets.Bits_Of
                    (N.Message_Word
                       (MH.Block (MH.Decode_Private (W), Bk), I)) (J);

   procedure Lemma_M_Bit
     (Bk : Block_Index; I : Natural; J : Gadgets.Bit_Index;
      V, W : SA.Element_Array)
   is
      P   : constant Natural := 64 * Bk + 4 * I + 3 - J / 8;
      T   : constant Natural := J mod 8;
      Blk : constant Bytes.Bytes_64 :=
        MH.Block (MH.Decode_Private (W), Bk);
      Set : constant Boolean :=
        (Interfaces.Shift_Right (Blk (4 * I + 3 - J / 8), T) and 1) = 1;
   begin
      Lemma_Word_Bit (Blk, I, J);
      pragma Assert
        (Gadgets.Bits_Of (N.Message_Word (Blk, I)) (J)
         = (if Set then GF2_128.One else GF2_128.Zero));
      pragma Assert (Blk (4 * I + 3 - J / 8)
                     = MH.Preimage_Byte (MH.Decode_Private (W), P));
      --  Block Bk is of the chain, so its message is the preimage's.
      pragma Assert
        (Block_Byte_Val (Bk, 4 * I + 3 - J / 8, T) = Byte_Val (P, T));
      pragma Assert (Msg_Port (Bk, I) (J) = Byte_Val (P, T));
      pragma Assert
        (B.Block_M (Bk, V) (I) (J) = CVG.EvalV (Byte_Val (P, T), V));
      if P < Prefix_Length then
         Lemma_Prefix_Bytes;
         pragma Assert (MH.Preimage_Byte (MH.Decode_Private (W), P)
                        = MH.Prefix (P));
         pragma Assert (Set = Bit_Set (Prefix_Bytes (P), T));
         if Set then
            pragma Assert (CVG.Is_Const (CVG.Const (SA.One)));
            pragma Assert (CVG.Const_Of (CVG.Const (SA.One)) = SA.One);
            CVG.Lemma_Const_Value (CVG.Const (SA.One), V);
            pragma Assert
              (SA.Same (CVG.EvalV (Byte_Val (P, T), V), SA.One));
         else
            pragma Assert (CVG.Const (SA.Zero) = CVG.Zero_Value);
            CVG.Lemma_Const_Value (CVG.Zero_Value, V);
            pragma Assert
              (SA.Same (CVG.EvalV (Byte_Val (P, T), V), SA.Zero));
         end if;
      else
         declare
            Pos : constant Natural :=
              MH.W_Message + 8 * (P - Prefix_Length);
         begin
            CVG.Lemma_Var (Public_Count + Pos + T, V);
            pragma Assert
              (SA.Same (CVG.EvalV (Byte_Val (P, T), V), W (Pos + T)));
            Lemma_Byte_Bits (W, Pos);
            pragma Assert
              (MH.Preimage_Byte (MH.Decode_Private (W), P)
               = MH.Byte_At (W, Pos));
            pragma Assert
              (W (Pos + T) = (if Set then GF2_128.One else GF2_128.Zero));
         end;
      end if;
   end Lemma_M_Bit;

   -------------------
   -- Lemma_Block_M --
   -------------------

   procedure Lemma_Block_M
     (Bk : Block_Index; V, W : SA.Element_Array) is
   begin
      for I in 0 .. 15 loop
         for J in Gadgets.Bit_Index loop
            Lemma_M_Bit (Bk, I, J, V, W);
            pragma Loop_Invariant
              (for all L in 0 .. J =>
                 B.Block_M (Bk, V) (I) (L)
                 = Gadgets.Bits_Of
                     (N.Message_Word
                        (MH.Block (MH.Decode_Private (W), Bk), I)) (L));
         end loop;
         pragma Loop_Invariant
           (for all K in 0 .. I =>
              B.Block_M (Bk, V) (K)
              = Gadgets.Bits_Of
                  (N.Message_Word
                     (MH.Block (MH.Decode_Private (W), Bk), K)));
      end loop;
   end Lemma_Block_M;

   ----------------------
   -- Lemma_H0_Initial --
   ----------------------

   --  Bit K of word J of the initial state.
   procedure Lemma_H0_Bit
     (Hw : H0_Recs; Bk : Hash_Block; V : SA.Element_Array;
      J  : Sha256.Word_Index; K : Gadgets.Bit_Index)
   with Global => null,
        Pre  => CVG.Model_Fits and then Starts (Bk),
        Post => B.Block_H0 (Hw, Bk, V) (J) (K)
                = Gadgets.Bits_Of (Sha256.Initial_State (J)) (K);

   procedure Lemma_H0_Bit
     (Hw : H0_Recs; Bk : Hash_Block; V : SA.Element_Array;
      J  : Sha256.Word_Index; K : Gadgets.Bit_Index)
   is
      Nv  : constant Interfaces.Unsigned_64 :=
        Interfaces.Unsigned_64 (Sha256.Initial_State (J));
      Set : constant Boolean :=
        (Interfaces.Shift_Right (Sha256.Initial_State (J), K) and 1) = 1;
   begin
      pragma Assert (Bit_Set (Nv, K) = Set);
      pragma Assert
        (B.Block_H0 (Hw, Bk, V) (J) (K)
         = CVG.EvalV (VBit_Of (Nv, K), V));
      pragma Assert
        (Gadgets.Bits_Of (Sha256.Initial_State (J)) (K)
         = (if Set then GF2_128.One else GF2_128.Zero));
      if Set then
         pragma Assert (CVG.Is_Const (CVG.Const (SA.One)));
         pragma Assert (CVG.Const_Of (CVG.Const (SA.One)) = SA.One);
         CVG.Lemma_Const_Value (CVG.Const (SA.One), V);
         pragma Assert (SA.Same (CVG.EvalV (VBit_Of (Nv, K), V), SA.One));
      else
         pragma Assert (CVG.Const (SA.Zero) = CVG.Zero_Value);
         CVG.Lemma_Const_Value (CVG.Zero_Value, V);
         pragma Assert (SA.Same (CVG.EvalV (VBit_Of (Nv, K), V), SA.Zero));
      end if;
   end Lemma_H0_Bit;

   procedure Lemma_H0_Initial
     (Hw : H0_Recs; Bk : Hash_Block; V : SA.Element_Array) is
   begin
      for J in Sha256.Word_Index loop
         for K in Gadgets.Bit_Index loop
            Lemma_H0_Bit (Hw, Bk, V, J, K);
            pragma Loop_Invariant
              (for all L in 0 .. K =>
                 B.Block_H0 (Hw, Bk, V) (J) (L)
                 = Gadgets.Bits_Of (Sha256.Initial_State (J)) (L));
         end loop;
         pragma Loop_Invariant
           (for all J2 in Sha256.Word_Index'First .. J =>
              B.Block_H0 (Hw, Bk, V) (J2)
              = Gadgets.Bits_Of (Sha256.Initial_State (J2)));
      end loop;
   end Lemma_H0_Initial;

   -----------------------
   -- Lemma_Same_Unpack --
   -----------------------

   procedure Lemma_Same_Unpack
     (R1, R2 : Word_Rec; El : Word_Start; Sh : Shape_State;
      Cx : CE.Context; V : SA.Element_Array) is
   begin
      Lemma_Unpack_At (R1.U, El, R1.W, Sh.G1, Cx, V);
      Lemma_Unpack_At (R2.U, El, R2.W, Sh.G1, Cx, V);
      for J in Gadgets.Bit_Index loop
         pragma Assert
           (SA.Same (CVG.EvalV (R1.W (J), V), CVG.EvalV (R2.W (J), V)));
         pragma Assert (Word_At (R1.W, V) (J) = Word_At (R2.W, V) (J));
         pragma Loop_Invariant
           (for all L in 0 .. J =>
              Word_At (R1.W, V) (L) = Word_At (R2.W, V) (L));
      end loop;
   end Lemma_Same_Unpack;

   -------------------
   -- Lemma_H0_Next --
   -------------------

   procedure Lemma_H0_Next
     (Sh : Shape_State; Cx : CE.Context; Bk : Hash_Block;
      V  : SA.Element_Array) is
   begin
      pragma Assert (CVG.Model_Fits);
      for I in State_Word loop
         pragma Assert (H1_El (Bk, I) = Word_El (Bk, 176 + I));
         Lemma_Same_Unpack
           (Sh.Hw (Bk + 1, I), Sh.Tw (Bk, 176 + I), H1_El (Bk, I), Sh, Cx,
            V);
         pragma Assert
           (B.Block_H0 (Sh.Hw, Bk + 1, V) (Sha256.Word_Index (I))
            = Word_At (Sh.Hw (Bk + 1, I).W, V));
         pragma Assert
           (B.Block_X (Sh.Tw, Bk, V).H1 (Sha256.Word_Index (I))
            = Word_At (Sh.Tw (Bk, 176 + I).W, V));
         pragma Loop_Invariant
           (for all I2 in 0 .. I =>
              B.Block_H0 (Sh.Hw, Bk + 1, V) (Sha256.Word_Index (I2))
              = B.Block_X (Sh.Tw, Bk, V).H1 (Sha256.Word_Index (I2)));
      end loop;
   end Lemma_H0_Next;

   -----------------------
   -- Lemma_Output_Bits --
   -----------------------

   procedure Lemma_Output_Bits
     (M : G.Message_Bits; H0 : G.State_Bits; X : G.Block_Witness) is
   begin
      G.Lemma_Output_Words (M, H0, X);
      for J in Sha256.Word_Index loop
         Gadgets.Lemma_Bits_Of_Value (X.H1 (J));
         pragma Loop_Invariant
           (for all J2 in Sha256.Word_Index'First .. J =>
              Gadgets.Bits_Of (N.Output (G.Decoded (M, H0, X)) (J2))
              = X.H1 (J2));
      end loop;
   end Lemma_Output_Bits;

   ------------------------
   -- Lemma_Chain_Blocks --
   ------------------------

   --  One step: the state block Bk reads is the state after Bk blocks,
   --  so its new state is the state after Bk + 1 blocks.
   procedure Lemma_Chain_Step
     (Sh : Shape_State; Cx : CE.Context; Bk : Block_Index;
      V, W : SA.Element_Array)
   with Global => null,
        Pre  => CE.Context_Ok (Cx) and then B.Shape_Block_Ok (Sh, Cx)
                and then Facts_At (Cx, V)
                and then W'First = 0 and then W'Last = MH.Private_Count - 1
                and then W_At_V (W, V)
                and then MH.Bits_In (W, MH.W_Message, 8 * MH.Message_Bytes)
                and then CVG.Model_Fits
                and then
                (for all J in Sha256.Word_Index =>
                   B.Block_H0 (Sh.Hw, Bk, V) (J)
                   = Gadgets.Bits_Of
                       (MH.State_After (MH.Decode_Private (W), Bk) (J))),
        Post => (for all J in Sha256.Word_Index =>
                   B.Block_X (Sh.Tw, Bk, V).H1 (J)
                   = Gadgets.Bits_Of
                       (MH.State_After (MH.Decode_Private (W), Bk + 1) (J)));

   procedure Lemma_Chain_Step
     (Sh : Shape_State; Cx : CE.Context; Bk : Block_Index;
      V, W : SA.Element_Array)
   is
      S   : constant Sha256.State :=
        MH.State_After (MH.Decode_Private (W), Bk);
      Blk : constant Bytes.Bytes_64 := MH.Block (MH.Decode_Private (W), Bk);
      M   : constant G.Message_Bits := B.Block_M (Bk, V);
      H0  : constant G.State_Bits := B.Block_H0 (Sh.Hw, Bk, V);
      X   : constant G.Block_Witness := B.Block_X (Sh.Tw, Bk, V);
   begin
      Lemma_Block_M (Bk, V, W);
      B.Lemma_Transform_Block (Sh, Cx, Bk, V, S, Blk);
      pragma Assert
        (MH.State_After (MH.Decode_Private (W), Bk + 1)
         = Sha256.Trace.Compress (S, Blk));
      pragma Assert
        (N.Output (G.Decoded (M, H0, X))
         = MH.State_After (MH.Decode_Private (W), Bk + 1));
      B.Lemma_X_Bits_At (Sh, Cx, Bk, V);
      Lemma_Output_Bits (M, H0, X);
   end Lemma_Chain_Step;

   procedure Lemma_Chain_Blocks
     (Sh : Shape_State; Cx : CE.Context; V, W : SA.Element_Array) is
   begin
      pragma Assert (CVG.Model_Fits);
      for Bk in Block_Index loop
         if Bk = 0 then
            Lemma_H0_Initial (Sh.Hw, 0, V);
            pragma Assert
              (MH.State_After (MH.Decode_Private (W), 0)
               = Sha256.Initial_State);
         else
            Lemma_H0_Next (Sh, Cx, Bk - 1, V);
         end if;
         pragma Assert
           (for all J in Sha256.Word_Index =>
              B.Block_H0 (Sh.Hw, Bk, V) (J)
              = Gadgets.Bits_Of
                  (MH.State_After (MH.Decode_Private (W), Bk) (J)));
         Lemma_Chain_Step (Sh, Cx, Bk, V, W);
         pragma Loop_Invariant
           (for all B2 in 0 .. Bk =>
              (for all J in Sha256.Word_Index =>
                 B.Block_X (Sh.Tw, B2, V).H1 (J)
                 = Gadgets.Bits_Of
                     (MH.State_After (MH.Decode_Private (W), B2 + 1) (J))));
      end loop;
   end Lemma_Chain_Blocks;

   -------------------
   -- Lemma_Bits_Eq --
   -------------------

   procedure Lemma_Bits_Eq (C, N : Interfaces.Unsigned_64) is
   begin
      if (for all I in 0 .. 7 => Bit_Set (C, I) = Bit_Set (N, I)) then
         pragma Assert (Bit_Set (C, 0) = Bit_Set (N, 0));
         pragma Assert (Bit_Set (C, 1) = Bit_Set (N, 1));
         pragma Assert (Bit_Set (C, 2) = Bit_Set (N, 2));
         pragma Assert (Bit_Set (C, 3) = Bit_Set (N, 3));
         pragma Assert (Bit_Set (C, 4) = Bit_Set (N, 4));
         pragma Assert (Bit_Set (C, 5) = Bit_Set (N, 5));
         pragma Assert (Bit_Set (C, 6) = Bit_Set (N, 6));
         pragma Assert (Bit_Set (C, 7) = Bit_Set (N, 7));
         pragma Assert (C = N);
      end if;
   end Lemma_Bits_Eq;

   ----------------------
   -- Lemma_Bits_Above --
   ----------------------

   procedure Lemma_Bits_Above (C, N : Interfaces.Unsigned_64) is

      --  At bit K, C has 1 and N has 0, and above K they agree.
      function Ab (K : Natural) return Boolean is
        (Bit_Set (C, K) and then not Bit_Set (N, K)
         and then
         (for all J in K + 1 .. 7 => Bit_Set (C, J) = Bit_Set (N, J)))
      with Pre => K <= 7;

      function Ab_Any return Boolean is
        (Ab (0) or else Ab (1) or else Ab (2) or else Ab (3)
         or else Ab (4) or else Ab (5) or else Ab (6) or else Ab (7));
   begin
      pragma Assert
        ((for some K in 0 .. 7 => Ab (K)) = Ab_Any);
      pragma Assert (Ab_Any = (N < C));
   end Lemma_Bits_Above;

   -----------------
   -- Lemma_Nb_At --
   -----------------

   procedure Lemma_Nb_At (Nb : Bit8; V, W : SA.Element_Array) is
      Cn : constant Interfaces.Unsigned_8 := MH.Decode_Private (W).Count;
   begin
      pragma Assert (Cn = MH.Byte_At (W, MH.W_Count));
      pragma Assert
        (for all K in 0 .. 7 => MH.Is_Bit (W (MH.W_Count + K)));
      Lemma_Byte_Bits (W, MH.W_Count);
      for T in 0 .. 7 loop
         CVG.Lemma_EvalV_Cong
           (Nb (T), CVG.Var (Public_Count + W_Count + T), V);
         CVG.Lemma_Var (Public_Count + W_Count + T, V);
         pragma Assert
           (SA.Same (CVG.EvalV (Nb (T), V), W (MH.W_Count + T)));
         pragma Assert
           (W (MH.W_Count + T)
            = (if Bit_Set (Interfaces.Unsigned_64 (Cn), T)
               then GF2_128.One else GF2_128.Zero));
         if Bit_Set (Interfaces.Unsigned_64 (Cn), T) then
            Field_GF2_128.Laws.Lemma_Same (W (MH.W_Count + T), SA.One);
         else
            Field_GF2_128.Laws.Lemma_Same (W (MH.W_Count + T), SA.Zero);
            Field_GF2_128.Laws.Lemma_Not_Same (SA.Zero, SA.One);
         end if;
         pragma Loop_Invariant
           (for all T2 in 0 .. T =>
              Is_B (CVG.EvalV (Nb (T2), V))
              and then
              B_Of (CVG.EvalV (Nb (T2), V))
              = Bit_Set (Interfaces.Unsigned_64 (Cn), T2));
      end loop;
   end Lemma_Nb_At;

   -----------------------
   -- Lemma_Byte_Val_At --
   -----------------------

   procedure Lemma_Byte_Val_At
     (P, T : Natural; V, W : SA.Element_Array)
   is
      Pb  : constant Interfaces.Unsigned_8 :=
        MH.Preimage_Byte (MH.Decode_Private (W), P);
      Set : constant Boolean := Bit_Set (Interfaces.Unsigned_64 (Pb), T);
   begin
      if P < Prefix_Length then
         Lemma_Prefix_Bytes;
         pragma Assert (Pb = MH.Prefix (P));
         pragma Assert (Set = Bit_Set (Prefix_Bytes (P), T));
         if Set then
            pragma Assert (CVG.Is_Const (CVG.Const (SA.One)));
            pragma Assert (CVG.Const_Of (CVG.Const (SA.One)) = SA.One);
            CVG.Lemma_Const_Value (CVG.Const (SA.One), V);
            pragma Assert
              (SA.Same (CVG.EvalV (Byte_Val (P, T), V), SA.One));
         else
            pragma Assert (CVG.Const (SA.Zero) = CVG.Zero_Value);
            CVG.Lemma_Const_Value (CVG.Zero_Value, V);
            pragma Assert
              (SA.Same (CVG.EvalV (Byte_Val (P, T), V), SA.Zero));
            Field_GF2_128.Laws.Lemma_Not_Same (SA.Zero, SA.One);
         end if;
      else
         declare
            Pos : constant Natural :=
              MH.W_Message + 8 * (P - Prefix_Length);
         begin
            CVG.Lemma_Var (Public_Count + Pos + T, V);
            pragma Assert
              (SA.Same (CVG.EvalV (Byte_Val (P, T), V), W (Pos + T)));
            Lemma_Byte_Bits (W, Pos);
            pragma Assert (Pb = MH.Byte_At (W, Pos));
            pragma Assert
              (W (Pos + T) = (if Set then GF2_128.One else GF2_128.Zero));
            if Set then
               Field_GF2_128.Laws.Lemma_Same (W (Pos + T), SA.One);
            else
               Field_GF2_128.Laws.Lemma_Same (W (Pos + T), SA.Zero);
               Field_GF2_128.Laws.Lemma_Not_Same (SA.Zero, SA.One);
            end if;
         end;
      end if;
   end Lemma_Byte_Val_At;

   -----------------------
   -- Lemma_Assert_Hash --
   -----------------------

   --  p_K (0) is the constant term C (K, 0): every power of 0 after the
   --  first is 0.
   procedure Lemma_Pluck_Zero
     (C : Gadgets.Bits.Coefficients; K : Gadgets.Bits.Pluck_Index)
   with Global => null,
        Post => SA.Same (Gadgets.Bits.Pluck (C, K, GF2_128.Zero), C (K, 0));

   procedure Lemma_Pluck_Zero
     (C : Gadgets.Bits.Coefficients; K : Gadgets.Bits.Pluck_Index)
   is
      Z : constant GF2_128.Element := GF2_128.Zero;
   begin
      pragma Assert (Gadgets.Bits.Power (Z, 0) = GF2_128.One);
      SA.Lemma_Ops_Def (C (K, 0), GF2_128.One);
      SA.Lemma_Mul_One (C (K, 0));
      SA.Lemma_Ops_Def (GF2_128.Zero, GF2_128.Mul (C (K, 0), GF2_128.One));
      SA.RL.Lemma_Zero_Add (C (K, 0));
      pragma Assert
        (SA.Same (Gadgets.Bits.Pluck_Upto (C, K, Z, 1), C (K, 0)));
      for N in 2 .. 16 loop
         SA.Lemma_Ops_Def (Gadgets.Bits.Power (Z, N - 2), Z);
         SA.RL.Lemma_Mul_Zero (Gadgets.Bits.Power (Z, N - 2));
         pragma Assert (SA.Same (Gadgets.Bits.Power (Z, N - 1), Z));
         SA.Lemma_Ops_Def (C (K, N - 1), Z);
         SA.RL.Lemma_Mul_Zero (C (K, N - 1));
         SA.Lemma_Ops_Def
           (Gadgets.Bits.Pluck_Upto (C, K, Z, N - 1), Z);
         SA.Lemma_Add_Zero (Gadgets.Bits.Pluck_Upto (C, K, Z, N - 1));
         pragma Loop_Invariant
           (SA.Same (Gadgets.Bits.Pluck_Upto (C, K, Z, N), C (K, 0)));
      end loop;
   end Lemma_Pluck_Zero;

   --  The element of h1 that the selection for position P reaches after
   --  the blocks up to Bk: that of block nb - 1 when nb is 1 to Bk + 1,
   --  otherwise 0.
   function Sel_Val
     (Cn : Natural; Bk : Block_Index; P : Sel_Index; V : SA.Element_Array)
      return GF2_128.Element
   is (if Cn in 1 .. Bk + 1
       then CVG.EvalV (Elem_Var (H1_El (Cn - 1, P / 8) + P mod 8), V)
       else GF2_128.Zero)
   with Global => null, Pre => CVG.Model_Fits;

   --  bt e is e when bt is 1 and 0 when bt is 0.
   procedure Lemma_Bit_Times (Bt, E, R : GF2_128.Element; Set : Boolean)
   with Global => null,
        Pre  => Is_B (Bt) and then B_Of (Bt) = Set
                and then SA.Same (R, SA."*" (Bt, E)),
        Post => SA.Same (R, (if Set then E else GF2_128.Zero));

   procedure Lemma_Bit_Times (Bt, E, R : GF2_128.Element; Set : Boolean)
   is
   begin
      SA.Lemma_Mul_Comm (Bt, E);
      if Set then
         SA.Lemma_Mul_One (E);
      else
         Field_GF2_128.Laws.Lemma_Not_Same (GF2_128.Zero, GF2_128.One);
         SA.RL.Lemma_Mul_Zero (E);
      end if;
   end Lemma_Bit_Times;

   --  The selection for position P: the sum over the 40 blocks.
   procedure Lemma_Sel_Sum
     (Sh : Shape_State; Cx : CE.Context; V, W : SA.Element_Array;
      P  : Sel_Index)
   with Global => null,
        Pre  => CE.Context_Ok (Cx) and then Shape_Chain (Sh, Cx)
                and then Facts_At (Cx, V)
                and then W'First = 0 and then W'Last = MH.Private_Count - 1
                and then W_Is_V (W, V)
                and then MH.Bits_In (W, MH.W_E, MH.W_Blocks - MH.W_E),
        Post => CVG.Model_Fits
                and then
                SA.Same
                  (CVG.EvalV (Sh.Hs.Sl (Max_Blocks - 1, P).S, V),
                   Sel_Val (Natural (MH.Decode_Private (W).Count),
                            Max_Blocks - 1, P, V));

   --  One block of the selection.
   procedure Lemma_Sel_Step
     (Sh : Shape_State; Cx : CE.Context; V, W : SA.Element_Array;
      Bk : Block_Index; P : Sel_Index)
   with Global => null,
        Pre  => CE.Context_Ok (Cx) and then Shape_Chain (Sh, Cx)
                and then Facts_At (Cx, V) and then CVG.Model_Fits
                and then W'First = 0 and then W'Last = MH.Private_Count - 1
                and then Bits_At (Sh.Nb, 0, 8, V)
                and then
                (for all T in 0 .. 7 =>
                   B_Of (CVG.EvalV (Sh.Nb (T), V))
                   = Bit_Set
                       (Interfaces.Unsigned_64
                          (MH.Decode_Private (W).Count), T))
                and then
                (if Bk > 0 then
                   SA.Same
                     (CVG.EvalV (Sh.Hs.Sl (Bk - 1, P).S, V),
                      Sel_Val (Natural (MH.Decode_Private (W).Count),
                               Bk - 1, P, V))),
        Post => SA.Same
                  (CVG.EvalV (Sh.Hs.Sl (Bk, P).S, V),
                   Sel_Val (Natural (MH.Decode_Private (W).Count),
                            Bk, P, V));

   procedure Lemma_Sel_Step
     (Sh : Shape_State; Cx : CE.Context; V, W : SA.Element_Array;
      Bk : Block_Index; P : Sel_Index)
   is
      Cn : constant Natural := Natural (MH.Decode_Private (W).Count);
      Q  : constant Sel_Bk_Rec := Sh.Hs.Bk (Bk);
      R  : constant Sel_Rec := Sh.Hs.Sl (Bk, P);
      X  : constant CVG.Value := Elem_Var (H1_El (Bk, P / 8) + P mod 8);
   begin
      pragma Assert (Sel_Bk_Ok (Q, Sh.Nb, Bk, Cx));
      Lemma_Veq_At
        (Q.Q, Sh.Nb, Interfaces.Unsigned_64 (Bk + 1), Q.Bt, Cx, V);
      Lemma_Bits_Eq
        (Interfaces.Unsigned_64 (Cn), Interfaces.Unsigned_64 (Bk + 1));
      pragma Assert (B_Of (CVG.EvalV (Q.Bt, V)) = (Cn = Bk + 1));
      pragma Assert
        (Sel_Ok (R, Q.Bt,
                 (if Bk = 0 then CVG.Zero_Value
                  else Sh.Hs.Sl (Bk - 1, P).S),
                 Bk, P, Cx));
      CE.Lemma_Times_At (R.Tm, Cx, V);
      CVG.Lemma_EvalV_Cong (R.Tm.X, R.Bt, V);
      CVG.Lemma_EvalV_Cong (R.Bt, Q.Bt, V);
      CVG.Lemma_EvalV_Cong (R.Tm.Y, X, V);
      CVG.Lemma_EvalV_Cong (R.Tm.R, R.M, V);
      Lemma_Bit_Times
        (CVG.EvalV (Q.Bt, V), CVG.EvalV (X, V), CVG.EvalV (R.M, V),
         Cn = Bk + 1);
      if Bk = 0 then
         CVG.Lemma_EvalV_Cong (R.S, R.M, V);
      else
         CVG.Lemma_EvalV_Cong (R.Pv, Sh.Hs.Sl (Bk - 1, P).S, V);
         CVG.Lemma_Sum (R.S, R.Pv, R.M, V);
         if Cn = Bk + 1 then
            SA.RL.Lemma_Zero_Add (CVG.EvalV (X, V));
         else
            SA.Lemma_Add_Zero (CVG.EvalV (R.Pv, V));
         end if;
      end if;
   end Lemma_Sel_Step;

   procedure Lemma_Sel_Sum
     (Sh : Shape_State; Cx : CE.Context; V, W : SA.Element_Array;
      P  : Sel_Index)
   is
      Cn : constant Natural := Natural (MH.Decode_Private (W).Count);
   begin
      Lemma_Nb_At (Sh.Nb, V, W);
      for Bk in Block_Index loop
         Lemma_Sel_Step (Sh, Cx, V, W, Bk, P);
         pragma Loop_Invariant
           (SA.Same (CVG.EvalV (Sh.Hs.Sl (Bk, P).S, V),
                     Sel_Val (Cn, Bk, P, V)));
      end loop;
   end Lemma_Sel_Sum;

   --  The bit of e that Assert_Eq compares with bit Q of word J of the
   --  selected state: e's private input 32 (7 - J) + Q.
   procedure Lemma_E_Bit
     (Sh : Shape_State; Cx : CE.Context; V, W : SA.Element_Array;
      J  : State_Word; Q : Gadgets.Bit_Index)
   with Global => null,
        Pre  => CE.Context_Ok (Cx) and then Shape_Chain (Sh, Cx)
                and then Plucker_Ok (Gadgets.Bits.Interpolate)
                and then Facts_At (Cx, V)
                and then W'First = 0 and then W'Last = MH.Private_Count - 1
                and then W_Is_V (W, V)
                and then MH.Bits_In (W, MH.W_E, MH.W_Blocks - MH.W_E),
        Post => CVG.Model_Fits
                and then
                SA.Same
                  (W (MH.W_E + 32 * (7 - J) + Q),
                   Gadgets.Bits.Pluck
                     (Gadgets.Bits.Interpolate, Q mod 4,
                      Sel_Val (Natural (MH.Decode_Private (W).Count),
                               Max_Blocks - 1, 8 * J + Q / 4, V)));

   procedure Lemma_E_Bit
     (Sh : Shape_State; Cx : CE.Context; V, W : SA.Element_Array;
      J  : State_Word; Q : Gadgets.Bit_Index)
   is
      P  : constant Sel_Index := 8 * J + Q / 4;
      R  : constant E_Eq_Rec := Sh.Hs.Eq (J, Q);
      Pl : constant Sel_Pluck := Sh.Hs.Pl (P);
      Ix : constant Natural := MH.W_E + 32 * (7 - J) + Q;
   begin
      pragma Assert (E_Eq_Ok (R, Sh.Hs.Pl, J, Q, Cx));
      Lemma_AEq_At
        (R.Eq, R.Hb, CVG.Var (Public_Count + W_E + 32 * (7 - J) + Q), Cx,
         V);
      CVG.Lemma_Var (Public_Count + Ix, V);
      pragma Assert (SA.Same (CVG.EvalV (R.Hb, V), W (Ix)));
      CVG.Lemma_EvalV_Cong (R.Hb, Pl.Bits (Q mod 4), V);
      pragma Assert
        (Sel_Pluck_Ok (Pl, Sh.Hs.Sl (Max_Blocks - 1, P).S, Cx));
      Lemma_Powers_At (Pl.E.T, Pl.E.Xi, Pl.X, True, Cx, V);
      Lemma_Pluck_At
        (Pl.E.Q, Gadgets.Bits.Interpolate, Pl.E.Xi, Pl.Bits,
         CVG.EvalV (Pl.X, V), V);
      CVG.Lemma_EvalV_Cong (Pl.X, Sh.Hs.Sl (Max_Blocks - 1, P).S, V);
      Lemma_Sel_Sum (Sh, Cx, V, W, P);
   end Lemma_E_Bit;

   --  nb is 1 to 40: otherwise bit 0 of e would be the constant term of
   --  p_0, which is not a bit.
   procedure Lemma_Count_In
     (Sh : Shape_State; Cx : CE.Context; V, W : SA.Element_Array)
   with Global => null,
        Pre  => CE.Context_Ok (Cx) and then Shape_Chain (Sh, Cx)
                and then Plucker_Ok (Gadgets.Bits.Interpolate)
                and then Facts_At (Cx, V)
                and then W'First = 0 and then W'Last = MH.Private_Count - 1
                and then W_Is_V (W, V)
                and then MH.Bits_In (W, MH.W_E, MH.W_Blocks - MH.W_E),
        Post => MH.Decode_Private (W).Count in 1 .. Max_Blocks;

   procedure Lemma_Count_In
     (Sh : Shape_State; Cx : CE.Context; V, W : SA.Element_Array)
   is
      C0 : constant GF2_128.Element := Gadgets.Bits.Interpolate (0, 0);
      Ix : constant Natural := MH.W_E + 32 * 7;
   begin
      Lemma_E_Bit (Sh, Cx, V, W, 0, 0);
      if MH.Decode_Private (W).Count not in 1 .. Max_Blocks then
         Lemma_Pluck_Zero (Gadgets.Bits.Interpolate, 0);
         pragma Assert (SA.Same (W (Ix), C0));
         pragma Assert (MH.Is_Bit (W (Ix)));
         Field_GF2_128.Laws.Lemma_Not_Same (C0, GF2_128.Zero);
         Field_GF2_128.Laws.Lemma_Not_Same (C0, GF2_128.One);
         if W (Ix) = GF2_128.Zero then
            Field_GF2_128.Laws.Lemma_Same (W (Ix), GF2_128.Zero);
         else
            Field_GF2_128.Laws.Lemma_Same (W (Ix), GF2_128.One);
         end if;
         pragma Assert (False);
      end if;
   end Lemma_Count_In;

   --  Bit Q of word J of the state after block nb, as e holds it.
   procedure Lemma_E_State_Bit
     (Sh : Shape_State; Cx : CE.Context; V, W : SA.Element_Array;
      J  : State_Word; Q : Gadgets.Bit_Index)
   with Global => null,
        Pre  => CE.Context_Ok (Cx) and then B.Shape_Block_Ok (Sh, Cx)
                and then Shape_Chain (Sh, Cx)
                and then Plucker_Ok (Gadgets.Bits.Interpolate)
                and then Facts_At (Cx, V)
                and then W'First = 0 and then W'Last = MH.Private_Count - 1
                and then W_Is_V (W, V)
                and then MH.Bits_In (W, MH.W_E, MH.W_Blocks - MH.W_E)
                and then MH.Decode_Private (W).Count in 1 .. Max_Blocks
                and then CVG.Model_Fits
                and then
                (for all Bk in Block_Index =>
                   (for all J2 in Sha256.Word_Index =>
                      B.Block_X (Sh.Tw, Bk, V).H1 (J2)
                      = Gadgets.Bits_Of
                          (MH.State_After (MH.Decode_Private (W), Bk + 1)
                             (J2)))),
        Post => W (MH.W_E + 32 * (7 - J) + Q)
                = Gadgets.Bits_Of
                    (MH.State_After
                       (MH.Decode_Private (W),
                        Natural (MH.Decode_Private (W).Count))
                       (Sha256.Word_Index (J))) (Q);

   procedure Lemma_E_State_Bit
     (Sh : Shape_State; Cx : CE.Context; V, W : SA.Element_Array;
      J  : State_Word; Q : Gadgets.Bit_Index)
   is
      Cn : constant Natural := Natural (MH.Decode_Private (W).Count);
      Bk : constant Block_Index := Cn - 1;
      El : constant Word_Start := H1_El (Bk, J);
      R  : constant Word_Rec := Sh.Tw (Bk, 176 + J);
      Ix : constant Natural := MH.W_E + 32 * (7 - J) + Q;
   begin
      Lemma_E_Bit (Sh, Cx, V, W, J, Q);
      pragma Assert (El = Word_El (Bk, 176 + J));
      pragma Assert (Word_Rec_Ok (R, El, Sh.G1, Cx));
      Lemma_Unpack_At (R.U, El, R.W, Sh.G1, Cx, V);
      pragma Assert
        (Sel_Val (Cn, Max_Blocks - 1, 8 * J + Q / 4, V)
         = Packed_At (El, V) (Q / 4));
      pragma Assert
        (SA.Same (W (Ix), CVG.EvalV (R.W (Q), V)));
      pragma Assert
        (B.Block_X (Sh.Tw, Bk, V).H1 (Sha256.Word_Index (J)) (Q)
         = CVG.EvalV (R.W (Q), V));
   end Lemma_E_State_Bit;

   --  Bit T of byte I of e is bit T of byte 31 - I of the digest.
   procedure Lemma_E_Byte_Bit
     (W : SA.Element_Array; S : Sha256.State; I : Natural; T : Natural)
   with Global => null,
        Pre  => I <= 31 and then T <= 7
                and then W'First = 0 and then W'Last = MH.Private_Count - 1
                and then
                (for all Q in 8 * (I mod 4) .. 8 * (I mod 4) + 7 =>
                   W (MH.W_E + 32 * (7 - (7 - I / 4)) + Q)
                   = Gadgets.Bits_Of (S (Sha256.Word_Index (7 - I / 4)))
                       (Q)),
        Post => Bit_Set
                  (Interfaces.Unsigned_64 (MH.Byte_At (W, MH.W_E + 8 * I)),
                   T)
                = Bit_Set
                    (Interfaces.Unsigned_64 (MH.Digest_Of (S) (31 - I)), T);

   procedure Lemma_E_Byte_Bit
     (W : SA.Element_Array; S : Sha256.State; I : Natural; T : Natural)
   is
      X : constant Interfaces.Unsigned_8 := MH.Byte_At (W, MH.W_E + 8 * I);
      D : constant Interfaces.Unsigned_8 := MH.Digest_Of (S) (31 - I);
      Wd : constant Interfaces.Unsigned_32 :=
        S (Sha256.Word_Index (7 - I / 4));
   begin
      pragma Assert (32 * (I / 4) + 8 * (I mod 4) = 8 * I);
      pragma Assert ((31 - I) / 4 = 7 - I / 4);
      pragma Assert (24 - 8 * ((31 - I) mod 4) = 8 * (I mod 4));
      pragma Assert
        (for all K in 0 .. 7 => MH.Is_Bit (W (MH.W_E + 8 * I + K)));
      Lemma_Byte_Bits (W, MH.W_E + 8 * I);
      --  Bit T of the byte is element 8 * I + T of e, bit
      --  8 * (I mod 4) + T of the word.
      pragma Assert
        (MH.W_E + 32 * (7 - (7 - I / 4)) + (8 * (I mod 4) + T)
         = MH.W_E + 8 * I + T);
      pragma Assert
        (W (MH.W_E + 8 * I + T)
         = Gadgets.Bits_Of (Wd) (8 * (I mod 4) + T));
      pragma Assert
        ((Interfaces.Shift_Right (X, T) and 1)
         = MH.Bit_Value (W (MH.W_E + 8 * I + T)));
      pragma Assert
        (MH.Bit_Value (Gadgets.Bits_Of (Wd) (8 * (I mod 4) + T))
         = (if (Interfaces.Shift_Right (Wd, 8 * (I mod 4) + T) and 1) = 1
            then 1 else 0));
      pragma Assert
        (((Interfaces.Shift_Right (X, T) and 1) = 1)
         = ((Interfaces.Shift_Right (Wd, 8 * (I mod 4) + T) and 1) = 1));
      pragma Assert
        (((Interfaces.Shift_Right (D, T) and 1) = 1)
         = ((Interfaces.Shift_Right (Wd, 8 * (I mod 4) + T) and 1) = 1));
   end Lemma_E_Byte_Bit;

   --  Byte I of e is byte 31 - I of the digest.
   procedure Lemma_E_Byte
     (W : SA.Element_Array; S : Sha256.State; I : Natural)
   with Global => null,
        Pre  => I <= 31
                and then W'First = 0 and then W'Last = MH.Private_Count - 1
                and then
                (for all Q in 8 * (I mod 4) .. 8 * (I mod 4) + 7 =>
                   W (MH.W_E + 32 * (7 - (7 - I / 4)) + Q)
                   = Gadgets.Bits_Of (S (Sha256.Word_Index (7 - I / 4)))
                       (Q)),
        Post => MH.Byte_At (W, MH.W_E + 8 * I)
                = MH.Digest_Of (S) (31 - I);

   procedure Lemma_E_Byte
     (W : SA.Element_Array; S : Sha256.State; I : Natural)
   is
      X : constant Interfaces.Unsigned_8 := MH.Byte_At (W, MH.W_E + 8 * I);
      D : constant Interfaces.Unsigned_8 := MH.Digest_Of (S) (31 - I);
   begin
      for T in 0 .. 7 loop
         Lemma_E_Byte_Bit (W, S, I, T);
         pragma Loop_Invariant
           (for all T2 in 0 .. T =>
              Bit_Set (Interfaces.Unsigned_64 (X), T2)
              = Bit_Set (Interfaces.Unsigned_64 (D), T2));
      end loop;
      Lemma_Bits_Eq
        (Interfaces.Unsigned_64 (X), Interfaces.Unsigned_64 (D));
   end Lemma_E_Byte;

   procedure Lemma_Assert_Hash
     (Sh : Shape_State; Cx : CE.Context; V, W : SA.Element_Array)
   is
   begin
      Lemma_Count_In (Sh, Cx, V, W);
      pragma Assert (W_At_V (W, V));
      pragma Assert
        (MH.Bits_In (W, MH.W_Message, 8 * MH.Message_Bytes));
      Lemma_Chain_Blocks (Sh, Cx, V, W);
      declare
         Dp : constant MH.Private_Part := MH.Decode_Private (W);
         S  : constant Sha256.State :=
           MH.State_After (Dp, Natural (Dp.Count));
      begin
         for I in 0 .. 31 loop
            for Q in 8 * (I mod 4) .. 8 * (I mod 4) + 7 loop
               Lemma_E_State_Bit (Sh, Cx, V, W, 7 - I / 4, Q);
               pragma Loop_Invariant
                 (for all Q2 in 8 * (I mod 4) .. Q =>
                    W (MH.W_E + 32 * (7 - (7 - I / 4)) + Q2)
                    = Gadgets.Bits_Of (S (Sha256.Word_Index (7 - I / 4)))
                        (Q2));
            end loop;
            Lemma_E_Byte (W, S, I);
            pragma Assert (Dp.E (I) = MH.Signed_Digest (Dp) (31 - I));
            pragma Loop_Invariant
              (for all I2 in 0 .. I =>
                 Dp.E (I2) = MH.Signed_Digest (Dp) (31 - I2));
         end loop;
      end;
   end Lemma_Assert_Hash;

end Catalogue_Hash.Chain;
