pragma SPARK_Mode (On);

with Bytes;
with Field_GF2_128.Laws;

package body Catalogue_Hash.Tail is

   use type Interfaces.Unsigned_8;

   --  0 and 1 are not the same element.
   procedure Field_Zero_Not_One
   with Global => null,
        Post => not SA.Same (SA.Zero, SA.One);

   procedure Field_Zero_Not_One is
   begin
      Field_GF2_128.Laws.Lemma_Not_Same (SA.Zero, SA.One);
   end Field_Zero_Not_One;

   --  The facts of the lemmas' preconditions that every step reads: the
   --  message's bits as Chain's lemmas take them.
   procedure Lemma_W_Parts (V, W : SA.Element_Array)
   with Global => null,
        Pre  => W'First = 0 and then W'Last = MH.Private_Count - 1
                and then C.W_Is_V (W, V)
                and then MH.Bits_In (W, MH.W_E, MH.W_Blocks - MH.W_E),
        Post => C.W_At_V (W, V)
                and then
                MH.Bits_In (W, MH.W_Message, 8 * MH.Message_Bytes);

   procedure Lemma_W_Parts (V, W : SA.Element_Array) is null;

   ------------------------
   -- Lemma_Zero_Padding --
   ------------------------

   --  The record of byte J of block I, from Shape_Zero alone. Pad_Ok
   --  and Byte_Val are hidden in the body, so that the provers take the
   --  instance from the quantifier without unfolding them.
   procedure Lemma_Pad_At
     (Sh : Shape_State; Cx : CE.Context; I : Block_Index; J : Block_Byte)
   with Global => null,
        Pre  => CE.Context_Ok (Cx) and then Shape_Zero (Sh, Cx),
        Post => Pad_Ok (Sh.Zt.Pd (I, J), Sh.Zt.Bk (I).Want, I, J, Cx);

   procedure Lemma_Pad_At
     (Sh : Shape_State; Cx : CE.Context; I : Block_Index; J : Block_Byte)
   is
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Pad_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Byte_Val);
   begin
      null;
   end Lemma_Pad_At;

   --  Byte J of block I: zero when nb <= I.
   procedure Lemma_Pad_Byte
     (Sh : Shape_State; Cx : CE.Context; V, W : SA.Element_Array;
      I  : Block_Index; J : Block_Byte)
   with Global => null,
        Pre  => CE.Context_Ok (Cx) and then Shape_Zero (Sh, Cx)
                and then Facts_At (Cx, V)
                and then W'First = 0 and then W'Last = MH.Private_Count - 1
                and then C.W_At_V (W, V)
                and then MH.Bits_In (W, MH.W_Message, 8 * MH.Message_Bytes)
                and then CVG.Model_Fits
                and then Is_B (CVG.EvalV (Sh.Zt.Bk (I).Want, V))
                and then
                B_Of (CVG.EvalV (Sh.Zt.Bk (I).Want, V))
                = (Natural (MH.Decode_Private (W).Count) <= I),
        Post => (if Natural (MH.Decode_Private (W).Count) <= I then
                   MH.Preimage_Byte (MH.Decode_Private (W), 64 * I + J)
                   = 0);

   procedure Lemma_Pad_Byte
     (Sh : Shape_State; Cx : CE.Context; V, W : SA.Element_Array;
      I  : Block_Index; J : Block_Byte)
   is
      --  The bits are compared as they are named, without the shifts
      --  of Bit_Set: Lemma_Bits_Eq gives what the end needs of them.
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Bit_Set);
      R  : constant Pad_Rec := Sh.Zt.Pd (I, J);
      Pb : constant Interfaces.Unsigned_64 :=
        Interfaces.Unsigned_64
          (MH.Preimage_Byte (MH.Decode_Private (W), 64 * I + J));
   begin
      Lemma_Pad_At (Sh, Cx, I, J);
      pragma Assert (Pad_Ok (R, Sh.Zt.Bk (I).Want, I, J, Cx));
      for T in 0 .. 7 loop
         C.Lemma_Byte_Val_At (64 * I + J, T, V, W);
         CVG.Lemma_EvalV_Cong (R.A (T), Byte_Val (64 * I + J, T), V);
         --  This step's bit alone, so that the invariant only adds it.
         pragma Assert
           (Is_B (CVG.EvalV (R.A (T), V))
            and then B_Of (CVG.EvalV (R.A (T), V)) = Bit_Set (Pb, T));
         pragma Loop_Invariant
           (for all T2 in 0 .. T =>
              Is_B (CVG.EvalV (R.A (T2), V))
              and then B_Of (CVG.EvalV (R.A (T2), V)) = Bit_Set (Pb, T2));
      end loop;
      Lemma_Veq_At (R.Z, R.A, 0, R.Zr, Cx, V);
      C.Lemma_Bits_Eq (Pb, 0);
      pragma Assert (B_Of (CVG.EvalV (R.Zr, V)) = (Pb = 0));
      CVG.Lemma_EvalV_Cong (R.W, Sh.Zt.Bk (I).Want, V);
      Lemma_Imp_At (R.Im, R.W, R.Zr, Cx, V);
   end Lemma_Pad_Byte;

   --  N is below the count Cn exactly when Above_Of holds of nb's bits,
   --  which are Cn's bits at V.
   procedure Lemma_Above_Count
     (Nb : Bit8; Cn, N : Interfaces.Unsigned_64; V : SA.Element_Array)
   with Global => null,
        Pre  => CVG.Model_Fits and then Cn < 256 and then N < 256
                and then
                (for all T in 0 .. 7 =>
                   B_Of (CVG.EvalV (Nb (T), V)) = Bit_Set (Cn, T)),
        Post => Above_Of (Nb, N, V) = (N < Cn);

   procedure Lemma_Above_Count
     (Nb : Bit8; Cn, N : Interfaces.Unsigned_64; V : SA.Element_Array)
   is
      --  The bits are compared as they are named, without the shifts
      --  of Bit_Set or the equality of B_Of.
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Bit_Set);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", B_Of);
   begin
      C.Lemma_Bits_Above (Cn, N);
      for K in 0 .. 7 loop
         pragma Assert
           (Above_At (Nb, N, K, V)
            = (Bit_Set (Cn, K) and then not Bit_Set (N, K)
               and then
               (for all J in K + 1 .. 7 =>
                  Bit_Set (Cn, J) = Bit_Set (N, J))));
         pragma Loop_Invariant
           (for all K2 in 0 .. K =>
              Above_At (Nb, N, K2, V)
              = (Bit_Set (Cn, K2) and then not Bit_Set (N, K2)
                 and then
                 (for all J in K2 + 1 .. 7 =>
                    Bit_Set (Cn, J) = Bit_Set (N, J))));
      end loop;
   end Lemma_Above_Count;

   procedure Lemma_Zero_Padding
     (Sh : Shape_State; Cx : CE.Context; V, W : SA.Element_Array)
   is
      Cn : constant Interfaces.Unsigned_64 :=
        Interfaces.Unsigned_64 (MH.Decode_Private (W).Count);
   begin
      Lemma_W_Parts (V, W);
      C.Lemma_Nb_At (Sh.Nb, V, W);
      for I in Block_Index loop
         Lemma_Vleq_At
           (Sh.Zt.Bk (I).Q, Sh.Nb, Interfaces.Unsigned_64 (I),
            Sh.Zt.Bk (I).Want, Cx, V);
         Lemma_Above_Count (Sh.Nb, Cn, Interfaces.Unsigned_64 (I), V);
         pragma Assert
           (Above_Of (Sh.Nb, Interfaces.Unsigned_64 (I), V)
            = (Interfaces.Unsigned_64 (I) < Cn));
         for J in Block_Byte loop
            Lemma_Pad_Byte (Sh, Cx, V, W, I, J);
            pragma Loop_Invariant
              (for all J2 in 0 .. J =>
                 (if Natural (MH.Decode_Private (W).Count) <= I then
                    MH.Preimage_Byte (MH.Decode_Private (W), 64 * I + J2)
                    = 0));
         end loop;
         pragma Loop_Invariant
           (for all I2 in 0 .. I =>
              (if Natural (MH.Decode_Private (W).Count) <= I2 then
                 (for all J in 0 .. 63 =>
                    MH.Preimage_Byte (MH.Decode_Private (W), 64 * I2 + J)
                    = 0)));
      end loop;
   end Lemma_Zero_Padding;

   --------------------
   -- Lemma_Find_Len --
   --------------------

   --  Bit J of a big-endian 64-bit length is bit J mod 8 of its byte
   --  7 - J / 8.
   procedure Lemma_Be_64_Bit (B : Bytes.Bytes_8; J : Len_Bit)
   with Global => null,
        Post => ((Interfaces.Shift_Right (MH.Be_64 (B), J) and 1) = 1)
                = Bit_Set (Interfaces.Unsigned_64 (B (7 - J / 8)), J mod 8);

   procedure Lemma_Be_64_Bit (B : Bytes.Bytes_8; J : Len_Bit) is null;

   --  The bit of the length that block I gives: bit J mod 8 of its byte
   --  63 - J / 8 when it is block nb.
   function Len_Bit_Of (W : SA.Element_Array; I : Block_Index; J : Len_Bit)
     return Boolean
   is (Natural (MH.Decode_Private (W).Count) = I + 1
       and then
       Bit_Set
         (Interfaces.Unsigned_64
            (MH.Preimage_Byte (MH.Decode_Private (W), 64 * I + 63 - J / 8)),
          J mod 8))
   with Global => null,
        Pre => W'First = 0 and then W'Last = MH.Private_Count - 1;

   --  The bit of the length after the blocks up to I.
   function Len_Upto_Of
     (W : SA.Element_Array; I : Block_Index; J : Len_Bit) return Boolean
   is (Natural (MH.Decode_Private (W).Count) in 1 .. I + 1
       and then
       Bit_Set
         (Interfaces.Unsigned_64
            (MH.Preimage_Byte
               (MH.Decode_Private (W),
                64 * Natural (MH.Decode_Private (W).Count) - 1 - J / 8)),
          J mod 8))
   with Global => null,
        Pre => W'First = 0 and then W'Last = MH.Private_Count - 1;

   --  The record of bit J of block I, from Shape_Length alone, Len_Ok
   --  and Byte_Val hidden as in Lemma_Pad_At.
   procedure Lemma_Len_At
     (Sh : Shape_State; Cx : CE.Context; I : Block_Index; J : Len_Bit)
   with Global => null,
        Pre  => CE.Context_Ok (Cx) and then Shape_Length (Sh, Cx),
        Post => Len_Ok (Sh.Lg.Ln (I, J), Sh.Lg.Bk (I).Isblk,
                        (if I = 0 then CVG.Zero_Value
                         else Sh.Lg.Ln (I - 1, J).S),
                        I, J, Cx);

   procedure Lemma_Len_At
     (Sh : Shape_State; Cx : CE.Context; I : Block_Index; J : Len_Bit)
   is
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Len_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Byte_Val);
   begin
      null;
   end Lemma_Len_At;

   --  One step of find_len, block I and bit J.
   procedure Lemma_Len_Step
     (Sh : Shape_State; Cx : CE.Context; V, W : SA.Element_Array;
      I  : Block_Index; J : Len_Bit)
   with Global => null,
        Pre  => CE.Context_Ok (Cx) and then Shape_Length (Sh, Cx)
                and then Facts_At (Cx, V)
                and then W'First = 0 and then W'Last = MH.Private_Count - 1
                and then C.W_At_V (W, V)
                and then MH.Bits_In (W, MH.W_Message, 8 * MH.Message_Bytes)
                and then CVG.Model_Fits
                and then Is_B (CVG.EvalV (Sh.Lg.Bk (I).Isblk, V))
                and then
                B_Of (CVG.EvalV (Sh.Lg.Bk (I).Isblk, V))
                = (Natural (MH.Decode_Private (W).Count) = I + 1)
                and then
                (if I > 0 then
                   Is_B (CVG.EvalV (Sh.Lg.Ln (I - 1, J).S, V))
                   and then
                   B_Of (CVG.EvalV (Sh.Lg.Ln (I - 1, J).S, V))
                   = Len_Upto_Of (W, I - 1, J)),
        Post => Is_B (CVG.EvalV (Sh.Lg.Ln (I, J).S, V))
                and then
                B_Of (CVG.EvalV (Sh.Lg.Ln (I, J).S, V))
                = Len_Upto_Of (W, I, J);

   procedure Lemma_Len_Step
     (Sh : Shape_State; Cx : CE.Context; V, W : SA.Element_Array;
      I  : Block_Index; J : Len_Bit)
   is
      R : constant Len_Rec := Sh.Lg.Ln (I, J);
   begin
      Lemma_Len_At (Sh, Cx, I, J);
      pragma Assert
        (Len_Ok (R, Sh.Lg.Bk (I).Isblk,
                 (if I = 0 then CVG.Zero_Value else Sh.Lg.Ln (I - 1, J).S),
                 I, J, Cx));
      C.Lemma_Byte_Val_At (64 * I + 63 - J / 8, J mod 8, V, W);
      CVG.Lemma_EvalV_Cong
        (R.Bv, Byte_Val (64 * I + 63 - J / 8, J mod 8), V);
      CVG.Lemma_EvalV_Cong (R.Ib, Sh.Lg.Bk (I).Isblk, V);
      Lemma_And_At (R.Tm, R.Ib, R.Bv, R.T, Cx, V);
      pragma Assert (B_Of (CVG.EvalV (R.T, V)) = Len_Bit_Of (W, I, J));
      if I = 0 then
         CVG.Lemma_EvalV_Cong (R.Pv, CVG.Zero_Value, V);
         CVG.Lemma_Const_Value (CVG.Zero_Value, V);
         Field_Zero_Not_One;
         pragma Assert (Is_B (CVG.EvalV (R.Pv, V)));
         pragma Assert (not B_Of (CVG.EvalV (R.Pv, V)));
      else
         CVG.Lemma_EvalV_Cong (R.Pv, Sh.Lg.Ln (I - 1, J).S, V);
      end if;
      Lemma_Xor_At (R.Pv, R.T, R.S, V);
   end Lemma_Len_Step;

   --  find_len over the bits of block I. Len_Upto_Of hidden, so that
   --  the loop carries the steps' facts without unfolding the decoding.
   procedure Lemma_Len_Block
     (Sh : Shape_State; Cx : CE.Context; V, W : SA.Element_Array;
      I  : Block_Index)
   with Global => null,
        Pre  => CE.Context_Ok (Cx) and then Shape_Length (Sh, Cx)
                and then Facts_At (Cx, V)
                and then W'First = 0 and then W'Last = MH.Private_Count - 1
                and then C.W_At_V (W, V)
                and then MH.Bits_In (W, MH.W_Message, 8 * MH.Message_Bytes)
                and then CVG.Model_Fits
                and then Is_B (CVG.EvalV (Sh.Lg.Bk (I).Isblk, V))
                and then
                B_Of (CVG.EvalV (Sh.Lg.Bk (I).Isblk, V))
                = (Natural (MH.Decode_Private (W).Count) = I + 1)
                and then
                (if I > 0 then
                   (for all J in Len_Bit =>
                      Is_B (CVG.EvalV (Sh.Lg.Ln (I - 1, J).S, V))
                      and then
                      B_Of (CVG.EvalV (Sh.Lg.Ln (I - 1, J).S, V))
                      = Len_Upto_Of (W, I - 1, J))),
        Post => (for all J in Len_Bit =>
                   Is_B (CVG.EvalV (Sh.Lg.Ln (I, J).S, V))
                   and then
                   B_Of (CVG.EvalV (Sh.Lg.Ln (I, J).S, V))
                   = Len_Upto_Of (W, I, J));

   procedure Lemma_Len_Block
     (Sh : Shape_State; Cx : CE.Context; V, W : SA.Element_Array;
      I  : Block_Index)
   is
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Len_Upto_Of);
   begin
      for J in Len_Bit loop
         Lemma_Len_Step (Sh, Cx, V, W, I, J);
         pragma Loop_Invariant
           (for all J2 in 0 .. J =>
              Is_B (CVG.EvalV (Sh.Lg.Ln (I, J2).S, V))
              and then
              B_Of (CVG.EvalV (Sh.Lg.Ln (I, J2).S, V))
              = Len_Upto_Of (W, I, J2));
      end loop;
   end Lemma_Len_Block;

   --  Bit J of the length after the last block is bit J of the signed
   --  length, read big-endian from block nb's last eight bytes.
   procedure Lemma_Len_Bit (W : SA.Element_Array; J : Len_Bit)
   with Global => null,
        Pre  => W'First = 0 and then W'Last = MH.Private_Count - 1,
        Post => Len_Upto_Of (W, Max_Blocks - 1, J)
                = ((Interfaces.Shift_Right
                      (MH.Signed_Length (MH.Decode_Private (W)), J)
                    and 1) = 1);

   procedure Lemma_Len_Bit (W : SA.Element_Array; J : Len_Bit) is
      Dp : constant MH.Private_Part := MH.Decode_Private (W);
   begin
      if Natural (Dp.Count) in 1 .. Max_Blocks then
         Lemma_Be_64_Bit
           ([for K in 0 .. 7 =>
               MH.Preimage_Byte (Dp, 64 * Natural (Dp.Count) - 8 + K)],
            J);
      end if;
   end Lemma_Len_Bit;

   procedure Lemma_Find_Len
     (Sh : Shape_State; Cx : CE.Context; V, W : SA.Element_Array)
   is
      --  The steps' facts carried, not unfolded (Lemma_Len_Block,
      --  Lemma_Len_Bit).
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Len_Upto_Of);
      Cn : constant Interfaces.Unsigned_64 :=
        Interfaces.Unsigned_64 (MH.Decode_Private (W).Count);
      Dp : constant MH.Private_Part := MH.Decode_Private (W);
   begin
      Lemma_W_Parts (V, W);
      C.Lemma_Nb_At (Sh.Nb, V, W);
      for I in Block_Index loop
         Lemma_Veq_At
           (Sh.Lg.Bk (I).Q, Sh.Nb, Interfaces.Unsigned_64 (I + 1),
            Sh.Lg.Bk (I).Isblk, Cx, V);
         C.Lemma_Bits_Eq (Cn, Interfaces.Unsigned_64 (I + 1));
         Lemma_Len_Block (Sh, Cx, V, W, I);
         pragma Loop_Invariant
           (for all J in Len_Bit =>
              Is_B (CVG.EvalV (Sh.Lg.Ln (I, J).S, V))
              and then
              B_Of (CVG.EvalV (Sh.Lg.Ln (I, J).S, V))
              = Len_Upto_Of (W, I, J));
      end loop;
      for J in Len_Bit loop
         Lemma_Len_Bit (W, J);
         pragma Loop_Invariant
           (for all J2 in 0 .. J =>
              Len_Upto_Of (W, Max_Blocks - 1, J2)
              = ((Interfaces.Shift_Right (MH.Signed_Length (Dp), J2)
                  and 1) = 1));
      end loop;
   end Lemma_Find_Len;

   ------------------------
   -- Lemma_Extract_Vind --
   ------------------------

   procedure Lemma_Extract_Vind
     (Sh : Shape_State; Cx : CE.Context; V, W : SA.Element_Array)
   is
      L : constant Interfaces.Unsigned_64 :=
        MH.Signed_Length (MH.Decode_Private (W));
   begin
      Lemma_Find_Len (Sh, Cx, V, W);
      for J in Len_Bit loop
         if J < 3 or else J >= 15 then
            CVG.Lemma_EvalV_Cong
              (Sh.Lg.Vd (J).X, Sh.Lg.Ln (Max_Blocks - 1, J).S, V);
            CE.Lemma_Done_At (Sh.Lg.Vd (J).A, Sh.Lg.Vd (J).X, Cx, V);
            Field_Zero_Not_One;
            pragma Assert ((Interfaces.Shift_Right (L, J) and 1) = 0);
         end if;
         pragma Loop_Invariant
           (for all J2 in 0 .. J =>
              (if J2 < 3 or else J2 >= 15 then
                 (Interfaces.Shift_Right (L, J2) and 1) = 0));
      end loop;
      pragma Assert ((Interfaces.Shift_Right (L, 0) and 1) = 0);
      pragma Assert ((Interfaces.Shift_Right (L, 1) and 1) = 0);
      pragma Assert ((Interfaces.Shift_Right (L, 2) and 1) = 0);
      pragma Assert ((L and 7) = 0);
      pragma Assert (L mod 8 = 0);
      --  From bit 63 down to bit 15, the bits from J up are zero.
      for J in reverse 15 .. 63 loop
         pragma Assert ((Interfaces.Shift_Right (L, J) and 1) = 0);
         pragma Assert
           (if J = 63 then Interfaces.Shift_Right (L, J) <= 1
            else
              Interfaces.Shift_Right (L, J)
              = 2 * Interfaces.Shift_Right (L, J + 1)
                + (Interfaces.Shift_Right (L, J) and 1));
         pragma Loop_Invariant (Interfaces.Shift_Right (L, J) = 0);
      end loop;
      pragma Assert (Interfaces.Shift_Right (L, 15) = 0);
      pragma Assert (L mod 8 = 0 and then L < 2 ** 15);
   end Lemma_Extract_Vind;

end Catalogue_Hash.Tail;
