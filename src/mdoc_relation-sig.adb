pragma SPARK_Mode (On);

package body Mdoc_Relation.Sig is

   ------------------------
   -- Lemma_Limb_Of_Bits --
   ------------------------

   --  Bit by bit, in Unsigned_64 where the provers reason on bit
   --  vectors: after T steps the accumulator is the low T bits of L.
   procedure Lemma_Limb_Of_Bits
     (A : SAP.Element_Array; Pos : Natural; L : Unsigned_64)
   is
   begin
      pragma Assert (F.One /= F.Zero);
      for T in 1 .. 64 loop
         pragma Assert
           (Bit_Value (A (Pos + T - 1)) = (Shift_Right (L, T - 1) and 1));
         pragma Loop_Invariant
           (Limb_Of_Bits (A, Pos, T) = (L and Low_Mask (T)));
      end loop;
   end Lemma_Limb_Of_Bits;

   -----------------
   -- Lemma_Gf_At --
   -----------------

   procedure Lemma_Gf_At
     (A : SAP.Element_Array; Pos : Natural; G : GF2_128.Element)
   is
   begin
      Lemma_Limb_Of_Bits (A, Pos, G.Limbs (0));
      Lemma_Limb_Of_Bits (A, Pos + 64, G.Limbs (1));
   end Lemma_Gf_At;

   -----------------------
   -- Lemma_Packed_Limb --
   -----------------------

   --  One step on bit vectors alone, in a context that holds only its
   --  two facts: the low T - 1 bits of L, with bit T - 1 of L set in
   --  its place, are the low T bits of L.
   procedure Lemma_Low_Mask_Step (Acc, B, L : Unsigned_64; T : Positive)
   with
     Global => null,
     Pre    => T <= 64
               and then Acc = (L and Low_Mask (T - 1))
               and then B = (Shift_Right (L, T - 1) and 1),
     Post   => (Acc or Shift_Left (B, T - 1)) = (L and Low_Mask (T));

   procedure Lemma_Low_Mask_Step (Acc, B, L : Unsigned_64; T : Positive) is
   null;

   procedure Lemma_Packed_Limb
     (W : SAP.Element_Array; Pos, J : Natural; L : Unsigned_64)
   is
   begin
      pragma Assert (Packed_Limb_Acc (W, Pos, J, 0) = 0);
      for T in 1 .. 64 loop
         pragma Assert
           (Packed_Bit (W, Pos, 64 * J + T - 1)
            = (Shift_Right (L, T - 1) and 1));
         pragma Assert
           (Packed_Limb_Acc (W, Pos, J, T)
            = (Packed_Limb_Acc (W, Pos, J, T - 1)
               or Shift_Left (Packed_Bit (W, Pos, 64 * J + T - 1), T - 1)));
         Lemma_Low_Mask_Step
           (Packed_Limb_Acc (W, Pos, J, T - 1),
            Packed_Bit (W, Pos, 64 * J + T - 1), L, T);
         pragma Loop_Invariant
           (Packed_Limb_Acc (W, Pos, J, T) = (L and Low_Mask (T)));
      end loop;
   end Lemma_Packed_Limb;

end Mdoc_Relation.Sig;
