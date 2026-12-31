pragma SPARK_Mode (On);

with Field_GF2_128.Laws;
with Catalogue_Hash.Tail;

package body Catalogue_Mso.Clauses is

   use type Interfaces.Unsigned_8;

   subtype U64 is Interfaces.Unsigned_64;

   -------------------------
   -- Lemma_Bits_Above_12 --
   -------------------------

   procedure Lemma_Bits_Above_12 (C, N : Interfaces.Unsigned_64) is

      --  At bit K, C has 1 and N has 0, and above K they agree.
      function Ab (K : Natural) return Boolean is
        (CH.Bit_Set (C, K) and then not CH.Bit_Set (N, K)
         and then
         (for all J in K + 1 .. 11 =>
            CH.Bit_Set (C, J) = CH.Bit_Set (N, J)))
      with Pre => K <= 11;

   begin
      --  From the top: the bits from K up compare as the numbers
      --  shifted right by K.
      pragma Assert (Interfaces.Shift_Right (C, 12) = 0);
      pragma Assert (Interfaces.Shift_Right (N, 12) = 0);
      --  Bit 11.
      pragma Assert (Interfaces.Shift_Right (C, 12) = Interfaces.Shift_Right (Interfaces.Shift_Right (C, 11), 1));
      pragma Assert (Interfaces.Shift_Right (C, 12) < 4_096);
      pragma Assert
        (Interfaces.Shift_Right (C, 11) = 2 * Interfaces.Shift_Right (C, 12) + (Interfaces.Shift_Right (C, 11) and 1));
      pragma Assert ((Interfaces.Shift_Right (C, 11) and 1) <= 1);
      pragma Assert (CH.Bit_Set (C, 11) = ((Interfaces.Shift_Right (C, 11) and 1) = 1));
      pragma Assert (Interfaces.Shift_Right (N, 12) = Interfaces.Shift_Right (Interfaces.Shift_Right (N, 11), 1));
      pragma Assert (Interfaces.Shift_Right (N, 12) < 4_096);
      pragma Assert
        (Interfaces.Shift_Right (N, 11) = 2 * Interfaces.Shift_Right (N, 12) + (Interfaces.Shift_Right (N, 11) and 1));
      pragma Assert ((Interfaces.Shift_Right (N, 11) and 1) <= 1);
      pragma Assert (CH.Bit_Set (N, 11) = ((Interfaces.Shift_Right (N, 11) and 1) = 1));
      pragma Assert
        ((Interfaces.Shift_Right (C, 11) = Interfaces.Shift_Right (N, 11))
         = (Interfaces.Shift_Right (C, 12) = Interfaces.Shift_Right (N, 12)
            and then (Interfaces.Shift_Right (C, 11) and 1) = (Interfaces.Shift_Right (N, 11) and 1)));
      pragma Assert
        ((Interfaces.Shift_Right (N, 11) < Interfaces.Shift_Right (C, 11))
         = (Interfaces.Shift_Right (N, 12) < Interfaces.Shift_Right (C, 12)
            or else (Interfaces.Shift_Right (N, 12) = Interfaces.Shift_Right (C, 12)
                     and then (Interfaces.Shift_Right (N, 11) and 1) = 0
                     and then (Interfaces.Shift_Right (C, 11) and 1) = 1)));
      pragma Assert
        ((Interfaces.Shift_Right (C, 11) = Interfaces.Shift_Right (N, 11))
         = (for all J in 11 .. 11 => CH.Bit_Set (C, J) = CH.Bit_Set (N, J)));
      pragma Assert
        (Ab (11) = (CH.Bit_Set (C, 11) and then not CH.Bit_Set (N, 11)
                   and then Interfaces.Shift_Right (C, 12) = Interfaces.Shift_Right (N, 12)));
      pragma Assert
        ((Interfaces.Shift_Right (N, 11) < Interfaces.Shift_Right (C, 11))
         = (for some J in 11 .. 11 => Ab (J)));
      --  Bit 10.
      pragma Assert (Interfaces.Shift_Right (C, 11) = Interfaces.Shift_Right (Interfaces.Shift_Right (C, 10), 1));
      pragma Assert (Interfaces.Shift_Right (C, 11) < 4_096);
      pragma Assert
        (Interfaces.Shift_Right (C, 10) = 2 * Interfaces.Shift_Right (C, 11) + (Interfaces.Shift_Right (C, 10) and 1));
      pragma Assert ((Interfaces.Shift_Right (C, 10) and 1) <= 1);
      pragma Assert (CH.Bit_Set (C, 10) = ((Interfaces.Shift_Right (C, 10) and 1) = 1));
      pragma Assert (Interfaces.Shift_Right (N, 11) = Interfaces.Shift_Right (Interfaces.Shift_Right (N, 10), 1));
      pragma Assert (Interfaces.Shift_Right (N, 11) < 4_096);
      pragma Assert
        (Interfaces.Shift_Right (N, 10) = 2 * Interfaces.Shift_Right (N, 11) + (Interfaces.Shift_Right (N, 10) and 1));
      pragma Assert ((Interfaces.Shift_Right (N, 10) and 1) <= 1);
      pragma Assert (CH.Bit_Set (N, 10) = ((Interfaces.Shift_Right (N, 10) and 1) = 1));
      pragma Assert
        ((Interfaces.Shift_Right (C, 10) = Interfaces.Shift_Right (N, 10))
         = (Interfaces.Shift_Right (C, 11) = Interfaces.Shift_Right (N, 11)
            and then (Interfaces.Shift_Right (C, 10) and 1) = (Interfaces.Shift_Right (N, 10) and 1)));
      pragma Assert
        ((Interfaces.Shift_Right (N, 10) < Interfaces.Shift_Right (C, 10))
         = (Interfaces.Shift_Right (N, 11) < Interfaces.Shift_Right (C, 11)
            or else (Interfaces.Shift_Right (N, 11) = Interfaces.Shift_Right (C, 11)
                     and then (Interfaces.Shift_Right (N, 10) and 1) = 0
                     and then (Interfaces.Shift_Right (C, 10) and 1) = 1)));
      pragma Assert
        ((Interfaces.Shift_Right (C, 10) = Interfaces.Shift_Right (N, 10))
         = (for all J in 10 .. 11 => CH.Bit_Set (C, J) = CH.Bit_Set (N, J)));
      pragma Assert
        (Ab (10) = (CH.Bit_Set (C, 10) and then not CH.Bit_Set (N, 10)
                   and then Interfaces.Shift_Right (C, 11) = Interfaces.Shift_Right (N, 11)));
      pragma Assert
        ((Interfaces.Shift_Right (N, 10) < Interfaces.Shift_Right (C, 10))
         = (for some J in 10 .. 11 => Ab (J)));
      --  Bit 9.
      pragma Assert (Interfaces.Shift_Right (C, 10) = Interfaces.Shift_Right (Interfaces.Shift_Right (C, 9), 1));
      pragma Assert (Interfaces.Shift_Right (C, 10) < 4_096);
      pragma Assert
        (Interfaces.Shift_Right (C, 9) = 2 * Interfaces.Shift_Right (C, 10) + (Interfaces.Shift_Right (C, 9) and 1));
      pragma Assert ((Interfaces.Shift_Right (C, 9) and 1) <= 1);
      pragma Assert (CH.Bit_Set (C, 9) = ((Interfaces.Shift_Right (C, 9) and 1) = 1));
      pragma Assert (Interfaces.Shift_Right (N, 10) = Interfaces.Shift_Right (Interfaces.Shift_Right (N, 9), 1));
      pragma Assert (Interfaces.Shift_Right (N, 10) < 4_096);
      pragma Assert
        (Interfaces.Shift_Right (N, 9) = 2 * Interfaces.Shift_Right (N, 10) + (Interfaces.Shift_Right (N, 9) and 1));
      pragma Assert ((Interfaces.Shift_Right (N, 9) and 1) <= 1);
      pragma Assert (CH.Bit_Set (N, 9) = ((Interfaces.Shift_Right (N, 9) and 1) = 1));
      pragma Assert
        ((Interfaces.Shift_Right (C, 9) = Interfaces.Shift_Right (N, 9))
         = (Interfaces.Shift_Right (C, 10) = Interfaces.Shift_Right (N, 10)
            and then (Interfaces.Shift_Right (C, 9) and 1) = (Interfaces.Shift_Right (N, 9) and 1)));
      pragma Assert
        ((Interfaces.Shift_Right (N, 9) < Interfaces.Shift_Right (C, 9))
         = (Interfaces.Shift_Right (N, 10) < Interfaces.Shift_Right (C, 10)
            or else (Interfaces.Shift_Right (N, 10) = Interfaces.Shift_Right (C, 10)
                     and then (Interfaces.Shift_Right (N, 9) and 1) = 0
                     and then (Interfaces.Shift_Right (C, 9) and 1) = 1)));
      pragma Assert
        ((Interfaces.Shift_Right (C, 9) = Interfaces.Shift_Right (N, 9))
         = (for all J in 9 .. 11 => CH.Bit_Set (C, J) = CH.Bit_Set (N, J)));
      pragma Assert
        (Ab (9) = (CH.Bit_Set (C, 9) and then not CH.Bit_Set (N, 9)
                   and then Interfaces.Shift_Right (C, 10) = Interfaces.Shift_Right (N, 10)));
      pragma Assert
        ((Interfaces.Shift_Right (N, 9) < Interfaces.Shift_Right (C, 9))
         = (for some J in 9 .. 11 => Ab (J)));
      --  Bit 8.
      pragma Assert (Interfaces.Shift_Right (C, 9) = Interfaces.Shift_Right (Interfaces.Shift_Right (C, 8), 1));
      pragma Assert (Interfaces.Shift_Right (C, 9) < 4_096);
      pragma Assert
        (Interfaces.Shift_Right (C, 8) = 2 * Interfaces.Shift_Right (C, 9) + (Interfaces.Shift_Right (C, 8) and 1));
      pragma Assert ((Interfaces.Shift_Right (C, 8) and 1) <= 1);
      pragma Assert (CH.Bit_Set (C, 8) = ((Interfaces.Shift_Right (C, 8) and 1) = 1));
      pragma Assert (Interfaces.Shift_Right (N, 9) = Interfaces.Shift_Right (Interfaces.Shift_Right (N, 8), 1));
      pragma Assert (Interfaces.Shift_Right (N, 9) < 4_096);
      pragma Assert
        (Interfaces.Shift_Right (N, 8) = 2 * Interfaces.Shift_Right (N, 9) + (Interfaces.Shift_Right (N, 8) and 1));
      pragma Assert ((Interfaces.Shift_Right (N, 8) and 1) <= 1);
      pragma Assert (CH.Bit_Set (N, 8) = ((Interfaces.Shift_Right (N, 8) and 1) = 1));
      pragma Assert
        ((Interfaces.Shift_Right (C, 8) = Interfaces.Shift_Right (N, 8))
         = (Interfaces.Shift_Right (C, 9) = Interfaces.Shift_Right (N, 9)
            and then (Interfaces.Shift_Right (C, 8) and 1) = (Interfaces.Shift_Right (N, 8) and 1)));
      pragma Assert
        ((Interfaces.Shift_Right (N, 8) < Interfaces.Shift_Right (C, 8))
         = (Interfaces.Shift_Right (N, 9) < Interfaces.Shift_Right (C, 9)
            or else (Interfaces.Shift_Right (N, 9) = Interfaces.Shift_Right (C, 9)
                     and then (Interfaces.Shift_Right (N, 8) and 1) = 0
                     and then (Interfaces.Shift_Right (C, 8) and 1) = 1)));
      pragma Assert
        ((Interfaces.Shift_Right (C, 8) = Interfaces.Shift_Right (N, 8))
         = (for all J in 8 .. 11 => CH.Bit_Set (C, J) = CH.Bit_Set (N, J)));
      pragma Assert
        (Ab (8) = (CH.Bit_Set (C, 8) and then not CH.Bit_Set (N, 8)
                   and then Interfaces.Shift_Right (C, 9) = Interfaces.Shift_Right (N, 9)));
      pragma Assert
        ((Interfaces.Shift_Right (N, 8) < Interfaces.Shift_Right (C, 8))
         = (for some J in 8 .. 11 => Ab (J)));
      --  Bit 7.
      pragma Assert (Interfaces.Shift_Right (C, 8) = Interfaces.Shift_Right (Interfaces.Shift_Right (C, 7), 1));
      pragma Assert (Interfaces.Shift_Right (C, 8) < 4_096);
      pragma Assert
        (Interfaces.Shift_Right (C, 7) = 2 * Interfaces.Shift_Right (C, 8) + (Interfaces.Shift_Right (C, 7) and 1));
      pragma Assert ((Interfaces.Shift_Right (C, 7) and 1) <= 1);
      pragma Assert (CH.Bit_Set (C, 7) = ((Interfaces.Shift_Right (C, 7) and 1) = 1));
      pragma Assert (Interfaces.Shift_Right (N, 8) = Interfaces.Shift_Right (Interfaces.Shift_Right (N, 7), 1));
      pragma Assert (Interfaces.Shift_Right (N, 8) < 4_096);
      pragma Assert
        (Interfaces.Shift_Right (N, 7) = 2 * Interfaces.Shift_Right (N, 8) + (Interfaces.Shift_Right (N, 7) and 1));
      pragma Assert ((Interfaces.Shift_Right (N, 7) and 1) <= 1);
      pragma Assert (CH.Bit_Set (N, 7) = ((Interfaces.Shift_Right (N, 7) and 1) = 1));
      pragma Assert
        ((Interfaces.Shift_Right (C, 7) = Interfaces.Shift_Right (N, 7))
         = (Interfaces.Shift_Right (C, 8) = Interfaces.Shift_Right (N, 8)
            and then (Interfaces.Shift_Right (C, 7) and 1) = (Interfaces.Shift_Right (N, 7) and 1)));
      pragma Assert
        ((Interfaces.Shift_Right (N, 7) < Interfaces.Shift_Right (C, 7))
         = (Interfaces.Shift_Right (N, 8) < Interfaces.Shift_Right (C, 8)
            or else (Interfaces.Shift_Right (N, 8) = Interfaces.Shift_Right (C, 8)
                     and then (Interfaces.Shift_Right (N, 7) and 1) = 0
                     and then (Interfaces.Shift_Right (C, 7) and 1) = 1)));
      pragma Assert
        ((Interfaces.Shift_Right (C, 7) = Interfaces.Shift_Right (N, 7))
         = (for all J in 7 .. 11 => CH.Bit_Set (C, J) = CH.Bit_Set (N, J)));
      pragma Assert
        (Ab (7) = (CH.Bit_Set (C, 7) and then not CH.Bit_Set (N, 7)
                   and then Interfaces.Shift_Right (C, 8) = Interfaces.Shift_Right (N, 8)));
      pragma Assert
        ((Interfaces.Shift_Right (N, 7) < Interfaces.Shift_Right (C, 7))
         = (for some J in 7 .. 11 => Ab (J)));
      --  Bit 6.
      pragma Assert (Interfaces.Shift_Right (C, 7) = Interfaces.Shift_Right (Interfaces.Shift_Right (C, 6), 1));
      pragma Assert (Interfaces.Shift_Right (C, 7) < 4_096);
      pragma Assert
        (Interfaces.Shift_Right (C, 6) = 2 * Interfaces.Shift_Right (C, 7) + (Interfaces.Shift_Right (C, 6) and 1));
      pragma Assert ((Interfaces.Shift_Right (C, 6) and 1) <= 1);
      pragma Assert (CH.Bit_Set (C, 6) = ((Interfaces.Shift_Right (C, 6) and 1) = 1));
      pragma Assert (Interfaces.Shift_Right (N, 7) = Interfaces.Shift_Right (Interfaces.Shift_Right (N, 6), 1));
      pragma Assert (Interfaces.Shift_Right (N, 7) < 4_096);
      pragma Assert
        (Interfaces.Shift_Right (N, 6) = 2 * Interfaces.Shift_Right (N, 7) + (Interfaces.Shift_Right (N, 6) and 1));
      pragma Assert ((Interfaces.Shift_Right (N, 6) and 1) <= 1);
      pragma Assert (CH.Bit_Set (N, 6) = ((Interfaces.Shift_Right (N, 6) and 1) = 1));
      pragma Assert
        ((Interfaces.Shift_Right (C, 6) = Interfaces.Shift_Right (N, 6))
         = (Interfaces.Shift_Right (C, 7) = Interfaces.Shift_Right (N, 7)
            and then (Interfaces.Shift_Right (C, 6) and 1) = (Interfaces.Shift_Right (N, 6) and 1)));
      pragma Assert
        ((Interfaces.Shift_Right (N, 6) < Interfaces.Shift_Right (C, 6))
         = (Interfaces.Shift_Right (N, 7) < Interfaces.Shift_Right (C, 7)
            or else (Interfaces.Shift_Right (N, 7) = Interfaces.Shift_Right (C, 7)
                     and then (Interfaces.Shift_Right (N, 6) and 1) = 0
                     and then (Interfaces.Shift_Right (C, 6) and 1) = 1)));
      pragma Assert
        ((Interfaces.Shift_Right (C, 6) = Interfaces.Shift_Right (N, 6))
         = (for all J in 6 .. 11 => CH.Bit_Set (C, J) = CH.Bit_Set (N, J)));
      pragma Assert
        (Ab (6) = (CH.Bit_Set (C, 6) and then not CH.Bit_Set (N, 6)
                   and then Interfaces.Shift_Right (C, 7) = Interfaces.Shift_Right (N, 7)));
      pragma Assert
        ((Interfaces.Shift_Right (N, 6) < Interfaces.Shift_Right (C, 6))
         = (for some J in 6 .. 11 => Ab (J)));
      --  Bit 5.
      pragma Assert (Interfaces.Shift_Right (C, 6) = Interfaces.Shift_Right (Interfaces.Shift_Right (C, 5), 1));
      pragma Assert (Interfaces.Shift_Right (C, 6) < 4_096);
      pragma Assert
        (Interfaces.Shift_Right (C, 5) = 2 * Interfaces.Shift_Right (C, 6) + (Interfaces.Shift_Right (C, 5) and 1));
      pragma Assert ((Interfaces.Shift_Right (C, 5) and 1) <= 1);
      pragma Assert (CH.Bit_Set (C, 5) = ((Interfaces.Shift_Right (C, 5) and 1) = 1));
      pragma Assert (Interfaces.Shift_Right (N, 6) = Interfaces.Shift_Right (Interfaces.Shift_Right (N, 5), 1));
      pragma Assert (Interfaces.Shift_Right (N, 6) < 4_096);
      pragma Assert
        (Interfaces.Shift_Right (N, 5) = 2 * Interfaces.Shift_Right (N, 6) + (Interfaces.Shift_Right (N, 5) and 1));
      pragma Assert ((Interfaces.Shift_Right (N, 5) and 1) <= 1);
      pragma Assert (CH.Bit_Set (N, 5) = ((Interfaces.Shift_Right (N, 5) and 1) = 1));
      pragma Assert
        ((Interfaces.Shift_Right (C, 5) = Interfaces.Shift_Right (N, 5))
         = (Interfaces.Shift_Right (C, 6) = Interfaces.Shift_Right (N, 6)
            and then (Interfaces.Shift_Right (C, 5) and 1) = (Interfaces.Shift_Right (N, 5) and 1)));
      pragma Assert
        ((Interfaces.Shift_Right (N, 5) < Interfaces.Shift_Right (C, 5))
         = (Interfaces.Shift_Right (N, 6) < Interfaces.Shift_Right (C, 6)
            or else (Interfaces.Shift_Right (N, 6) = Interfaces.Shift_Right (C, 6)
                     and then (Interfaces.Shift_Right (N, 5) and 1) = 0
                     and then (Interfaces.Shift_Right (C, 5) and 1) = 1)));
      pragma Assert
        ((Interfaces.Shift_Right (C, 5) = Interfaces.Shift_Right (N, 5))
         = (for all J in 5 .. 11 => CH.Bit_Set (C, J) = CH.Bit_Set (N, J)));
      pragma Assert
        (Ab (5) = (CH.Bit_Set (C, 5) and then not CH.Bit_Set (N, 5)
                   and then Interfaces.Shift_Right (C, 6) = Interfaces.Shift_Right (N, 6)));
      pragma Assert
        ((Interfaces.Shift_Right (N, 5) < Interfaces.Shift_Right (C, 5))
         = (for some J in 5 .. 11 => Ab (J)));
      --  Bit 4.
      pragma Assert (Interfaces.Shift_Right (C, 5) = Interfaces.Shift_Right (Interfaces.Shift_Right (C, 4), 1));
      pragma Assert (Interfaces.Shift_Right (C, 5) < 4_096);
      pragma Assert
        (Interfaces.Shift_Right (C, 4) = 2 * Interfaces.Shift_Right (C, 5) + (Interfaces.Shift_Right (C, 4) and 1));
      pragma Assert ((Interfaces.Shift_Right (C, 4) and 1) <= 1);
      pragma Assert (CH.Bit_Set (C, 4) = ((Interfaces.Shift_Right (C, 4) and 1) = 1));
      pragma Assert (Interfaces.Shift_Right (N, 5) = Interfaces.Shift_Right (Interfaces.Shift_Right (N, 4), 1));
      pragma Assert (Interfaces.Shift_Right (N, 5) < 4_096);
      pragma Assert
        (Interfaces.Shift_Right (N, 4) = 2 * Interfaces.Shift_Right (N, 5) + (Interfaces.Shift_Right (N, 4) and 1));
      pragma Assert ((Interfaces.Shift_Right (N, 4) and 1) <= 1);
      pragma Assert (CH.Bit_Set (N, 4) = ((Interfaces.Shift_Right (N, 4) and 1) = 1));
      pragma Assert
        ((Interfaces.Shift_Right (C, 4) = Interfaces.Shift_Right (N, 4))
         = (Interfaces.Shift_Right (C, 5) = Interfaces.Shift_Right (N, 5)
            and then (Interfaces.Shift_Right (C, 4) and 1) = (Interfaces.Shift_Right (N, 4) and 1)));
      pragma Assert
        ((Interfaces.Shift_Right (N, 4) < Interfaces.Shift_Right (C, 4))
         = (Interfaces.Shift_Right (N, 5) < Interfaces.Shift_Right (C, 5)
            or else (Interfaces.Shift_Right (N, 5) = Interfaces.Shift_Right (C, 5)
                     and then (Interfaces.Shift_Right (N, 4) and 1) = 0
                     and then (Interfaces.Shift_Right (C, 4) and 1) = 1)));
      pragma Assert
        ((Interfaces.Shift_Right (C, 4) = Interfaces.Shift_Right (N, 4))
         = (for all J in 4 .. 11 => CH.Bit_Set (C, J) = CH.Bit_Set (N, J)));
      pragma Assert
        (Ab (4) = (CH.Bit_Set (C, 4) and then not CH.Bit_Set (N, 4)
                   and then Interfaces.Shift_Right (C, 5) = Interfaces.Shift_Right (N, 5)));
      pragma Assert
        ((Interfaces.Shift_Right (N, 4) < Interfaces.Shift_Right (C, 4))
         = (for some J in 4 .. 11 => Ab (J)));
      --  Bit 3.
      pragma Assert (Interfaces.Shift_Right (C, 4) = Interfaces.Shift_Right (Interfaces.Shift_Right (C, 3), 1));
      pragma Assert (Interfaces.Shift_Right (C, 4) < 4_096);
      pragma Assert
        (Interfaces.Shift_Right (C, 3) = 2 * Interfaces.Shift_Right (C, 4) + (Interfaces.Shift_Right (C, 3) and 1));
      pragma Assert ((Interfaces.Shift_Right (C, 3) and 1) <= 1);
      pragma Assert (CH.Bit_Set (C, 3) = ((Interfaces.Shift_Right (C, 3) and 1) = 1));
      pragma Assert (Interfaces.Shift_Right (N, 4) = Interfaces.Shift_Right (Interfaces.Shift_Right (N, 3), 1));
      pragma Assert (Interfaces.Shift_Right (N, 4) < 4_096);
      pragma Assert
        (Interfaces.Shift_Right (N, 3) = 2 * Interfaces.Shift_Right (N, 4) + (Interfaces.Shift_Right (N, 3) and 1));
      pragma Assert ((Interfaces.Shift_Right (N, 3) and 1) <= 1);
      pragma Assert (CH.Bit_Set (N, 3) = ((Interfaces.Shift_Right (N, 3) and 1) = 1));
      pragma Assert
        ((Interfaces.Shift_Right (C, 3) = Interfaces.Shift_Right (N, 3))
         = (Interfaces.Shift_Right (C, 4) = Interfaces.Shift_Right (N, 4)
            and then (Interfaces.Shift_Right (C, 3) and 1) = (Interfaces.Shift_Right (N, 3) and 1)));
      pragma Assert
        ((Interfaces.Shift_Right (N, 3) < Interfaces.Shift_Right (C, 3))
         = (Interfaces.Shift_Right (N, 4) < Interfaces.Shift_Right (C, 4)
            or else (Interfaces.Shift_Right (N, 4) = Interfaces.Shift_Right (C, 4)
                     and then (Interfaces.Shift_Right (N, 3) and 1) = 0
                     and then (Interfaces.Shift_Right (C, 3) and 1) = 1)));
      pragma Assert
        ((Interfaces.Shift_Right (C, 3) = Interfaces.Shift_Right (N, 3))
         = (for all J in 3 .. 11 => CH.Bit_Set (C, J) = CH.Bit_Set (N, J)));
      pragma Assert
        (Ab (3) = (CH.Bit_Set (C, 3) and then not CH.Bit_Set (N, 3)
                   and then Interfaces.Shift_Right (C, 4) = Interfaces.Shift_Right (N, 4)));
      pragma Assert
        ((Interfaces.Shift_Right (N, 3) < Interfaces.Shift_Right (C, 3))
         = (for some J in 3 .. 11 => Ab (J)));
      --  Bit 2.
      pragma Assert (Interfaces.Shift_Right (C, 3) = Interfaces.Shift_Right (Interfaces.Shift_Right (C, 2), 1));
      pragma Assert (Interfaces.Shift_Right (C, 3) < 4_096);
      pragma Assert
        (Interfaces.Shift_Right (C, 2) = 2 * Interfaces.Shift_Right (C, 3) + (Interfaces.Shift_Right (C, 2) and 1));
      pragma Assert ((Interfaces.Shift_Right (C, 2) and 1) <= 1);
      pragma Assert (CH.Bit_Set (C, 2) = ((Interfaces.Shift_Right (C, 2) and 1) = 1));
      pragma Assert (Interfaces.Shift_Right (N, 3) = Interfaces.Shift_Right (Interfaces.Shift_Right (N, 2), 1));
      pragma Assert (Interfaces.Shift_Right (N, 3) < 4_096);
      pragma Assert
        (Interfaces.Shift_Right (N, 2) = 2 * Interfaces.Shift_Right (N, 3) + (Interfaces.Shift_Right (N, 2) and 1));
      pragma Assert ((Interfaces.Shift_Right (N, 2) and 1) <= 1);
      pragma Assert (CH.Bit_Set (N, 2) = ((Interfaces.Shift_Right (N, 2) and 1) = 1));
      pragma Assert
        ((Interfaces.Shift_Right (C, 2) = Interfaces.Shift_Right (N, 2))
         = (Interfaces.Shift_Right (C, 3) = Interfaces.Shift_Right (N, 3)
            and then (Interfaces.Shift_Right (C, 2) and 1) = (Interfaces.Shift_Right (N, 2) and 1)));
      pragma Assert
        ((Interfaces.Shift_Right (N, 2) < Interfaces.Shift_Right (C, 2))
         = (Interfaces.Shift_Right (N, 3) < Interfaces.Shift_Right (C, 3)
            or else (Interfaces.Shift_Right (N, 3) = Interfaces.Shift_Right (C, 3)
                     and then (Interfaces.Shift_Right (N, 2) and 1) = 0
                     and then (Interfaces.Shift_Right (C, 2) and 1) = 1)));
      pragma Assert
        ((Interfaces.Shift_Right (C, 2) = Interfaces.Shift_Right (N, 2))
         = (for all J in 2 .. 11 => CH.Bit_Set (C, J) = CH.Bit_Set (N, J)));
      pragma Assert
        (Ab (2) = (CH.Bit_Set (C, 2) and then not CH.Bit_Set (N, 2)
                   and then Interfaces.Shift_Right (C, 3) = Interfaces.Shift_Right (N, 3)));
      pragma Assert
        ((Interfaces.Shift_Right (N, 2) < Interfaces.Shift_Right (C, 2))
         = (for some J in 2 .. 11 => Ab (J)));
      --  Bit 1.
      pragma Assert (Interfaces.Shift_Right (C, 2) = Interfaces.Shift_Right (Interfaces.Shift_Right (C, 1), 1));
      pragma Assert (Interfaces.Shift_Right (C, 2) < 4_096);
      pragma Assert
        (Interfaces.Shift_Right (C, 1) = 2 * Interfaces.Shift_Right (C, 2) + (Interfaces.Shift_Right (C, 1) and 1));
      pragma Assert ((Interfaces.Shift_Right (C, 1) and 1) <= 1);
      pragma Assert (CH.Bit_Set (C, 1) = ((Interfaces.Shift_Right (C, 1) and 1) = 1));
      pragma Assert (Interfaces.Shift_Right (N, 2) = Interfaces.Shift_Right (Interfaces.Shift_Right (N, 1), 1));
      pragma Assert (Interfaces.Shift_Right (N, 2) < 4_096);
      pragma Assert
        (Interfaces.Shift_Right (N, 1) = 2 * Interfaces.Shift_Right (N, 2) + (Interfaces.Shift_Right (N, 1) and 1));
      pragma Assert ((Interfaces.Shift_Right (N, 1) and 1) <= 1);
      pragma Assert (CH.Bit_Set (N, 1) = ((Interfaces.Shift_Right (N, 1) and 1) = 1));
      pragma Assert
        ((Interfaces.Shift_Right (C, 1) = Interfaces.Shift_Right (N, 1))
         = (Interfaces.Shift_Right (C, 2) = Interfaces.Shift_Right (N, 2)
            and then (Interfaces.Shift_Right (C, 1) and 1) = (Interfaces.Shift_Right (N, 1) and 1)));
      pragma Assert
        ((Interfaces.Shift_Right (N, 1) < Interfaces.Shift_Right (C, 1))
         = (Interfaces.Shift_Right (N, 2) < Interfaces.Shift_Right (C, 2)
            or else (Interfaces.Shift_Right (N, 2) = Interfaces.Shift_Right (C, 2)
                     and then (Interfaces.Shift_Right (N, 1) and 1) = 0
                     and then (Interfaces.Shift_Right (C, 1) and 1) = 1)));
      pragma Assert
        ((Interfaces.Shift_Right (C, 1) = Interfaces.Shift_Right (N, 1))
         = (for all J in 1 .. 11 => CH.Bit_Set (C, J) = CH.Bit_Set (N, J)));
      pragma Assert
        (Ab (1) = (CH.Bit_Set (C, 1) and then not CH.Bit_Set (N, 1)
                   and then Interfaces.Shift_Right (C, 2) = Interfaces.Shift_Right (N, 2)));
      pragma Assert
        ((Interfaces.Shift_Right (N, 1) < Interfaces.Shift_Right (C, 1))
         = (for some J in 1 .. 11 => Ab (J)));
      --  Bit 0.
      pragma Assert (Interfaces.Shift_Right (C, 1) = Interfaces.Shift_Right (Interfaces.Shift_Right (C, 0), 1));
      pragma Assert (Interfaces.Shift_Right (C, 1) < 4_096);
      pragma Assert
        (Interfaces.Shift_Right (C, 0) = 2 * Interfaces.Shift_Right (C, 1) + (Interfaces.Shift_Right (C, 0) and 1));
      pragma Assert ((Interfaces.Shift_Right (C, 0) and 1) <= 1);
      pragma Assert (CH.Bit_Set (C, 0) = ((Interfaces.Shift_Right (C, 0) and 1) = 1));
      pragma Assert (Interfaces.Shift_Right (N, 1) = Interfaces.Shift_Right (Interfaces.Shift_Right (N, 0), 1));
      pragma Assert (Interfaces.Shift_Right (N, 1) < 4_096);
      pragma Assert
        (Interfaces.Shift_Right (N, 0) = 2 * Interfaces.Shift_Right (N, 1) + (Interfaces.Shift_Right (N, 0) and 1));
      pragma Assert ((Interfaces.Shift_Right (N, 0) and 1) <= 1);
      pragma Assert (CH.Bit_Set (N, 0) = ((Interfaces.Shift_Right (N, 0) and 1) = 1));
      pragma Assert
        ((Interfaces.Shift_Right (C, 0) = Interfaces.Shift_Right (N, 0))
         = (Interfaces.Shift_Right (C, 1) = Interfaces.Shift_Right (N, 1)
            and then (Interfaces.Shift_Right (C, 0) and 1) = (Interfaces.Shift_Right (N, 0) and 1)));
      pragma Assert
        ((Interfaces.Shift_Right (N, 0) < Interfaces.Shift_Right (C, 0))
         = (Interfaces.Shift_Right (N, 1) < Interfaces.Shift_Right (C, 1)
            or else (Interfaces.Shift_Right (N, 1) = Interfaces.Shift_Right (C, 1)
                     and then (Interfaces.Shift_Right (N, 0) and 1) = 0
                     and then (Interfaces.Shift_Right (C, 0) and 1) = 1)));
      pragma Assert
        ((Interfaces.Shift_Right (C, 0) = Interfaces.Shift_Right (N, 0))
         = (for all J in 0 .. 11 => CH.Bit_Set (C, J) = CH.Bit_Set (N, J)));
      pragma Assert
        (Ab (0) = (CH.Bit_Set (C, 0) and then not CH.Bit_Set (N, 0)
                   and then Interfaces.Shift_Right (C, 1) = Interfaces.Shift_Right (N, 1)));
      pragma Assert
        ((Interfaces.Shift_Right (N, 0) < Interfaces.Shift_Right (C, 0))
         = (for some J in 0 .. 11 => Ab (J)));
   end Lemma_Bits_Above_12;

   ------------------------
   -- Lemma_Index_Layout --
   ------------------------

   procedure Lemma_Index_Layout (A : SA.Element_Array; Pos : Natural) is
      B8 : constant Interfaces.Unsigned_8 := MH.Byte_At (A, Pos);
      Lo : constant U64 := U64 (B8);
      H  : constant U64 :=
        U64 (MH.Bit_Value (A (Pos + 8)))
        + 2 * U64 (MH.Bit_Value (A (Pos + 9)))
        + 4 * U64 (MH.Bit_Value (A (Pos + 10)))
        + 8 * U64 (MH.Bit_Value (A (Pos + 11)));
      Iv : constant U64 := U64 (MH.Index_At (A, Pos));
   begin
      C.Lemma_Byte_Bits (A, Pos);
      pragma Assert (Iv = Lo + 256 * H);
      pragma Assert (Lo < 256 and then H < 16);
      for J in 0 .. 7 loop
         pragma Assert
           ((Interfaces.Shift_Right (Iv, J) and 1)
            = (Interfaces.Shift_Right (Lo, J) and 1));
         pragma Assert
           ((Interfaces.Shift_Right (Lo, J) and 1)
            = U64 (Interfaces.Shift_Right (B8, J) and 1));
         pragma Assert
           (CH.Bit_Set (Iv, J) = (A (Pos + J) = GF2_128.One));
         pragma Loop_Invariant
           (for all I in 0 .. J =>
              CH.Bit_Set (Iv, I) = (A (Pos + I) = GF2_128.One));
      end loop;
      for J in 8 .. 11 loop
         pragma Assert
           ((Interfaces.Shift_Right (Iv, J) and 1)
            = (Interfaces.Shift_Right (H, J - 8) and 1));
         pragma Assert
           (CH.Bit_Set (Iv, J) = (A (Pos + J) = GF2_128.One));
         pragma Loop_Invariant
           (for all I in 0 .. J =>
              CH.Bit_Set (Iv, I) = (A (Pos + I) = GF2_128.One));
      end loop;
   end Lemma_Index_Layout;

   ----------------------------
   -- Lemma_Byte_Length_Bits --
   ----------------------------

   procedure Lemma_Byte_Length_Bits (L : Interfaces.Unsigned_64) is
      Bl : constant U64 := U64 (MH.Byte_Length (L));
   begin
      pragma Assert (Bl = L / 8);
      pragma Assert (Bl = Interfaces.Shift_Right (L, 3));
      pragma Assert (Interfaces.Shift_Right (Bl, 0) = Interfaces.Shift_Right (L, 3));
      pragma Assert (Interfaces.Shift_Right (Bl, 1) = Interfaces.Shift_Right (L, 4));
      pragma Assert (Interfaces.Shift_Right (Bl, 2) = Interfaces.Shift_Right (L, 5));
      pragma Assert (Interfaces.Shift_Right (Bl, 3) = Interfaces.Shift_Right (L, 6));
      pragma Assert (Interfaces.Shift_Right (Bl, 4) = Interfaces.Shift_Right (L, 7));
      pragma Assert (Interfaces.Shift_Right (Bl, 5) = Interfaces.Shift_Right (L, 8));
      pragma Assert (Interfaces.Shift_Right (Bl, 6) = Interfaces.Shift_Right (L, 9));
      pragma Assert (Interfaces.Shift_Right (Bl, 7) = Interfaces.Shift_Right (L, 10));
      pragma Assert (Interfaces.Shift_Right (Bl, 8) = Interfaces.Shift_Right (L, 11));
      pragma Assert (Interfaces.Shift_Right (Bl, 9) = Interfaces.Shift_Right (L, 12));
      pragma Assert (Interfaces.Shift_Right (Bl, 10) = Interfaces.Shift_Right (L, 13));
      pragma Assert (Interfaces.Shift_Right (Bl, 11) = Interfaces.Shift_Right (L, 14));
      pragma Assert
        (for all J in 0 .. 11 =>
           CH.Bit_Set (Bl, J)
           = ((Interfaces.Shift_Right (L, J + 3) and 1) = 1));
   end Lemma_Byte_Length_Bits;

   ----------------------
   -- Lemma_Index_Bits --
   ----------------------

   procedure Lemma_Index_Bits
     (R : Index_Rec; Pos : Natural; Hs : CH.Shape_State; Cx : CE.Context;
      V, W : SA.Element_Array)
   is
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Wlt_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", CE.Place_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", CH.A1_Ok);
      Iv : constant U64 := U64 (MH.Index_At (W, Pos))
      with Ghost => Proof_Only;
   begin
      for J in Ix_Bit loop
         CH.Lemma_Is_Bit_At (R.Bt (J), Cx, V);
         CVG.Lemma_EvalV_Cong (R.Bt (J).V, R.Ix (J), V);
         CVG.Lemma_EvalV_Cong
           (R.Ix (J), CVG.Var (CH.Public_Count + Pos + J), V);
         CVG.Lemma_Var (CH.Public_Count + Pos + J, V);
         pragma Assert (SA.Same (CVG.EvalV (R.Ix (J), V), W (Pos + J)));
         pragma Assert (MH.Is_Bit (W (Pos + J)));
         pragma Loop_Invariant
           (for all I in 0 .. J =>
              MH.Is_Bit (W (Pos + I))
              and then SA.Same (CVG.EvalV (R.Ix (I), V), W (Pos + I)));
      end loop;
      Lemma_Index_Layout (W, Pos);
      for J in Ix_Bit loop
         if W (Pos + J) = GF2_128.One then
            Field_GF2_128.Laws.Lemma_Same (W (Pos + J), SA.One);
         else
            pragma Assert (MH.Is_Bit (W (Pos + J)));
            pragma Assert (W (Pos + J) = GF2_128.Zero);
            Field_GF2_128.Laws.Lemma_Same (W (Pos + J), SA.Zero);
            Field_GF2_128.Laws.Lemma_Not_Same (SA.Zero, SA.One);
         end if;
         pragma Assert
           (CH.Is_B (CVG.EvalV (R.Ix (J), V))
            and then CH.B_Of (CVG.EvalV (R.Ix (J), V))
                     = CH.Bit_Set (Iv, J));
         pragma Loop_Invariant
           (for all I in 0 .. J =>
              CH.Is_B (CVG.EvalV (R.Ix (I), V))
              and then CH.B_Of (CVG.EvalV (R.Ix (I), V))
                       = CH.Bit_Set (Iv, I));
      end loop;
   end Lemma_Index_Bits;

   --------------------
   -- Lemma_Mid_Bits --
   --------------------

   procedure Lemma_Mid_Bits
     (R : Index_Rec; Pos : Natural; Hs : CH.Shape_State; Cx : CE.Context;
      V, W : SA.Element_Array)
   is      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", CH.Bit_Set);

      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Wlt_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", CE.Place_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", CH.Is_Bit_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", CH.A1_Ok);
      L : constant U64 := MH.Signed_Length (MH.Decode_Private (W))
      with Ghost => Proof_Only;
   begin
      Catalogue_Hash.Tail.Lemma_Find_Len (Hs, Cx, V, W);
      Catalogue_Hash.Tail.Lemma_Extract_Vind (Hs, Cx, V, W);
      pragma Assert (MH.Length_Ok (L));
      Lemma_Byte_Length_Bits (L);
      for J in Ix_Bit loop
         Lemma_Place_At (R.Pl (J), Cx, V);
         CVG.Lemma_EvalV_Cong (R.Pl (J).After, R.Mid (J), V);
         CVG.Lemma_EvalV_Cong
           (R.Pl (J).Before, Hs.Lg.Ln (CH.Max_Blocks - 1, J + 3).S, V);
         pragma Assert
           (SA.Same (CVG.EvalV (R.Mid (J), V),
                     CVG.EvalV (Hs.Lg.Ln (CH.Max_Blocks - 1, J + 3).S, V)));
         pragma Assert
           (CH.Is_B (CVG.EvalV (Hs.Lg.Ln (CH.Max_Blocks - 1, J + 3).S, V))
            and then
            CH.B_Of (CVG.EvalV (Hs.Lg.Ln (CH.Max_Blocks - 1, J + 3).S, V))
            = ((Interfaces.Shift_Right (L, J + 3) and 1) = 1));
         pragma Assert
           (CVG.EvalV (R.Mid (J), V)
            = CVG.EvalV (Hs.Lg.Ln (CH.Max_Blocks - 1, J + 3).S, V));
         pragma Loop_Invariant
           (for all I in 0 .. J =>
              CH.Is_B (CVG.EvalV (R.Mid (I), V))
              and then CH.B_Of (CVG.EvalV (R.Mid (I), V))
                       = ((Interfaces.Shift_Right (L, I + 3) and 1) = 1));
      end loop;
   end Lemma_Mid_Bits;

   -----------------------
   -- Lemma_Index_Bound --
   -----------------------

   procedure Lemma_Index_Bound
     (R : Index_Rec; Pos : Natural; Hs : CH.Shape_State; Cx : CE.Context;
      V, W : SA.Element_Array)
   is      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", CH.Bit_Set);

      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", CE.Place_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", CH.Is_Bit_Ok);
      L  : constant U64 := MH.Signed_Length (MH.Decode_Private (W));
      Iv : constant U64 := U64 (MH.Index_At (W, Pos));
   begin
      Lemma_Index_Bits (R, Pos, Hs, Cx, V, W);
      Lemma_Mid_Bits (R, Pos, Hs, Cx, V, W);
      pragma Assert (MH.Length_Ok (L));
      Lemma_Wlt_At (R.Tb, 0, 12, R.Ix, R.Mid, Cx, V);
      CVG.Lemma_EvalV_Cong (R.Tb (12) (0).Lt, R.R, V);
      CH.Lemma_A1_At (R.A1, R.R, Cx, V);
      pragma Assert (Wlt_Of (R.Ix, R.Mid, 0, 12, V));
      declare
         Bl : constant U64 := U64 (MH.Byte_Length (L));
      begin
         Lemma_Bits_Above_12 (Bl, Iv);
         for K in Ix_Bit loop
            if Wlt_At (R.Ix, R.Mid, K, 12, V) then
               pragma Assert
                 (CH.Bit_Set (Bl, K) and then not CH.Bit_Set (Iv, K)
                  and then
                  (for all J in K + 1 .. 11 =>
                     CH.Bit_Set (Bl, J) = CH.Bit_Set (Iv, J)));
               pragma Assert (Iv < Bl);
            end if;
            pragma Loop_Invariant
              (for all I in 0 .. K =>
                 (if Wlt_At (R.Ix, R.Mid, I, 12, V) then Iv < Bl));
         end loop;
         pragma Assert (Iv < Bl);
      end;
   end Lemma_Index_Bound;

end Catalogue_Mso.Clauses;
