pragma SPARK_Mode (On);

package body Catalogue_Mso.Templates is

   function Bit (B : Boolean) return Value is
     (CV.Const (if B then GF2_128.One else GF2_128.Zero))
   with Post => CV.Valid (Bit'Result);

   function Var (I : Natural) return Value is (CV.Var (I))
   with Post => CV.Valid (Var'Result);

   function Bit_Of (V : Unsigned_64; T : Natural) return Boolean is
     ((Shift_Right (V, Integer'Min (T, 63)) and 1) = 1);

   -----------
   -- Place --
   -----------

   procedure Place
     (Cx : CE.Context; K : CC.Certificate; X : in out Value)
   is
   begin
      if E.St = CE.Running and then not CV.Is_Short (X) then
         CE.Point (E, Cx, K, X);
      end if;
   end Place;

   ---------------
   -- Lt_Reduce --
   ---------------

   procedure Lt_Reduce
     (Cx : CE.Context; K : CC.Certificate;
      I0, I1 : Natural; A, B : Bit_Vector; Leaf : Boolean;
      Eq, Lt : out Value)
   is
      Eq0, Lt0, Eq1, Lt1, T, AXB, NA : Value;
      Im : Natural;
   begin
      if I1 - I0 > 1 then
         Im := I0 + (I1 - I0) / 2;
         Lt_Reduce (Cx, K, I0, Im, A, B, Leaf, Eq0, Lt0);
         Lt_Reduce (Cx, K, Im, I1, A, B, Leaf, Eq1, Lt1);
         Gd.Land (Cx, K, Eq1, Eq0, Eq);
         Gd.Land (Cx, K, Eq1, Lt0, T);
         Gd.Lor_Exclusive (Cx, K, Lt1, T, Lt);
      else
         Gd.Lxor (Cx, K, A (I0), B (I0), AXB);
         --  A place: the leaf, where b (i) reads a declared variable.
         if Leaf and then E.St = CE.Running
           and then Declared (B (I0), Cx.First)
         then
            CE.Point (E, Cx, K, AXB);
         end if;
         Gd.Lnot (Cx, K, A (I0), NA);
         Gd.Lnot (Cx, K, AXB, Eq);
         Gd.Land (Cx, K, NA, B (I0), Lt);
      end if;
   end Lt_Reduce;

   ---------
   -- Vlt --
   ---------

   procedure Vlt
     (Cx : CE.Context; K : CC.Certificate;
      A, B : Bit_Vector; Leaf : Boolean; R : out Value)
   is
      Eq : Value;
   begin
      if A'Length = 0 then
         R := Bit (False);
      else
         Lt_Reduce (Cx, K, 0, A'Last + 1, A, B, Leaf, Eq, R);
      end if;
   end Vlt;

   ---------
   -- Veq --
   ---------

   procedure Veq
     (Cx : CE.Context; K : CC.Certificate;
      A : Bit_Vector; V : Unsigned_64; R : out Value)
   is
      B : Bit_Vector (0 .. A'Last);
   begin
      Gd.Vbit (V, B);
      Gd.Eq_Reduce (Cx, K, 0, A'Last + 1, A, B, R);
   end Veq;

   ---------
   -- Eq0 --
   ---------

   procedure Eq0
     (Cx : CE.Context; K : CC.Certificate;
      I0, I1 : Natural; A : Bit_Vector; R : out Value)
   is
      L, H : Value;
      Im   : Natural;
   begin
      if I1 <= I0 then
         R := Bit (True);
      elsif I1 = I0 + 1 then
         Gd.Lnot (Cx, K, A (I0), R);
      else
         Im := I0 + (I1 - I0) / 2;
         Eq0 (Cx, K, I0, Im, A, L);
         Eq0 (Cx, K, Im, I1, A, H);
         Gd.Land (Cx, K, L, H, R);
      end if;
   end Eq0;

   -------------
   -- Veqmask --
   -------------

   procedure Veqmask
     (Cx : CE.Context; K : CC.Certificate;
      A : Bit_Vector; Mask, Val : Unsigned_64; R : out Value)
   is
      --  The bits under the mask, packed from 0 (pack, logic.h 1087).
      P : Bit_Vector (0 .. 7) := [others => CV.Zero_Value];
      M : Natural := 0;
      T : Value;
   begin
      for I in A'Range loop
         Gd.Lxor (Cx, K, A (I), Bit (Bit_Of (Val, I)), T);
         if Bit_Of (Mask, I) then
            P (M) := T;
            M := M + 1;
         end if;
         pragma Loop_Invariant
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then Kept (E.St'Loop_Entry)
              and then M <= I + 1 and then All_Valid (P));
      end loop;
      Eq0 (Cx, K, 0, M, P, R);
   end Veqmask;

   ---------
   -- Mux --
   ---------

   procedure Mux
     (Cx : CE.Context; K : CC.Certificate;
      C, T, F : Value; R : out Value)
   is
      Cif, NC, Ciff : Value;
   begin
      Gd.Land (Cx, K, C, T, Cif);
      Gd.Lnot (Cx, K, C, NC);
      Gd.Land (Cx, K, NC, F, Ciff);
      Gd.Lor_Exclusive (Cx, K, Cif, Ciff, R);
      --  A place: the routed value.
      Place (Cx, K, R);
   end Mux;

   ----------
   -- Vmux --
   ----------

   procedure Vmux
     (Cx : CE.Context; K : CC.Certificate;
      Sel : Value; V1, V0 : Len_Bits; R : out Len_Bits)
   is
   begin
      R := [others => CV.Zero_Value];
      for I in R'Range loop
         Mux (Cx, K, Sel, V1 (I), V0 (I), R (I));
         pragma Loop_Invariant
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then Kept (E.St'Loop_Entry)
              and then All_Valid (R));
      end loop;
   end Vmux;

   ----------
   -- Vadd --
   ----------

   procedure Vadd
     (Cx : CE.Context; K : CC.Certificate;
      A, B : Len_Bits; C : out Len_Bits)
   is
      G, P : Len_Bits := [others => CV.Zero_Value];
      T, U : Value;

      --  sklansky_scan, 1120 to 1130, with gp_reduce, 1105 to 1109.
      procedure Scan (I0, I1 : Natural)
      with Pre  =>
              (Proof_Only =>
                 Ok (Cx, K) and then Wit (Cx, K) and then All_Valid (G)
                 and then All_Valid (P) and then I0 <= I1
                 and then I1 <= 12),
           Post =>
              (Proof_Only =>
                 Ok (Cx, K) and then Wit (Cx, K) and then Kept (E.St'Old)
                 and then All_Valid (G) and then All_Valid (P)),
           Subprogram_Variant => (Decreases => I1 - I0)
      is
         Im   : Natural;
         V, W : Value;
      begin
         if I1 - I0 > 1 then
            Im := I0 + (I1 - I0) / 2;
            Scan (I0, Im);
            Scan (Im, I1);
            for I in Im .. I1 - 1 loop
               Gd.Land (Cx, K, G (Im - 1), P (I), V);
               Gd.Lor_Exclusive (Cx, K, G (I), V, W);
               G (I) := W;
               Gd.Land (Cx, K, P (Im - 1), P (I), V);
               P (I) := V;
               pragma Loop_Invariant
                 (Proof_Only =>
                    Ok (Cx, K) and then Wit (Cx, K)
                    and then Kept (E.St'Loop_Entry)
                    and then All_Valid (G) and then All_Valid (P));
            end loop;
         end if;
      end Scan;

   begin
      for I in Len_Bits'Range loop
         Gd.Land (Cx, K, A (I), B (I), G (I));
         Gd.Lxor (Cx, K, A (I), B (I), P (I));
         pragma Loop_Invariant
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then Kept (E.St'Loop_Entry)
              and then All_Valid (G) and then All_Valid (P));
      end loop;
      C := P;
      Scan (0, 12);
      for I in 1 .. 11 loop
         Gd.Lxor (Cx, K, C (I), G (I - 1), T);
         C (I) := T;
         pragma Loop_Invariant
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then Kept (E.St'Loop_Entry)
              and then All_Valid (C));
      end loop;
      --  A place: each bit of the sum.
      for I in Len_Bits'Range loop
         U := C (I);
         Place (Cx, K, U);
         C (I) := U;
         pragma Loop_Invariant
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then Kept (E.St'Loop_Entry)
              and then All_Valid (C));
      end loop;
   end Vadd;

   ----------------
   -- Assert_Sum --
   ----------------

   procedure Assert_Sum
     (Cx : CE.Context; K : CC.Certificate;
      C, A, B : Len_Bits)
   is
      G, P, Cy : Len_Bits := [others => CV.Zero_Value];
      T, U     : Value;
   begin
      for I in Len_Bits'Range loop
         Gd.Land (Cx, K, A (I), B (I), G (I));
         Gd.Lxor (Cx, K, A (I), B (I), P (I));
         pragma Loop_Invariant
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then Kept (E.St'Loop_Entry)
              and then All_Valid (G) and then All_Valid (P));
      end loop;
      Gd.Assert_Eq (Cx, K, C (0), P (0));
      for I in 1 .. 11 loop
         Gd.Lxor (Cx, K, C (I), P (I), Cy (I - 1));
         pragma Loop_Invariant
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then Kept (E.St'Loop_Entry)
              and then All_Valid (Cy));
      end loop;
      Gd.Assert_Eq (Cx, K, Cy (0), G (0));
      for I in 1 .. 10 loop
         Gd.Land (Cx, K, Cy (I - 1), P (I), T);
         Gd.Lor_Exclusive (Cx, K, G (I), T, U);
         Gd.Assert_Eq (Cx, K, Cy (I), U);
         pragma Loop_Invariant
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K)
              and then Kept (E.St'Loop_Entry));
      end loop;
   end Assert_Sum;

   -----------
   -- Shift --
   -----------

   procedure Shift
     (Cx : CE.Context; K : CC.Certificate;
      Amount : Len_Bits; Count : Positive; First, N : Natural;
      B : out Table_Ptr)
   is
      --  The rows the routing writes: those below Count + 512, the
      --  first round's reach, and below N.
      Rows : constant Positive :=
        Natural'Max (Count, Natural'Min (N, Count + 512));
      Is_Amount : Bit_Vector (0 .. 7) := [others => CV.Zero_Value];
      Am, Cs    : Bit_Vector (0 .. 2);
      R, Pr, S  : Value;
      Lo        : Natural range 0 .. 9;
      Sh        : Natural range 1 .. 512;

      --  Byte I's bit W before this round: a row written, an input
      --  byte, or the zero byte past the end of A.
      function Src (I : Natural; W : Natural) return Value is
        (if I < Rows then B (I) (W)
         elsif I < N then Var (First + 8 * I + W)
         else Bit (False))
      with Pre  =>
             (Runtime    =>
                B /= null and then B'First = 0
                and then B'Last = Rows - 1
                and then W <= 7 and then I <= 4096 + 8 * 512
                and then N <= 4096
                and then First <= Natural'Last - 8 * 4096,
              Proof_Only => All_Valid (B.all)),
           Post => (Proof_Only => CV.Valid (Src'Result));
   begin
      B := new Byte_Table'(0 .. Rows - 1 => [others => CV.Zero_Value]);
      for I in 0 .. Rows - 1 loop
         if I < N then
            for W in Byte_Bits'Range loop
               B (I) (W) := Var (First + 8 * I + W);
               pragma Loop_Invariant
                 (Proof_Only =>
                    B /= null and then B'First = 0
                    and then B'Last = Rows - 1
                    and then All_Valid (B.all));
            end loop;
         end if;
         pragma Loop_Invariant
           (Proof_Only =>
              B /= null and then B'First = 0 and then B'Last = Rows - 1
              and then All_Valid (B.all));
      end loop;
      --  ceil (12 / 4) = 3 bits a round, from the top: the amount's
      --  bits Lo to Lo + 2, a shift of 2 ** Lo (238 to 246).
      for Round in 1 .. 4 loop
         Lo := 12 - 3 * Round;
         Sh := (case Round is
                   when 1 => 2 ** 9, when 2 => 2 ** 6,
                   when 3 => 2 ** 3, when 4 => 2 ** 0);
         Am := [for J in 0 .. 2 => Amount (Lo + J)];
         --  shift_step, 310 to 315: whether those bits are J.
         for J in 0 .. 7 loop
            Gd.Vbit (Unsigned_64 (J), Cs);
            Gd.Eq_Reduce (Cx, K, 0, 3, Cs, Am, Is_Amount (J));
            pragma Loop_Invariant
              (Proof_Only =>
                 Ok (Cx, K) and then Wit (Cx, K)
                 and then Kept (E.St'Loop_Entry)
                 and then All_Valid (Is_Amount) and then All_Valid (Am));
            pragma Loop_Invariant
              (Proof_Only =>
                 B /= null and then B'First = 0 and then B'Last = Rows - 1
                 and then All_Valid (B.all));
         end loop;
         --  really_shift, 408 to 420.
         for I in 0 .. Natural'Min (N, Count + Sh) - 1 loop
            for W in Byte_Bits'Range loop
               R := Bit (False);
               for J in 0 .. 7 loop
                  Gd.Times (Cx, K, Is_Amount (J), Src (I + J * Sh, W), Pr);
                  Gd.Lor_Exclusive (Cx, K, R, Pr, S);
                  R := S;
                  pragma Loop_Invariant
                    (Proof_Only =>
                       Ok (Cx, K) and then Wit (Cx, K)
                       and then Kept (E.St'Loop_Entry)
                       and then CV.Valid (R));
                  pragma Loop_Invariant
                    (Proof_Only =>
                       B /= null and then B'First = 0
                       and then B'Last = Rows - 1
                       and then All_Valid (B.all));
               end loop;
               B (I) (W) := R;
               pragma Loop_Invariant
                 (Proof_Only =>
                    Ok (Cx, K) and then Wit (Cx, K)
                    and then Kept (E.St'Loop_Entry));
               pragma Loop_Invariant
                 (Proof_Only =>
                    B /= null and then B'First = 0 and then B'Last = Rows - 1
                    and then All_Valid (B.all));
            end loop;
            pragma Loop_Invariant
              (Proof_Only =>
                 Ok (Cx, K) and then Wit (Cx, K)
                 and then Kept (E.St'Loop_Entry));
            pragma Loop_Invariant
              (Proof_Only =>
                 B /= null and then B'First = 0 and then B'Last = Rows - 1
                 and then All_Valid (B.all));
         end loop;
         pragma Loop_Invariant
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K)
              and then Kept (E.St'Loop_Entry)
              and then All_Valid (Is_Amount));
         pragma Loop_Invariant
           (Proof_Only =>
              B /= null and then B'First = 0 and then B'Last = Rows - 1
              and then All_Valid (B.all));
      end loop;
   end Shift;

   ---------------------
   -- Assert_Bytes_At --
   ---------------------

   procedure Assert_Bytes_At
     (Cx : CE.Context; K : CC.Certificate;
      B : Byte_Table; From : Natural; Want : Byte_List)
   is
   begin
      for I in Want'Range loop
         for T in Byte_Bits'Range loop
            Gd.Assert_Eq
              (Cx, K, B (From + I) (T),
               Bit (Bit_Of (Unsigned_64 (Want (I)), T)));
            pragma Loop_Invariant
              (Proof_Only =>
                 Ok (Cx, K) and then Wit (Cx, K)
                 and then Kept (E.St'Loop_Entry));
         end loop;
         pragma Loop_Invariant
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K)
              and then Kept (E.St'Loop_Entry));
      end loop;
   end Assert_Bytes_At;

   -------------------
   -- Decode_One_V8 --
   -------------------

   procedure Decode_One_V8
     (Cx : CE.Context; K : CC.Certificate;
      V : Byte_Bits; F : out Cbor_Fields)
   is
      Count : constant Bit_Vector (0 .. 4) := V (0 .. 4);
      Typ   : constant Bit_Vector (0 .. 2) := [for J in 0 .. 2 => V (5 + J)];
      Atomp, Stringp, Itemsp, Specialp, Tagp : Value;
      Count0_23, Count24_27, Count20_23, Simple_Specialp : Value;
      Count0_24, Atom_Or_Tag, Good_Count, Invalid_Special : Value;
      T, U : Value;
   begin
      for J in Byte_Bits'Range loop
         Gd.Assert_Is_Bit (Cx, K, V (J));
      end loop;
      Veqmask (Cx, K, Typ, 2#110#, 2#000#, Atomp);
      Veqmask (Cx, K, Typ, 2#110#, 2#010#, Stringp);
      Veqmask (Cx, K, Typ, 2#110#, 2#100#, Itemsp);
      Veq (Cx, K, Typ, 7, Specialp);
      Veq (Cx, K, Typ, 6, Tagp);
      Veqmask (Cx, K, Count, 2#11000#, 2#11000#, T);
      Gd.Lnot (Cx, K, T, Count0_23);
      Veqmask (Cx, K, Count, 2#11100#, 2#11000#, Count24_27);
      Veq (Cx, K, Count, 24, F.Count24);
      Veq (Cx, K, Count, 25, F.Count25);
      Veq (Cx, K, Count, 26, F.Count26);
      Veq (Cx, K, Count, 27, F.Count27);
      Veqmask (Cx, K, Count, 2#11100#, 2#10100#, Count20_23);
      Gd.Land (Cx, K, Specialp, Count20_23, Simple_Specialp);
      Veqmask (Cx, K, V, 2#1101_1111#, 2#0101_1000#, F.Length_Plus_Next);
      Gd.Lor_Exclusive (Cx, K, F.Count24, Count0_23, Count0_24);
      Gd.Lor_Exclusive (Cx, K, Atomp, Tagp, Atom_Or_Tag);
      Gd.Land (Cx, K, Atom_Or_Tag, Count24_27, T);
      Gd.Lor (Cx, K, Count0_24, T, Good_Count);
      Place (Cx, K, Good_Count);
      Gd.Lnot (Cx, K, Simple_Specialp, T);
      Gd.Land (Cx, K, Specialp, T, Invalid_Special);
      Gd.Lnot (Cx, K, Good_Count, U);
      Gd.Lor (Cx, K, Invalid_Special, U, F.Invalid);
      Place (Cx, K, F.Invalid);
   end Decode_One_V8;

   -----------------------
   -- Check_Cbor_Length --
   -----------------------

   procedure Check_Cbor_Length
     (Cx : CE.Context; K : CC.Certificate;
      B : in out Byte_Table; Len : in out Len_Bits; H : Natural;
      Atom : Boolean)
   is
      F          : Cbor_Fields;
      L1, L2, Kl : Len_Bits := [others => CV.Zero_Value];
      V1, V2, Vl : Len_Bits;
      T          : Value;
   begin
      --  A place: the bits of the head and of the byte after it, and
      --  the field's length, where the function takes them.
      for Q in H .. H + 1 loop
         for J in Byte_Bits'Range loop
            T := B (Q) (J);
            Place (Cx, K, T);
            B (Q) (J) := T;
            pragma Loop_Invariant
              (Proof_Only =>
                 Ok (Cx, K) and then Wit (Cx, K)
                 and then Kept (E.St'Loop_Entry)
                 and then All_Valid (B));
         end loop;
         pragma Loop_Invariant
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K)
              and then Kept (E.St'Loop_Entry)
              and then All_Valid (B));
      end loop;
      for J in Len_Bits'Range loop
         T := Len (J);
         Place (Cx, K, T);
         Len (J) := T;
         pragma Loop_Invariant
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K)
              and then Kept (E.St'Loop_Entry)
              and then All_Valid (Len));
      end loop;
      Decode_One_V8 (Cx, K, B (H), F);
      Gd.Assert0 (Cx, K, F.Invalid);
      if not Atom then
         for J in 0 .. 7 loop
            Mux (Cx, K, F.Length_Plus_Next, B (H + 1) (J),
                 (if J < 5 then B (H) (J) else Bit (False)), L1 (J));
            pragma Loop_Invariant
              (Proof_Only =>
                 Ok (Cx, K) and then Wit (Cx, K)
                 and then Kept (E.St'Loop_Entry)
                 and then All_Valid (L1));
         end loop;
         Gd.Vbit (2, V2);
         Gd.Vbit (1, V1);
         Vmux (Cx, K, F.Length_Plus_Next, V2, V1, L2);
      else
         Gd.Assert0 (Cx, K, F.Count27);
         L2 (2) := F.Count26;
         Gd.Lor (Cx, K, F.Count24, F.Count25, T);
         Place (Cx, K, T);
         L2 (1) := T;
         Gd.Lnot (Cx, K, F.Count24, L2 (0));
      end if;
      Gd.Vbit (Unsigned_64 (H), Kl);
      Vadd (Cx, K, L1, L2, Vl);
      Assert_Sum (Cx, K, Len, Kl, Vl);
   end Check_Cbor_Length;

   ----------------
   -- Verify_Mac --
   ----------------

   procedure Verify_Mac
     (Cx : CE.Context; K : CC.Certificate;
      Mac0, Mac1, Av, Pad0, Pad1 : Value; First : Natural)
   is
      Mm, S, T, Key, Got : Value;
      Pw : GF2_128.Element;
   begin
      for I in 0 .. 1 loop
         --  pack, 178 to 186: the sum of x ** J times bit J.
         Mm := CV.Zero_Value;
         Pw := GF2_128.One;
         for J in 0 .. 127 loop
            Gd.Scale (Cx, K, Pw, Var (First + 128 * I + J), S);
            Gd.Add (Cx, K, Mm, S, T);
            Mm := T;
            Pw := GF2_128.Xtime (Pw);
            pragma Loop_Invariant
              (Proof_Only =>
                 Ok (Cx, K) and then Wit (Cx, K)
                 and then Kept (E.St'Loop_Entry)
                 and then CV.Valid (Mm));
         end loop;
         Gd.Add (Cx, K, Av, (if I = 0 then Pad0 else Pad1), Key);
         Gd.Times (Cx, K, Key, Mm, Got);
         Gd.Assert_Eq (Cx, K, (if I = 0 then Mac0 else Mac1), Got);
         pragma Loop_Invariant
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K)
              and then Kept (E.St'Loop_Entry));
      end loop;
   end Verify_Mac;

end Catalogue_Mso.Templates;
