pragma SPARK_Mode (On);

with Ada.Unchecked_Deallocation;

package body Sumcheck_Algebra is

   --  The values of one layer in Eval_Circuit, on the heap (ADR 0047,
   --  ADR 0056): a layer of the mDoc hash circuit has 2^20 wires, more
   --  than the default stack holds.
   type Elems_Access is access Element_Array;

   procedure Free_Elems is
     new Ada.Unchecked_Deallocation (Element_Array, Elems_Access);

   --  The segments of the prover's wires (ADR 0080, block 4).
   procedure Free_Seg is
     new Ada.Unchecked_Deallocation (Element_Array, Seg_Access);
   procedure Free_Seg_Array is
     new Ada.Unchecked_Deallocation (Seg_Array, Seg_Array_Access);

   function "+" (A, B : Element) return Element is (F."+" (A, B));
   function "-" (A, B : Element) return Element is (F."-" (A, B));
   function "*" (A, B : Element) return Element is (F."*" (A, B));
   function Neg (A : Element) return Element is (F.Neg (A));

   ----------------------------------------------------------------------
   --  The ring laws on the wrappers (ADR 0070): each is the law of the
   --  field with the wrappers unhidden.
   ----------------------------------------------------------------------

   procedure Lemma_Mul_Assoc (A, B, C : Element) is
      pragma Annotate
        (GNATprove, Unhide_Info, "Expression_Function_Body", "*");
   begin
      F.Lemma_Mul_Assoc (A, B, C);
   end Lemma_Mul_Assoc;

   procedure Lemma_Mul_Comm (A, B : Element) is
      pragma Annotate
        (GNATprove, Unhide_Info, "Expression_Function_Body", "*");
   begin
      F.Lemma_Mul_Comm (A, B);
   end Lemma_Mul_Comm;

   procedure Lemma_Mul_One (A : Element) is
      pragma Annotate
        (GNATprove, Unhide_Info, "Expression_Function_Body", "*");
   begin
      F.Lemma_Mul_One (A);
   end Lemma_Mul_One;

   procedure Lemma_Mul_Distrib (A, B, C : Element) is
      pragma Annotate
        (GNATprove, Unhide_Info, "Expression_Function_Body", "*");
      pragma Annotate
        (GNATprove, Unhide_Info, "Expression_Function_Body", "+");
   begin
      F.Lemma_Mul_Distrib (A, B, C);
   end Lemma_Mul_Distrib;

   procedure Lemma_Mul_Distrib_Sub (A, B, C : Element) is
      pragma Annotate
        (GNATprove, Unhide_Info, "Expression_Function_Body", "*");
      pragma Annotate
        (GNATprove, Unhide_Info, "Expression_Function_Body", "-");
   begin
      F.Lemma_Mul_Distrib_Sub (A, B, C);
   end Lemma_Mul_Distrib_Sub;

   procedure Lemma_Add_Assoc (A, B, C : Element) is
      pragma Annotate
        (GNATprove, Unhide_Info, "Expression_Function_Body", "+");
   begin
      F.Lemma_Add_Assoc (A, B, C);
   end Lemma_Add_Assoc;

   procedure Lemma_Add_Comm (A, B : Element) is
      pragma Annotate
        (GNATprove, Unhide_Info, "Expression_Function_Body", "+");
   begin
      F.Lemma_Add_Comm (A, B);
   end Lemma_Add_Comm;

   procedure Lemma_Add_Zero (A : Element) is
      pragma Annotate
        (GNATprove, Unhide_Info, "Expression_Function_Body", "+");
   begin
      F.Lemma_Add_Zero (A);
   end Lemma_Add_Zero;

   procedure Lemma_Add_Neg (A : Element) is
      pragma Annotate
        (GNATprove, Unhide_Info, "Expression_Function_Body", "+");
      pragma Annotate
        (GNATprove, Unhide_Info, "Expression_Function_Body", Neg);
   begin
      F.Lemma_Add_Neg (A);
   end Lemma_Add_Neg;

   procedure Lemma_Sub_Def (A, B : Element) is
      pragma Annotate
        (GNATprove, Unhide_Info, "Expression_Function_Body", "-");
      pragma Annotate
        (GNATprove, Unhide_Info, "Expression_Function_Body", "+");
      pragma Annotate
        (GNATprove, Unhide_Info, "Expression_Function_Body", Neg);
   begin
      F.Lemma_Sub_Def (A, B);
   end Lemma_Sub_Def;

   procedure Lemma_Ops_Def (A, B : Element) is
      pragma Annotate
        (GNATprove, Unhide_Info, "Expression_Function_Body", "+");
      pragma Annotate
        (GNATprove, Unhide_Info, "Expression_Function_Body", "*");
      pragma Annotate
        (GNATprove, Unhide_Info, "Expression_Function_Body", Neg);
   begin
      null;
   end Lemma_Ops_Def;

   ----------------------------------------------------------------------
   --  The round evaluations on the operations of the field (ADR 0070).
   ----------------------------------------------------------------------

   procedure Lemma_Comb_Zero_F (X : Element) is
      pragma Annotate
        (GNATprove, Unhide_Info, "Expression_Function_Body", "+");
      pragma Annotate
        (GNATprove, Unhide_Info, "Expression_Function_Body", "-");
      pragma Annotate
        (GNATprove, Unhide_Info, "Expression_Function_Body", "*");
   begin
      RL.Lemma_Comb_Zero (X);
   end Lemma_Comb_Zero_F;

   procedure Lemma_Comb_Add_F (X, A, S, D, A2, S2, D2 : Element) is
      pragma Annotate
        (GNATprove, Unhide_Info, "Expression_Function_Body", "+");
      pragma Annotate
        (GNATprove, Unhide_Info, "Expression_Function_Body", "-");
      pragma Annotate
        (GNATprove, Unhide_Info, "Expression_Function_Body", "*");
   begin
      RL.Lemma_Comb_Add (X, A, S, D, A2, S2, D2);
   end Lemma_Comb_Add_F;

   procedure Lemma_Comb_Pair_F (X, Q0, Q1, W0, W1 : Element) is
      pragma Annotate
        (GNATprove, Unhide_Info, "Expression_Function_Body", "+");
      pragma Annotate
        (GNATprove, Unhide_Info, "Expression_Function_Body", "-");
      pragma Annotate
        (GNATprove, Unhide_Info, "Expression_Function_Body", "*");
   begin
      RL.Lemma_Comb_Pair (X, Q0, Q1, W0, W1);
   end Lemma_Comb_Pair_F;

   procedure Lemma_Cancel_L_F (P, Y : Element) is
      pragma Annotate
        (GNATprove, Unhide_Info, "Expression_Function_Body", "+");
      pragma Annotate
        (GNATprove, Unhide_Info, "Expression_Function_Body", "-");
      pragma Annotate
        (GNATprove, Unhide_Info, "Expression_Function_Body", "*");
   begin
      RL.Lemma_Cancel_L (P, Y);
   end Lemma_Cancel_L_F;

   procedure Lemma_Split_Zero_F (F0, F1 : Element) is
      pragma Annotate
        (GNATprove, Unhide_Info, "Expression_Function_Body", "+");
      pragma Annotate
        (GNATprove, Unhide_Info, "Expression_Function_Body", "-");
      pragma Annotate
        (GNATprove, Unhide_Info, "Expression_Function_Body", "*");
   begin
      RL.Lemma_Split_Zero (F0, F1);
   end Lemma_Split_Zero_F;

   procedure Lemma_Split_L_F (F0, F1, V0, V1, Y : Element) is
      pragma Annotate
        (GNATprove, Unhide_Info, "Expression_Function_Body", "+");
      pragma Annotate
        (GNATprove, Unhide_Info, "Expression_Function_Body", "-");
      pragma Annotate
        (GNATprove, Unhide_Info, "Expression_Function_Body", "*");
   begin
      RL.Lemma_Split_L (F0, F1, V0, V1, Y);
   end Lemma_Split_L_F;

   procedure Lemma_Split_R_F (F0, F1, V0, V1, Y : Element) is
      pragma Annotate
        (GNATprove, Unhide_Info, "Expression_Function_Body", "+");
      pragma Annotate
        (GNATprove, Unhide_Info, "Expression_Function_Body", "-");
      pragma Annotate
        (GNATprove, Unhide_Info, "Expression_Function_Body", "*");
   begin
      RL.Lemma_Split_R (F0, F1, V0, V1, Y);
   end Lemma_Split_R_F;

   procedure Lemma_Split_LR_F (F0, F1, V0, V1, Y0, Y1 : Element) is
      pragma Annotate
        (GNATprove, Unhide_Info, "Expression_Function_Body", "+");
      pragma Annotate
        (GNATprove, Unhide_Info, "Expression_Function_Body", "-");
      pragma Annotate
        (GNATprove, Unhide_Info, "Expression_Function_Body", "*");
   begin
      RL.Lemma_Split_LR (F0, F1, V0, V1, Y0, Y1);
   end Lemma_Split_LR_F;

   procedure Lemma_Corner_Even_F (K, C : Element) is
      pragma Annotate
        (GNATprove, Unhide_Info, "Expression_Function_Body", "+");
      pragma Annotate
        (GNATprove, Unhide_Info, "Expression_Function_Body", "-");
      pragma Annotate
        (GNATprove, Unhide_Info, "Expression_Function_Body", "*");
   begin
      RL.Lemma_Corner_Even (K, C);
   end Lemma_Corner_Even_F;

   procedure Lemma_Corner_Odd_F (K, C : Element) is
      pragma Annotate
        (GNATprove, Unhide_Info, "Expression_Function_Body", "+");
      pragma Annotate
        (GNATprove, Unhide_Info, "Expression_Function_Body", "-");
      pragma Annotate
        (GNATprove, Unhide_Info, "Expression_Function_Body", "*");
   begin
      RL.Lemma_Corner_Odd (K, C);
   end Lemma_Corner_Odd_F;

   procedure Lemma_Corner_Two_F (K0, K1, C : Element) is
      pragma Annotate
        (GNATprove, Unhide_Info, "Expression_Function_Body", "+");
      pragma Annotate
        (GNATprove, Unhide_Info, "Expression_Function_Body", "-");
      pragma Annotate
        (GNATprove, Unhide_Info, "Expression_Function_Body", "*");
   begin
      RL.Lemma_Corner_Two (K0, K1, C);
   end Lemma_Corner_Two_F;

   procedure Lemma_Move_L_F (K, P0, Fc, P1 : Element) is
      pragma Annotate
        (GNATprove, Unhide_Info, "Expression_Function_Body", "+");
      pragma Annotate
        (GNATprove, Unhide_Info, "Expression_Function_Body", "-");
      pragma Annotate
        (GNATprove, Unhide_Info, "Expression_Function_Body", "*");
   begin
      RL.Lemma_Move_L (K, P0, Fc, P1);
   end Lemma_Move_L_F;

   procedure Lemma_Move_R_F (K, P0, P1, Fc : Element) is
      pragma Annotate
        (GNATprove, Unhide_Info, "Expression_Function_Body", "+");
      pragma Annotate
        (GNATprove, Unhide_Info, "Expression_Function_Body", "-");
      pragma Annotate
        (GNATprove, Unhide_Info, "Expression_Function_Body", "*");
   begin
      RL.Lemma_Move_R (K, P0, P1, Fc);
   end Lemma_Move_R_F;

   procedure Lemma_One_Mul_F (B : Element) is
      pragma Annotate
        (GNATprove, Unhide_Info, "Expression_Function_Body", "+");
      pragma Annotate
        (GNATprove, Unhide_Info, "Expression_Function_Body", "-");
      pragma Annotate
        (GNATprove, Unhide_Info, "Expression_Function_Body", "*");
   begin
      RL.Lemma_One_Mul (B);
   end Lemma_One_Mul_F;

   procedure Lemma_One_Twice_F (K : Element) is
      pragma Annotate
        (GNATprove, Unhide_Info, "Expression_Function_Body", "+");
      pragma Annotate
        (GNATprove, Unhide_Info, "Expression_Function_Body", "-");
      pragma Annotate
        (GNATprove, Unhide_Info, "Expression_Function_Body", "*");
   begin
      RL.Lemma_One_Twice (K);
   end Lemma_One_Twice_F;

   procedure Lemma_Zero_Mul_Twice_F (B, X : Element) is
      pragma Annotate
        (GNATprove, Unhide_Info, "Expression_Function_Body", "+");
      pragma Annotate
        (GNATprove, Unhide_Info, "Expression_Function_Body", "-");
      pragma Annotate
        (GNATprove, Unhide_Info, "Expression_Function_Body", "*");
   begin
      RL.Lemma_Zero_Mul_Twice (B, X);
   end Lemma_Zero_Mul_Twice_F;

   procedure Lemma_Assoc_Add_F (S, R, K : Element) is
      pragma Annotate
        (GNATprove, Unhide_Info, "Expression_Function_Body", "+");
      pragma Annotate
        (GNATprove, Unhide_Info, "Expression_Function_Body", "-");
      pragma Annotate
        (GNATprove, Unhide_Info, "Expression_Function_Body", "*");
   begin
      RL.Lemma_Assoc_Add (S, R, K);
   end Lemma_Assoc_Add_F;

   procedure Lemma_Zero_Add_Once_F (K : Element) is
      pragma Annotate
        (GNATprove, Unhide_Info, "Expression_Function_Body", "+");
      pragma Annotate
        (GNATprove, Unhide_Info, "Expression_Function_Body", "-");
      pragma Annotate
        (GNATprove, Unhide_Info, "Expression_Function_Body", "*");
   begin
      RL.Lemma_Zero_Add_Once (K);
   end Lemma_Zero_Add_Once_F;

   procedure Lemma_Add_Zero_Once_F (S : Element) is
      pragma Annotate
        (GNATprove, Unhide_Info, "Expression_Function_Body", "+");
      pragma Annotate
        (GNATprove, Unhide_Info, "Expression_Function_Body", "-");
      pragma Annotate
        (GNATprove, Unhide_Info, "Expression_Function_Body", "*");
   begin
      RL.Lemma_Add_Zero_Once (S);
   end Lemma_Add_Zero_Once_F;

   procedure Lemma_Mul_One_Once_F (P : Element) is
      pragma Annotate
        (GNATprove, Unhide_Info, "Expression_Function_Body", "+");
      pragma Annotate
        (GNATprove, Unhide_Info, "Expression_Function_Body", "-");
      pragma Annotate
        (GNATprove, Unhide_Info, "Expression_Function_Body", "*");
   begin
      RL.Lemma_Mul_One_Once (P);
   end Lemma_Mul_One_Once_F;

   procedure Lemma_Assoc_Mul_F (P, Fc, B : Element) is
      pragma Annotate
        (GNATprove, Unhide_Info, "Expression_Function_Body", "+");
      pragma Annotate
        (GNATprove, Unhide_Info, "Expression_Function_Body", "-");
      pragma Annotate
        (GNATprove, Unhide_Info, "Expression_Function_Body", "*");
   begin
      RL.Lemma_Assoc_Mul (P, Fc, B);
   end Lemma_Assoc_Mul_F;

   procedure Lemma_Zero_Mul_R_F (X : Element) is
      pragma Annotate
        (GNATprove, Unhide_Info, "Expression_Function_Body", "+");
      pragma Annotate
        (GNATprove, Unhide_Info, "Expression_Function_Body", "-");
      pragma Annotate
        (GNATprove, Unhide_Info, "Expression_Function_Body", "*");
   begin
      RL.Lemma_Zero_Mul_R (X);
   end Lemma_Zero_Mul_R_F;

   procedure Lemma_Corner_Two_W (K0, K1, C : Element) is
      pragma Annotate
        (GNATprove, Unhide_Info, "Expression_Function_Body", "+");
      pragma Annotate
        (GNATprove, Unhide_Info, "Expression_Function_Body", "-");
      pragma Annotate
        (GNATprove, Unhide_Info, "Expression_Function_Body", "*");
   begin
      RL.Lemma_Corner_Two (K0, K1, C);
   end Lemma_Corner_Two_W;

   procedure Lemma_Corner_Even_W (K, C : Element) is
      pragma Annotate
        (GNATprove, Unhide_Info, "Expression_Function_Body", "+");
      pragma Annotate
        (GNATprove, Unhide_Info, "Expression_Function_Body", "-");
      pragma Annotate
        (GNATprove, Unhide_Info, "Expression_Function_Body", "*");
   begin
      RL.Lemma_Corner_Even (K, C);
   end Lemma_Corner_Even_W;

   procedure Lemma_Corner_Odd_W (K, C : Element) is
      pragma Annotate
        (GNATprove, Unhide_Info, "Expression_Function_Body", "+");
      pragma Annotate
        (GNATprove, Unhide_Info, "Expression_Function_Body", "-");
      pragma Annotate
        (GNATprove, Unhide_Info, "Expression_Function_Body", "*");
   begin
      RL.Lemma_Corner_Odd (K, C);
   end Lemma_Corner_Odd_W;

   procedure Lemma_Add_W (A, B : Element) is
      pragma Annotate
        (GNATprove, Unhide_Info, "Expression_Function_Body", "+");
   begin
      null;
   end Lemma_Add_W;

   procedure Lemma_Mul_W (A, B : Element) is
      pragma Annotate
        (GNATprove, Unhide_Info, "Expression_Function_Body", "+");
      pragma Annotate
        (GNATprove, Unhide_Info, "Expression_Function_Body", "-");
      pragma Annotate
        (GNATprove, Unhide_Info, "Expression_Function_Body", "*");
   begin
      null;
   end Lemma_Mul_W;

   function Bit_Of (X : Natural; B : Natural) return Boolean is
   begin
      return (Shift_Right (Unsigned_64 (X), B) and 1) = 1;
   end Bit_Of;

   ----------------------------------------------------------------------
   --  Eq
   ----------------------------------------------------------------------

   function Eq (R : Element_Array; X : Natural; N : Natural)
                return Element
   is
      P : Element := One;
   begin
      for B in 0 .. N - 1 loop
         if Bit_Of (X, B) then
            P := P * R (B);
         else
            P := P * (One - R (B));
         end if;
         pragma Loop_Invariant (Same (P, Eq_Ref (R, X, B + 1)));
      end loop;
      return P;
   end Eq;

   ----------------------------------------------------------------------
   --  Bindeq: from a_N = [W], expand a_{K+1} (Size elements) into a_K
   --  (2 Size elements) in place, highest index first so that no
   --  element is overwritten before it is read.
   ----------------------------------------------------------------------

   --  Pow2 is non-decreasing.
   procedure Lemma_Pow2_Mono (A, B : Natural) with
     Ghost, Global => null,
     Pre  => A <= B and then B <= Max_Bindeq_Log,
     Post => Pow2 (A) <= Pow2 (B),
     Subprogram_Variant => (Decreases => B);

   procedure Lemma_Pow2_Mono (A, B : Natural) is
   begin
      if B > A then
         Lemma_Pow2_Mono (A, B - 1);
      end if;
   end Lemma_Pow2_Mono;

   --  Bindeq scaled by W: the expansion started from [W] instead of
   --  [One]. One product per pair, as upstream (eq.rs, fill_recursive):
   --  the high half is c t, the low half t - c t (ADR 0070).
   procedure Bindeq_From (C : Element_Array; W : Element;
                          B : out Element_Array)
   with
     Global => null,
     Pre  => C'First = 0 and then C'Length <= Max_Bindeq_Log
       and then B'First = 0
       and then To_Big_Integer (B'Length) = Pow2 (C'Length),
     Post => (for all I in B'Range =>
                Same (B (I), W * Bindeq_Ref (C, 0, I)));

   procedure Bindeq_From (C : Element_Array; W : Element;
                          B : out Element_Array)
   is
      N    : constant Natural := C'Length;
      Size : Positive := 1;
      T    : Element;
   begin
      B := [others => Zero];
      B (0) := W;
      Lemma_Mul_One (W);
      for K in reverse 0 .. N - 1 loop
         pragma Loop_Invariant (To_Big_Integer (Size) = Pow2 (N - 1 - K));
         pragma Loop_Invariant
           (for all I in 0 .. Size - 1 =>
              Same (B (I), W * Bindeq_Ref (C, K + 1, I)));
         Lemma_Pow2_Mono (N - K, N);
         pragma Assert (2 * Size <= B'Length);
         for I in reverse 0 .. Size - 1 loop
            T := B (I);
            B (2 * I + 1) := C (K) * T;
            B (2 * I)     := T - B (2 * I + 1);
            RL.Lemma_Scale (W, C (K), Bindeq_Ref (C, K + 1, I));
            RL.Lemma_One_Minus (C (K), Bindeq_Ref (C, K + 1, I));
            Lemma_Mul_Distrib_Sub
              (W, Bindeq_Ref (C, K + 1, I),
               C (K) * Bindeq_Ref (C, K + 1, I));
            pragma Loop_Invariant
              (for all J in 0 .. I - 1 =>
                 Same (B (J), W * Bindeq_Ref (C, K + 1, J)));
            pragma Loop_Invariant
              (for all J in 2 * I .. 2 * Size - 1 =>
                 Same (B (J), W * Bindeq_Ref (C, K, J)));
         end loop;
         Size := 2 * Size;
      end loop;
   end Bindeq_From;

   --  One times each entry is the entry.
   procedure Lemma_Unscale (C : Element_Array; B : Element_Array) with
     Ghost => Proof_Only,
     Global => null,
     Pre  => C'First = 0 and then C'Length <= Max_Bindeq_Log
       and then B'First = 0
       and then (for all I in B'Range =>
                   Same (B (I), One * Bindeq_Ref (C, 0, I))),
     Post => (for all I in B'Range => Same (B (I), Bindeq_Ref (C, 0, I)));

   procedure Lemma_Unscale (C : Element_Array; B : Element_Array) is
   begin
      for I in B'Range loop
         Lemma_Mul_Comm (One, Bindeq_Ref (C, 0, I));
         Lemma_Mul_One (Bindeq_Ref (C, 0, I));
         pragma Loop_Invariant
           (for all J in B'First .. I => Same (B (J), Bindeq_Ref (C, 0, J)));
      end loop;
   end Lemma_Unscale;

   procedure Bindeq (C : Element_Array; B : out Element_Array) is
   begin
      Bindeq_From (C, One, B);
      Lemma_Unscale (C, B);
   end Bindeq;

   ----------------------------------------------------------------------
   --  Bind: a + x (b - a), one product (dense.rs, bind; ADR 0070).
   ----------------------------------------------------------------------

   procedure Bind (A : Element_Array; X : Element; B : out Element_Array)
   is
      A0, A1 : Element;
   begin
      B := [others => Zero];
      for I in B'Range loop
         A0 := Pad (A, 2 * I);
         A1 := Pad (A, 2 * I + 1);
         B (I) := A0 + X * (A1 - A0);
         RL.Lemma_Bind_Pair (X, A0, A1);
         pragma Loop_Invariant
           (for all J in 0 .. I =>
              Same (B (J),
                    (One - X) * Pad (A, 2 * J) + X * Pad (A, 2 * J + 1)));
      end loop;
   end Bind;

   procedure Bind_In_Place
     (A : in out Element_Array; N : in out Natural; X : Element)
   is
      M      : constant Natural := (N + 1) / 2;
      A0, A1 : Element;
   begin
      --  Entry I is written after entries 2 I and 2 I + 1 are read, and
      --  2 I >= I: the entries still to read are the ones that came in.
      for I in 0 .. M - 1 loop
         pragma Loop_Invariant
           (for all K in I .. A'Last => Same (A (K), A'Loop_Entry (K)));
         pragma Loop_Invariant
           (for all J in 0 .. I - 1 =>
              Same (A (J),
                    (One - X) * Pad (A'Loop_Entry (0 .. N - 1), 2 * J)
                    + X * Pad (A'Loop_Entry (0 .. N - 1), 2 * J + 1)));
         A0 := Pad (A (0 .. N - 1), 2 * I);
         A1 := Pad (A (0 .. N - 1), 2 * I + 1);
         A (I) := A0 + X * (A1 - A0);
         RL.Lemma_Bind_Pair (X, A0, A1);
      end loop;
      N := M;
   end Bind_In_Place;

   ----------------------------------------------------------------------
   --  Eval_Quad
   ----------------------------------------------------------------------

   procedure Eval_Quad (W : Element_Array; Base : Natural; T : Term_Array;
                        V : out Element_Array; OK : out Boolean)
   is
      pragma Annotate
        (GNATprove, Unhide_Info, "Expression_Function_Body", Acc_Ref);
      pragma Annotate
        (GNATprove, Unhide_Info, "Expression_Function_Body", Z_Ref);
   begin
      V  := [others => Zero];
      OK := True;
      for I in T'Range loop
         pragma Loop_Invariant (OK = Z_Ref (W, Base, T, I - T'First));
         pragma Loop_Invariant
           (for all G in V'Range =>
              Same (V (G), Acc_Ref (W, Base, T, I - T'First, G)));
         declare
            Tm : constant Term := T (I);
         begin
            if Tm.K = Zero then
               if W (Base + Tm.H1) * W (Base + Tm.H0) /= Zero then
                  OK := False;
               end if;
            else
               V (Tm.G) := V (Tm.G)
                 + ((Tm.K * W (Base + Tm.H1)) * W (Base + Tm.H0));
            end if;
         end;
      end loop;
   end Eval_Quad;

   procedure Lemma_Shape_Of (C : Raw_Circuit) is
   begin
      null;
   end Lemma_Shape_Of;

   ----------------------------------------------------------------------
   --  Lemmas for Eval_Circuit (ghost procedures, bodies proved).
   ----------------------------------------------------------------------

   procedure Lemma_Off_Mono (S : Shape; I, J : Natural) is
      pragma Annotate
        (GNATprove, Unhide_Info, "Expression_Function_Body", Off);
   begin
      if J > I then
         Lemma_Off_Mono (S, I, J - 1);
      end if;
   end Lemma_Off_Mono;

   procedure Lemma_Off_Step (S : Shape; J : Natural) is
      pragma Annotate
        (GNATprove, Unhide_Info, "Expression_Function_Body", Off);
   begin
      null;
   end Lemma_Off_Step;

   --  Acc_Ref and Z_Ref read the buffer at indices >= Base only: two
   --  buffers of the same length that agree from Base on give the
   --  same values.
   procedure Lemma_Acc_Frame (B1, B2 : Element_Array; Base : Natural;
                              T : Term_Array; N : Natural; G : Natural)
   with
     Ghost, Global => null,
     Pre  => B1'First = 0 and then B2'First = 0
       and then B1'Length = B2'Length
       and then Base <= Natural'Last - Max_Wires
       and then N <= T'Length
       and then (for all K in Base .. B1'Last => Same (B1 (K), B2 (K))),
     Post => Same (Acc_Ref (B1, Base, T, N, G), Acc_Ref (B2, Base, T, N, G))
       and then Z_Ref (B1, Base, T, N) = Z_Ref (B2, Base, T, N),
     Subprogram_Variant => (Decreases => N);

   procedure Lemma_Acc_Frame (B1, B2 : Element_Array; Base : Natural;
                              T : Term_Array; N : Natural; G : Natural)
   is
      pragma Annotate
        (GNATprove, Unhide_Info, "Expression_Function_Body", Acc_Ref);
      pragma Annotate
        (GNATprove, Unhide_Info, "Expression_Function_Body", Z_Ref);
   begin
      if N > 0 then
         Lemma_Acc_Frame (B1, B2, Base, T, N - 1, G);
         pragma Assert
           (Same (W_At (B1, Base + T (T'First + N - 1).H1),
                  W_At (B2, Base + T (T'First + N - 1).H1)));
         pragma Assert
           (Same (W_At (B1, Base + T (T'First + N - 1).H0),
                  W_At (B2, Base + T (T'First + N - 1).H0)));
      end if;
   end Lemma_Acc_Frame;

   procedure Lemma_Layer_Frame (C : Circuit; B1, B2 : Element_Array;
                                J, From : Natural)
   is
      pragma Annotate
        (GNATprove, Unhide_Info, "Expression_Function_Body", Layer_Holds);
      S : constant Shape := Shape_Of (C);
   begin
      Lemma_Off_Mono (S, From + 1, J);
      Lemma_Off_Mono (S, From + 1, J + 1);
      for G in 0 .. Seg_Size (S, J) - 1 loop
         Lemma_Acc_Frame (B1, B2, Off (S, J + 1), Layer_Terms (C, J),
                          Layer_Terms (C, J)'Length, G);
         pragma Loop_Invariant
           (for all G2 in 0 .. G =>
              Same (Acc_Ref (B1, Off (S, J + 1), Layer_Terms (C, J),
                             Layer_Terms (C, J)'Length, G2),
                    Acc_Ref (B2, Off (S, J + 1), Layer_Terms (C, J),
                             Layer_Terms (C, J)'Length, G2)));
      end loop;
      Lemma_Acc_Frame (B1, B2, Off (S, J + 1), Layer_Terms (C, J),
                       Layer_Terms (C, J)'Length, 0);
   end Lemma_Layer_Frame;

   procedure Lemma_From_Frame (C : Circuit; B1, B2 : Element_Array;
                               From : Natural)
   is
      S : constant Shape := Shape_Of (C);
   begin
      for G in 0 .. Seg_Size (S, From) - 1 loop
         Lemma_Acc_Frame (B1, B2, Off (S, From + 1), Layer_Terms (C, From),
                          Layer_Terms (C, From)'Length, G);
         pragma Loop_Invariant
           (for all G2 in 0 .. G =>
              Same (Acc_Ref (B1, Off (S, From + 1), Layer_Terms (C, From),
                             Layer_Terms (C, From)'Length, G2),
                    Acc_Ref (B2, Off (S, From + 1), Layer_Terms (C, From),
                             Layer_Terms (C, From)'Length, G2)));
      end loop;
      Lemma_Acc_Frame (B1, B2, Off (S, From + 1), Layer_Terms (C, From),
                       Layer_Terms (C, From)'Length, 0);
   end Lemma_From_Frame;

   procedure Lemma_Layer_Intro (C : Circuit; Wires : Element_Array;
                                J : Natural; V : Element_Array)
   is
      pragma Annotate
        (GNATprove, Unhide_Info, "Expression_Function_Body", Layer_Holds);
   begin
      null;
   end Lemma_Layer_Intro;

   ----------------------------------------------------------------------
   --  Eval_Circuit
   ----------------------------------------------------------------------

   procedure Eval_Circuit (C : Circuit; W : Element_Array;
                           Wires : in out Element_Array; OK : out Boolean)
   is
      S       : constant Shape := Shape_Of (C);
      In_Base : constant Natural := Off (S, C.Last_Layer + 1);
   begin
      --  Segment NL is the input.
      Lemma_Off_Step (S, C.Last_Layer + 1);
      for I in 0 .. C.Ninput - 1 loop
         Wires (In_Base + I) := W (I);
         pragma Loop_Invariant
           (for all K in 0 .. I => Same (Wires (In_Base + K), W (K)));
      end loop;

      OK := True;
      for J in reverse 0 .. C.Last_Layer loop
         pragma Loop_Invariant
           (for all I in 0 .. C.Ninput - 1 =>
              Same (Wires (In_Base + I), W (I)));
         pragma Loop_Invariant
           (for all J2 in J + 1 .. C.Last_Layer => Layer_Holds (C, Wires, J2));
         pragma Loop_Invariant
           (OK = (for all J2 in J + 1 .. C.Last_Layer =>
                    Layer_Z (C, Wires, J2)));
         Lemma_Off_Step (S, J);
         Lemma_Off_Step (S, J + 1);
         Lemma_Off_Mono (S, J + 2, C.Last_Layer + 2);
         Lemma_Off_Mono (S, J + 1, C.Last_Layer + 1);
         declare
            Size     : constant Wire_Count := Seg_Size (S, J);
            Base_In  : constant Natural := Off (S, J + 1);
            Base_Out : constant Natural := Off (S, J);
            V        : Elems_Access :=
              new Element_Array'(0 .. Size - 1 => Zero);
            Layer_OK : Boolean;
            Before   : constant Element_Array := Wires with Ghost;
         begin
            Eval_Quad (Wires, Base_In, Layer_Terms (C, J), V.all, Layer_OK);
            OK := OK and Layer_OK;
            for G in 0 .. Size - 1 loop
               Wires (Base_Out + G) := V (G);
               pragma Loop_Invariant
                 (for all K in 0 .. G => Same (Wires (Base_Out + K), V (K)));
               pragma Loop_Invariant
                 (for all K in Wires'Range =>
                    (if K < Base_Out or else K > Base_Out + G
                     then Same (Wires (K), Before (K))));
            end loop;
            for J2 in J + 1 .. C.Last_Layer loop
               pragma Loop_Invariant
                 (for all J3 in J + 1 .. J2 - 1 =>
                    Layer_Holds (C, Wires, J3)
                    and then Layer_Z (C, Before, J3) = Layer_Z (C, Wires, J3));
               Lemma_Layer_Frame (C, Before, Wires, J2, J);
            end loop;
            Lemma_From_Frame (C, Before, Wires, J);
            Lemma_Layer_Intro (C, Wires, J, V.all);
            Free_Elems (V);
         end;
      end loop;

      pragma Assert
        (OK = (for all J in 0 .. C.Last_Layer => Layer_Z (C, Wires, J)));
      for G in 0 .. C.Noutput - 1 loop
         if Wires (G) /= Zero then
            OK := False;
         end if;
         pragma Loop_Invariant
           (OK = ((for all J in 0 .. C.Last_Layer => Layer_Z (C, Wires, J))
                  and then (for all K in 0 .. G => Wires (K) = Zero)));
      end loop;
   end Eval_Circuit;

   -------------------------------------------------------------------
   --  The wires one segment per layer (ADR 0080, block 4)
   -------------------------------------------------------------------

   procedure Allocate_Segs (S : Shape; Wr : out Seg_Array_Access) is
   begin
      Wr := new Seg_Array'(0 .. S.Last_Layer + 1 => null);
   end Allocate_Segs;

   procedure Release_Segs (Wr : in out Seg_Array_Access) is
   begin
      if Wr /= null then
         for J in Wr'Range loop
            pragma Loop_Invariant
              (for all K in Wr'First .. J - 1 => Wr (K) = null);
            Free_Seg (Wr (J));
         end loop;
         Free_Seg_Array (Wr);
      end if;
   end Release_Segs;

   procedure Lemma_Layer_Seg_Intro
     (C : Circuit; Out_Seg, In_Seg : Element_Array; J : Natural)
   is
      pragma Annotate
        (GNATprove, Unhide_Info, "Expression_Function_Body", Layer_Holds_Seg);
   begin
      null;
   end Lemma_Layer_Seg_Intro;

   procedure Lemma_Layer_Z_Seg_Eq
     (C : Circuit; In_Seg : Element_Array; J : Natural)
   is
      pragma Annotate
        (GNATprove, Unhide_Info, "Expression_Function_Body", Layer_Z_Seg);
   begin
      null;
   end Lemma_Layer_Z_Seg_Eq;

   ----------------------------------------------------------------------
   --  Bind_G
   ----------------------------------------------------------------------

   procedure Bind_G (T : in out Term_Array; Logv : Natural;
                     G0, G1 : Element_Array; Alpha, Beta : Element)
   is
      Before : constant Term_Array := T with Ghost;
   begin
      for I in T'Range loop
         T (I).K := Bound_K (T (I), Logv, G0, G1, Alpha, Beta);
         T (I).G := 0;
         pragma Loop_Invariant
           (for all J in T'First .. I =>
              Same (T (J).K, Bound_K (Before (J), Logv, G0, G1, Alpha, Beta))
              and then T (J).G = 0
              and then T (J).H0 = Before (J).H0
              and then T (J).H1 = Before (J).H1);
         pragma Loop_Invariant
           (for all J in I + 1 .. T'Last =>
              Same (T (J).K, Before (J).K)
              and then T (J).G = Before (J).G
              and then T (J).H0 = Before (J).H0
              and then T (J).H1 = Before (J).H1);
      end loop;
   end Bind_G;

   ----------------------------------------------------------------------
   --  Eval_Bound_Quad
   ----------------------------------------------------------------------

   function Eval_Bound_Quad (T : Term_Array; Logv : Natural;
                             G0, G1 : Element_Array;
                             HC0, HC1 : Element_Array; Logw : Natural;
                             Alpha, Beta : Element) return Element
   is
      S : Element := Zero;
   begin
      for I in T'Range loop
         S := S + ((Bound_K (T (I), Logv, G0, G1, Alpha, Beta)
                      * Eq (HC0, T (I).H0, Logw))
                   * Eq (HC1, T (I).H1, Logw));
         pragma Loop_Invariant
           (Same (S, EBQ_Ref (T, I - T'First + 1, Logv, G0, G1, HC0, HC1,
                              Logw, Alpha, Beta)));
      end loop;
      return S;
   end Eval_Bound_Quad;

   ----------------------------------------------------------------------
   --  Eval_Bound_Quad_T
   ----------------------------------------------------------------------

   --  Pow2 (24) = 2^24, one unfolding at a time.
   procedure Lemma_Pow2_Max with
     Ghost, Global => null,
     Post => Pow2 (Max_Bindeq_Log) = To_Big_Integer (2**Max_Bindeq_Log);

   procedure Lemma_Pow2_Max is
   begin
      pragma Assert (Pow2 (0) = To_Big_Integer (1));
      pragma Assert (Pow2 (1) = To_Big_Integer (2));
      pragma Assert (Pow2 (2) = To_Big_Integer (4));
      pragma Assert (Pow2 (3) = To_Big_Integer (8));
      pragma Assert (Pow2 (4) = To_Big_Integer (16));
      pragma Assert (Pow2 (5) = To_Big_Integer (32));
      pragma Assert (Pow2 (6) = To_Big_Integer (64));
      pragma Assert (Pow2 (7) = To_Big_Integer (128));
      pragma Assert (Pow2 (8) = To_Big_Integer (256));
      pragma Assert (Pow2 (9) = To_Big_Integer (512));
      pragma Assert (Pow2 (10) = To_Big_Integer (1024));
      pragma Assert (Pow2 (11) = To_Big_Integer (2048));
      pragma Assert (Pow2 (12) = To_Big_Integer (4096));
      pragma Assert (Pow2 (13) = To_Big_Integer (8192));
      pragma Assert (Pow2 (14) = To_Big_Integer (16384));
      pragma Assert (Pow2 (15) = To_Big_Integer (32768));
      pragma Assert (Pow2 (16) = To_Big_Integer (65536));
      pragma Assert (Pow2 (17) = To_Big_Integer (131072));
      pragma Assert (Pow2 (18) = To_Big_Integer (262144));
      pragma Assert (Pow2 (19) = To_Big_Integer (524288));
      pragma Assert (Pow2 (20) = To_Big_Integer (1048576));
      pragma Assert (Pow2 (21) = To_Big_Integer (2097152));
      pragma Assert (Pow2 (22) = To_Big_Integer (4194304));
      pragma Assert (Pow2 (23) = To_Big_Integer (8388608));
      pragma Assert (Pow2 (24) = To_Big_Integer (16777216));
   end Lemma_Pow2_Max;

   function Table_Len (L : Natural) return Positive is
      Len : Positive := 1;
   begin
      Lemma_Pow2_Max;
      for K in 1 .. L loop
         pragma Loop_Invariant (To_Big_Integer (Len) = Pow2 (K - 1));
         Lemma_Pow2_Mono (K - 1, Max_Bindeq_Log);
         Len := 2 * Len;
      end loop;
      Lemma_Pow2_Mono (L, Max_Bindeq_Log);
      return Len;
   end Table_Len;

   ----------------------------------------------------------------------
   --  Eq2_Table: fill_recursive of eq.rs (ADR 0080, #105)
   --
   --  The table is filled in one array, as upstream's eq2: the entries
   --  below 2^L split at their high bit, the low half weighted by
   --  (1 - g [L - 1]), the high half by g [L - 1], the two weights of
   --  the two tables carried down the recursion; a leaf is w0 + w1. No
   --  second table. The recursion is of depth L, at most Max_Bindeq_Log
   --  (24), bounded by its variant; the table depends on public data
   --  only (the challenges), and the recursion branches on L alone.
   ----------------------------------------------------------------------

   --  2^L is twice 2^(L - 1).
   procedure Lemma_TL_Step (L : Positive) with
     Ghost => Proof_Only, Global => null,
     Pre  => L <= Max_Bindeq_Log,
     Post => Table_Len (L) = 2 * Table_Len (L - 1);

   procedure Lemma_TL_Step (L : Positive) is
   begin
      pragma Assert (Pow2 (L) = 2 * Pow2 (L - 1));
      pragma Assert (To_Big_Integer (Table_Len (L))
                     = 2 * To_Big_Integer (Table_Len (L - 1)));
      pragma Assert (To_Big_Integer (Table_Len (L))
                     = To_Big_Integer (2 * Table_Len (L - 1)));
   end Lemma_TL_Step;

   --  The factor of the high bit of an index, H.
   function High_F (G : Element_Array; L : Positive; B : Natural)
                    return Element is
     (if B = 1 then G (L - 1) else One - G (L - 1))
   with Ghost => Proof_Only, Global => null,
        Pre => G'First = 0 and then L <= G'Length;

   --  bindeq peeled at the high bit: for X below 2^(L - 1 - K), the
   --  reference of G (0 .. L - 1) from K at X, plus 2^(L - 1 - K) when
   --  B is 1, is the reference of G (0 .. L - 2) from K at X times the
   --  factor of bit L - 1. Bindeq_Ref recurses on the low bit, the
   --  recursion of the table on the high one; associativity joins them.
   procedure Lemma_Peel
     (G : Element_Array; L : Positive; K, X, B : Natural)
   with
     Ghost  => Proof_Only, Global => null,
     Pre    => G'First = 0 and then L <= G'Length
               and then L <= Max_Bindeq_Log
               and then K <= L - 1 and then B <= 1
               and then X < Table_Len (L - 1 - K),
     Post   =>
       Same (Bindeq_Ref (G (0 .. L - 1), K,
                         X + (if B = 1 then Table_Len (L - 1 - K) else 0)),
             Bindeq_Ref (G (0 .. L - 2), K, X) * High_F (G, L, B)),
     Subprogram_Variant => (Decreases => L - 1 - K);

   procedure Lemma_Peel
     (G : Element_Array; L : Positive; K, X, B : Natural)
   is
      H : constant Element := High_F (G, L, B);
   begin
      if K = L - 1 then
         --  X is 0, the index is B: the factor of bit L - 1 times the
         --  empty product, against the empty product times it.
         pragma Assert (Table_Len (0) = 1);
         pragma Assert (X = 0);
         pragma Assert
           (Bindeq_Ref (G (0 .. L - 1), K, B) = H * One);
         pragma Assert (Bindeq_Ref (G (0 .. L - 2), K, 0) = One);
         Lemma_Mul_One (H);
         Lemma_Mul_Comm (One, H);
      else
         Lemma_TL_Step (L - 1 - K);
         declare
            S : constant Positive := Table_Len (L - 2 - K);
            I : constant Natural := X + (if B = 1 then 2 * S else 0);
            F : constant Element :=
              (if X mod 2 = 0 then One - G (K) else G (K));
         begin
            pragma Assert (I mod 2 = X mod 2);
            pragma Assert (I / 2 = X / 2 + (if B = 1 then S else 0));
            pragma Assert (X / 2 < S);
            Lemma_Peel (G, L, K + 1, X / 2, B);
            pragma Assert
              (Bindeq_Ref (G (0 .. L - 1), K, I)
               = F * Bindeq_Ref (G (0 .. L - 1), K + 1, I / 2));
            pragma Assert
              (Bindeq_Ref (G (0 .. L - 2), K, X)
               = F * Bindeq_Ref (G (0 .. L - 2), K + 1, X / 2));
            Lemma_Mul_Assoc (F, Bindeq_Ref (G (0 .. L - 2), K + 1, X / 2), H);
         end;
      end if;
   end Lemma_Peel;

   --  The weights of the two halves: (w - w h) r = w (r (1 - h)) and
   --  (w h) r = w (r h).
   procedure Lemma_Weight (W, H, R : Element) with
     Ghost => Proof_Only, Global => null,
     Post  => Same ((W - W * H) * R, W * (R * (One - H)))
              and then Same ((W * H) * R, W * (R * H));

   procedure Lemma_Weight (W, H, R : Element) is
   begin
      --  w - w h = w (1 - h)
      Lemma_Mul_Distrib_Sub (W, One, H);
      Lemma_Mul_One (W);
      --  (w (1 - h)) r = w ((1 - h) r) = w (r (1 - h))
      Lemma_Mul_Assoc (W, One - H, R);
      Lemma_Mul_Comm (One - H, R);
      --  (w h) r = w (h r) = w (r h)
      Lemma_Mul_Assoc (W, H, R);
      Lemma_Mul_Comm (H, R);
   end Lemma_Weight;

   --  The value of Fill at an entry.
   function Fill_Ref
     (G0, G1 : Element_Array; L : Natural; W0, W1 : Element; X : Natural)
      return Element
   is
     (W0 * Bindeq_Ref (G0 (0 .. L - 1), 0, X)
      + W1 * Bindeq_Ref (G1 (0 .. L - 1), 0, X))
   with Ghost => Proof_Only, Global => null,
        Pre => G0'First = 0 and then G1'First = 0
               and then L <= G0'Length and then L <= G1'Length
               and then L <= Max_Bindeq_Log;

   --  One level of Fill: the two halves filled with the weights of the
   --  high bit give the whole block.
   procedure Lemma_Fill_Step
     (E : Element_Array; Lo : Natural; L : Positive;
      G0, G1 : Element_Array; W0, W1 : Element)
   with
     Ghost  => Proof_Only, Global => null,
     Pre    => G0'First = 0 and then G1'First = 0
               and then L <= G0'Length and then L <= G1'Length
               and then L <= Max_Bindeq_Log
               and then Table_Len (L) = 2 * Table_Len (L - 1)
               and then E'First = 0
               and then Lo <= E'Last
               and then Table_Len (L) - 1 <= E'Last - Lo
               and then
               (for all X in 0 .. Table_Len (L - 1) - 1 =>
                  Same (E (Lo + X),
                        Fill_Ref (G0, G1, L - 1, W0 - W0 * G0 (L - 1),
                                  W1 - W1 * G1 (L - 1), X)))
               and then
               (for all X in 0 .. Table_Len (L - 1) - 1 =>
                  Same (E (Lo + Table_Len (L - 1) + X),
                        Fill_Ref (G0, G1, L - 1, W0 * G0 (L - 1),
                                  W1 * G1 (L - 1), X))),
     Post   =>
       (for all X in 0 .. Table_Len (L) - 1 =>
          Same (E (Lo + X), Fill_Ref (G0, G1, L, W0, W1, X)));

   procedure Lemma_Fill_Step
     (E : Element_Array; Lo : Natural; L : Positive;
      G0, G1 : Element_Array; W0, W1 : Element)
   is
      S : constant Positive := Table_Len (L - 1);
   begin
      pragma Assert (L - 1 - 0 = L - 1);
      for X in 0 .. S - 1 loop
         Lemma_Peel (G0, L, 0, X, 0);
         Lemma_Peel (G1, L, 0, X, 0);
         Lemma_Peel (G0, L, 0, X, 1);
         Lemma_Peel (G1, L, 0, X, 1);
         Lemma_Weight (W0, G0 (L - 1), Bindeq_Ref (G0 (0 .. L - 2), 0, X));
         Lemma_Weight (W1, G1 (L - 1), Bindeq_Ref (G1 (0 .. L - 2), 0, X));
         pragma Assert
           (Same (E (Lo + X), Fill_Ref (G0, G1, L, W0, W1, X)));
         pragma Assert
           (Same (E (Lo + S + X), Fill_Ref (G0, G1, L, W0, W1, S + X)));
         pragma Loop_Invariant
           (for all X2 in 0 .. X =>
              Same (E (Lo + X2), Fill_Ref (G0, G1, L, W0, W1, X2))
              and then
              Same (E (Lo + S + X2), Fill_Ref (G0, G1, L, W0, W1, S + X2)));
      end loop;
   end Lemma_Fill_Step;

   --  E (Lo + X) = W0 bindeq (G0) (X) + W1 bindeq (G1) (X) for X below
   --  2^L, the other entries of E untouched.
   procedure Fill
     (E      : in out Element_Array;
      Lo     : Natural;
      L      : Natural;
      G0, G1 : Element_Array;
      W0, W1 : Element)
   with
     Global => null,
     Pre    => G0'First = 0 and then G1'First = 0
               and then L <= G0'Length and then L <= G1'Length
               and then L <= Max_Bindeq_Log
               and then E'First = 0
               and then Lo <= E'Last
               and then Table_Len (L) - 1 <= E'Last - Lo,
     Post   =>
       (Proof_Only =>
          (for all X in 0 .. Table_Len (L) - 1 =>
             Same (E (Lo + X), Fill_Ref (G0, G1, L, W0, W1, X)))
          and then
          (for all K in E'Range =>
             (if K < Lo or else K > Lo + Table_Len (L) - 1
              then Same (E (K), E'Old (K))))),
     Subprogram_Variant => (Decreases => L);

   procedure Fill
     (E      : in out Element_Array;
      Lo     : Natural;
      L      : Natural;
      G0, G1 : Element_Array;
      W0, W1 : Element)
   is
   begin
      if L = 0 then
         E (Lo) := W0 + W1;
         Lemma_Mul_One (W0);
         Lemma_Mul_One (W1);
         pragma Assert
           (Proof_Only =>
              Bindeq_Ref (G0 (0 .. -1), 0, 0) = One
              and then Bindeq_Ref (G1 (0 .. -1), 0, 0) = One);
      else
         declare
            S    : constant Positive := Table_Len (L - 1);
            W0hi : constant Element := W0 * G0 (L - 1);
            W1hi : constant Element := W1 * G1 (L - 1);
            W0lo : constant Element := W0 - W0hi;
            W1lo : constant Element := W1 - W1hi;
         begin
            Lemma_TL_Step (L);
            Fill (E, Lo, L - 1, G0, G1, W0lo, W1lo);
            Fill (E, Lo + S, L - 1, G0, G1, W0hi, W1hi);
            Lemma_Fill_Step (E, Lo, L, G0, G1, W0, W1);
         end;
      end if;
   end Fill;

   --  One times bindeq (G0) is bindeq (G0): the form of Beq2.
   procedure Lemma_Fill_Beq2
     (E : Element_Array; L : Natural; G0, G1 : Element_Array;
      Alpha : Element)
   with
     Ghost  => Proof_Only, Global => null,
     Pre    => G0'First = 0 and then G1'First = 0
               and then L <= G0'Length and then L <= G1'Length
               and then L <= Max_Bindeq_Log
               and then E'First = 0 and then E'Last = Table_Len (L) - 1
               and then
               (for all X in E'Range =>
                  Same (E (X), Fill_Ref (G0, G1, L, One, Alpha, X))),
     Post   =>
       (for all X in E'Range => Same (E (X), Beq2 (X, L, G0, G1, Alpha)));

   procedure Lemma_Fill_Beq2
     (E : Element_Array; L : Natural; G0, G1 : Element_Array;
      Alpha : Element)
   is
   begin
      for X in E'Range loop
         Lemma_Mul_Comm (One, Bindeq_Ref (G0 (0 .. L - 1), 0, X));
         Lemma_Mul_One (Bindeq_Ref (G0 (0 .. L - 1), 0, X));
         pragma Loop_Invariant
           (for all X2 in 0 .. X =>
              Same (E (X2), Beq2 (X2, L, G0, G1, Alpha)));
      end loop;
   end Lemma_Fill_Beq2;

   procedure Eq2_Table
     (L      : Natural;
      G0, G1 : Element_Array;
      Alpha  : Element;
      E      : out Element_Array)
   is
   begin
      E := [others => Zero];
      Fill (E, 0, L, G0, G1, One, Alpha);
      Lemma_Fill_Beq2 (E, L, G0, G1, Alpha);
   end Eq2_Table;

   procedure Eval_Bound_Quad_T
     (T        : Term_Array;
      Logv     : Natural;
      G0, G1   : Element_Array;
      HC0, HC1 : Element_Array;
      Logw     : Natural;
      Alpha, Beta : Element;
      Result   : out Element)
   is
      pragma Annotate
        (GNATprove, Unhide_Info, "Expression_Function_Body", EBQT_Ref);
      NV  : constant Positive := Table_Len (Logv);
      NW  : constant Positive := Table_Len (Logw);
      E   : Elems_Access := new Element_Array'(0 .. NV - 1 => Zero);
      H0t : Elems_Access := new Element_Array'(0 .. NW - 1 => Zero);
      H1t : Elems_Access := new Element_Array'(0 .. NW - 1 => Zero);
      S   : Element := Zero;
   begin
      --  E = bindeq (G0) + alpha bindeq (G1), the eq2 of every g.
      Eq2_Table (Logv, G0, G1, Alpha, E.all);
      --  bindeq of the two hands' challenges.
      Bindeq (HC0 (0 .. Logw - 1), H0t.all);
      Bindeq (HC1 (0 .. Logw - 1), H1t.all);
      for I in T'Range loop
         pragma Loop_Invariant
           (Proof_Only =>
              Same (S, EBQT_Ref (T, I - T'First, Logv, G0, G1, HC0, HC1,
                                 Logw, Alpha, Beta)));
         declare
            Tm  : constant Term := T (I);
            Dot : constant Element := Pad (E.all, Tm.G);
            Kv  : constant Element :=
              (if Tm.K = Zero then Beta * Dot else Tm.K * Dot);
         begin
            pragma Assert
              (Proof_Only => Same (Dot, Beq2 (Tm.G, Logv, G0, G1, Alpha)));
            pragma Assert
              (Proof_Only =>
                 Same (Pad (H0t.all, Tm.H0), Beq (HC0, Logw, Tm.H0))
                 and then Same (Pad (H1t.all, Tm.H1), Beq (HC1, Logw, Tm.H1)));
            S := S + ((Kv * Pad (H0t.all, Tm.H0)) * Pad (H1t.all, Tm.H1));
         end;
      end loop;
      pragma Assert
        (Proof_Only =>
           Same (S, EBQT_Ref (T, T'Length, Logv, G0, G1, HC0, HC1,
                              Logw, Alpha, Beta)));
      Result := S;
      Free_Elems (E);
      Free_Elems (H0t);
      Free_Elems (H1t);
   end Eval_Bound_Quad_T;

   procedure Lemma_Bindeq_Frame (C1, C2 : Element_Array; K : Natural;
                                 I : Natural)
   is
   begin
      if K < C1'Length then
         Lemma_Bindeq_Frame (C1, C2, K + 1, I / 2);
      end if;
   end Lemma_Bindeq_Frame;

   procedure Lemma_Beq_Frame (C1, C2 : Element_Array; L : Natural;
                              X : Natural)
   is
   begin
      Lemma_Bindeq_Frame (C1 (0 .. L - 1), C2 (0 .. L - 1), 0, X);
   end Lemma_Beq_Frame;

   procedure Lemma_Eq_Frame (R1, R2 : Element_Array; X : Natural;
                             N : Natural)
   is
   begin
      if N > 0 then
         Lemma_Eq_Frame (R1, R2, X, N - 1);
      end if;
   end Lemma_Eq_Frame;

   procedure Lemma_EBQT_Frame
     (T                  : Term_Array;
      N                  : Natural;
      Logv               : Natural;
      G0, G1, D0, D1     : Element_Array;
      HC0, HC1, E0, E1   : Element_Array;
      Logw               : Natural;
      Alpha, Beta        : Element)
   is
      pragma Annotate
        (GNATprove, Unhide_Info, "Expression_Function_Body", EBQT_Ref);
   begin
      if N > 0 then
         Lemma_EBQT_Frame (T, N - 1, Logv, G0, G1, D0, D1, HC0, HC1, E0, E1,
                           Logw, Alpha, Beta);
         declare
            Tm : constant Term := T (T'First + N - 1);
         begin
            Lemma_Beq_Frame (G0, D0, Logv, Tm.G);
            Lemma_Beq_Frame (G1, D1, Logv, Tm.G);
            Lemma_Bindeq_Frame (G0 (0 .. Logv - 1), D0 (0 .. Logv - 1), 0,
                                Tm.G);
            Lemma_Bindeq_Frame (G1 (0 .. Logv - 1), D1 (0 .. Logv - 1), 0,
                                Tm.G);
            Lemma_Beq_Frame (HC0, E0, Logw, Tm.H0);
            Lemma_Beq_Frame (HC1, E1, Logw, Tm.H1);
         end;
      end if;
   end Lemma_EBQT_Frame;

   procedure Lemma_EBQ_Frame
     (T                  : Term_Array;
      N                  : Natural;
      Logv               : Natural;
      G0, G1, D0, D1     : Element_Array;
      HC0, HC1, E0, E1   : Element_Array;
      Logw               : Natural;
      Alpha, Beta        : Element)
   is
   begin
      if N > 0 then
         Lemma_EBQ_Frame (T, N - 1, Logv, G0, G1, D0, D1, HC0, HC1, E0, E1,
                          Logw, Alpha, Beta);
         declare
            Tm : constant Term := T (T'First + N - 1);
         begin
            Lemma_Eq_Frame (G0, D0, Tm.G, Logv);
            Lemma_Eq_Frame (G1, D1, Tm.G, Logv);
            Lemma_Eq_Frame (HC0, E0, Tm.H0, Logw);
            Lemma_Eq_Frame (HC1, E1, Tm.H1, Logw);
         end;
      end if;
   end Lemma_EBQ_Frame;

end Sumcheck_Algebra;
