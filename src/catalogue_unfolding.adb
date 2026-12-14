pragma SPARK_Mode (On);

package body Catalogue_Unfolding is

   -------------------------------------------------------------------
   --  What the rule reads of a claim
   -------------------------------------------------------------------

   procedure Highest (P : Poly; H : out Natural) is
   begin
      H := 0;
      for I in 1 .. P.N loop
         pragma Loop_Invariant (Proof_Only => H = Highest_M (P, I - 1));
         if P.T (I).C /= Zero and then Top (P.T (I).M) > H then
            H := Top (P.T (I).M);
         end if;
      end loop;
   end Highest;

   procedure Count (P : Poly; N : out Natural) is
   begin
      N := 0;
      for I in 1 .. P.N loop
         pragma Loop_Invariant (Proof_Only => N = Count_M (P, I - 1));
         if P.T (I).C /= Zero then
            N := N + 1;
         end if;
      end loop;
   end Count;

   procedure Lemma_Read_Cong (A, B : Poly) is
   begin
      for I in 1 .. A.N loop
         pragma Assert (Top (A.T (I).M) = Top (B.T (I).M));
         pragma Loop_Invariant
           (Highest_M (A, I) = Highest_M (B, I)
            and then Count_M (A, I) = Count_M (B, I));
      end loop;
   end Lemma_Read_Cong;

   -------------------------------------------------------------------
   --  One substitution: every occurrence of U
   -------------------------------------------------------------------

   --  Dst gets the terms of Src.
   procedure Copy (Src : Poly; Dst : in out Poly)
   with Global => null,
        Pre    => Valid (Src),
        Post   => (Proof_Only => Valid (Dst) and then Same_Poly (Dst, Src));

   procedure Copy (Src : Poly; Dst : in out Poly) is
   begin
      Dst.N := Src.N;
      for J in 1 .. Src.N loop
         Dst.T (J) := Src.T (J);
         pragma Loop_Invariant (Dst.N = Src.N);
         pragma Loop_Invariant
           (for all I in 1 .. J =>
              Dst.T (I).M = Src.T (I).M
              and then Valid (Dst.T (I).M)
              and then SA.Same (Dst.T (I).C, Src.T (I).C));
      end loop;
   end Copy;

   procedure Lemma_Sub_All_Def
     (R : Poly; U : Positive; F : Slot_Array; J : Natural)
   is
      pragma Annotate
        (GNATprove, Unhide_Info, "Expression_Function_Body", Sub_All_M);
   begin
      null;
   end Lemma_Sub_All_Def;

   --  Same_Poly carries Has_U across.
   procedure Lemma_Has_U_Cong (A, B : Poly; U : Natural)
   with Ghost => Proof_Only, Global => null,
        Pre  => Same_Poly (A, B),
        Post => Has_U (A, U) = Has_U (B, U);

   procedure Lemma_Has_U_Cong (A, B : Poly; U : Natural) is
   begin
      for I in 1 .. A.N loop
         CP.Lemma_Find_V_Eq (A.T (I).M, B.T (I).M, U);
         pragma Loop_Invariant
           (for all K in 1 .. I =>
              Find_V (A.T (K).M, U, A.T (K).M.D)
              = Find_V (B.T (K).M, U, B.T (K).M.D));
      end loop;
   end Lemma_Has_U_Cong;

   procedure Lemma_Sub_All_Cong
     (A, B : Poly; U : Positive; F : Slot_Array; J : Natural)
   is
   begin
      Lemma_Sub_All_Def (A, U, F, J);
      Lemma_Sub_All_Def (B, U, F, J);
      Lemma_Has_U_Cong (A, B, U);
      if J = 0 or else not Has_U (A, U) then
         Lemma_Same_Trans (Sub_All_M (A, U, F, J).R, A, B);
         Lemma_Same_Sym (Sub_All_M (B, U, F, J).R, B);
         Lemma_Same_Trans
           (Sub_All_M (A, U, F, J).R, B, Sub_All_M (B, U, F, J).R);
      else
         Lemma_Sub_Cong (A, B, U, F);
         if Sub_M (A, U, F, A.N).Ok then
            Lemma_Sub_All_Cong
              (Sub_M (A, U, F, A.N).R, Sub_M (B, U, F, B.N).R, U, F, J - 1);
            if Sub_All_M (A, U, F, J).Ok then
               Lemma_Same_Trans
                 (Sub_All_M (A, U, F, J).R,
                  Sub_All_M (Sub_M (A, U, F, A.N).R, U, F, J - 1).R,
                  Sub_All_M (Sub_M (B, U, F, B.N).R, U, F, J - 1).R);
               Lemma_Same_Sym
                 (Sub_All_M (B, U, F, J).R,
                  Sub_All_M (Sub_M (B, U, F, B.N).R, U, F, J - 1).R);
               Lemma_Same_Trans
                 (Sub_All_M (A, U, F, J).R,
                  Sub_All_M (Sub_M (B, U, F, B.N).R, U, F, J - 1).R,
                  Sub_All_M (B, U, F, J).R);
            end if;
         end if;
      end if;
   end Lemma_Sub_All_Cong;

   procedure Lemma_Sub_All
     (R : Poly; U : Positive; F : Slot_Array; J : Natural;
      V : SA.Element_Array)
   is
   begin
      Lemma_Sub_All_Def (R, U, F, J);
      if J = 0 or else not Has_U (R, U) then
         Lemma_Eval_Cong (Sub_All_M (R, U, F, J).R, R, V);
      else
         Lemma_Sub_M (R, U, F, V);
         Lemma_Sub_All (Sub_M (R, U, F, R.N).R, U, F, J - 1, V);
         Lemma_Eval_Cong
           (Sub_All_M (R, U, F, J).R,
            Sub_All_M (Sub_M (R, U, F, R.N).R, U, F, J - 1).R, V);
      end if;
   end Lemma_Sub_All;

   --  Same_Poly chained under a condition, so that code that is
   --  compiled calls them without a test of a ghost value.
   procedure Lemma_Cond_Trans (C : Boolean; A, B, X : Poly)
   with Ghost => Proof_Only, Global => null,
        Pre  => (if C then Same_Poly (A, B) and then Same_Poly (B, X)),
        Post => (if C then Same_Poly (A, X));

   procedure Lemma_Cond_Trans (C : Boolean; A, B, X : Poly) is
   begin
      if C then
         Lemma_Same_Trans (A, B, X);
      end if;
   end Lemma_Cond_Trans;

   procedure Lemma_Cond_Sym (C : Boolean; A, B : Poly)
   with Ghost => Proof_Only, Global => null,
        Pre  => (if C then Same_Poly (A, B)),
        Post => (if C then Same_Poly (B, A));

   procedure Lemma_Cond_Sym (C : Boolean; A, B : Poly) is
   begin
      if C then
         Lemma_Same_Sym (A, B);
      end if;
   end Lemma_Cond_Sym;

   procedure Substitute_All
     (P    : in out Poly;
      Res  : in out Poly;
      Ks   : in out Key_Array;
      U    : Positive;
      F    : Slot_Array;
      Ok   : out Boolean;
      Deep : out Boolean)
   is
      P0 : constant Poly := P with Ghost => Proof_Only;
   begin
      Ok := True;
      Deep := False;
      Lemma_Same_Sym (P0, P);
      for J in 1 .. Max_Degree loop
         pragma Loop_Invariant (Valid (P) and then Ok);
         pragma Loop_Invariant
           (Proof_Only =>
              Sub_All_M (P0, U, F, Max_Degree).Ok
              = Sub_All_M (P, U, F, Max_Degree - J + 1).Ok
              and then
              (if Sub_All_M (P0, U, F, Max_Degree).Ok then
                 Same_Poly (Sub_All_M (P0, U, F, Max_Degree).R,
                            Sub_All_M (P, U, F, Max_Degree - J + 1).R)));
         Lemma_Sub_All_Def (P, U, F, Max_Degree - J + 1);
         if not Has_U (P, U) then
            Lemma_Cond_Trans
              (Sub_All_M (P0, U, F, Max_Degree).Ok,
               Sub_All_M (P0, U, F, Max_Degree).R,
               Sub_All_M (P, U, F, Max_Degree - J + 1).R, P);
            Lemma_Cond_Sym
              (Sub_All_M (P0, U, F, Max_Degree).Ok,
               Sub_All_M (P0, U, F, Max_Degree).R, P);
            return;
         end if;
         declare
            Pb : constant Poly := P with Ghost => Proof_Only;
         begin
            Substitute_Once (P, U, F, Res, Ks, Ok, Deep);
            if not Ok then
               return;
            end if;
            Copy (Res, P);
            Lemma_Same_Trans (P, Res, Sub_M (Pb, U, F, Pb.N).R);
            Lemma_Same_Sym (P, Sub_M (Pb, U, F, Pb.N).R);
            Lemma_Sub_All_Cong
              (Sub_M (Pb, U, F, Pb.N).R, P, U, F, Max_Degree - J);
            Lemma_Cond_Trans
              (Sub_All_M (P0, U, F, Max_Degree).Ok,
               Sub_All_M (P0, U, F, Max_Degree).R,
               Sub_All_M (Pb, U, F, Max_Degree - J + 1).R,
               Sub_All_M (Sub_M (Pb, U, F, Pb.N).R, U, F,
                          Max_Degree - J).R);
            Lemma_Cond_Trans
              (Sub_All_M (P0, U, F, Max_Degree).Ok,
               Sub_All_M (P0, U, F, Max_Degree).R,
               Sub_All_M (Sub_M (Pb, U, F, Pb.N).R, U, F,
                          Max_Degree - J).R,
               Sub_All_M (P, U, F, Max_Degree - J).R);
         end;
      end loop;
      Lemma_Sub_All_Def (P, U, F, 0);
      Lemma_Cond_Trans
        (Sub_All_M (P0, U, F, Max_Degree).Ok,
         Sub_All_M (P0, U, F, Max_Degree).R, Sub_All_M (P, U, F, 0).R, P);
      Lemma_Cond_Sym
        (Sub_All_M (P0, U, F, Max_Degree).Ok,
         Sub_All_M (P0, U, F, Max_Degree).R, P);
   end Substitute_All;

   -------------------------------------------------------------------
   --  The unfolding
   -------------------------------------------------------------------

   procedure Lemma_Unfold_Def
     (P0 : Poly; Pool : Slot_Pool; Start : Start_Array; First : Positive;
      K  : Natural)
   is
      pragma Annotate
        (GNATprove, Unhide_Info, "Expression_Function_Body", Unfold_M);
   begin
      null;
   end Lemma_Unfold_Def;

   --  A refused claim stays refused.
   procedure Lemma_Dead
     (P0 : Poly; Pool : Slot_Pool; Start : Start_Array; First : Positive;
      K  : Natural)
   with Ghost => Proof_Only, Global => null,
        Pre  => Starts_Ok (Pool, Start) and then K <= Max_Substitutions
                and then not Unfold_M (P0, Pool, Start, First, K).Live,
        Post => not Closes (P0, Pool, Start, First);

   procedure Lemma_Dead
     (P0 : Poly; Pool : Slot_Pool; Start : Start_Array; First : Positive;
      K  : Natural)
   is
   begin
      for J in K + 1 .. Max_Substitutions loop
         pragma Loop_Invariant
           (not Unfold_M (P0, Pool, Start, First, J - 1).Live);
         Lemma_Unfold_Def (P0, Pool, Start, First, J);
      end loop;
   end Lemma_Dead;

   --  A claim that is zero stays zero.
   procedure Lemma_Stable
     (P0 : Poly; Pool : Slot_Pool; Start : Start_Array; First : Positive;
      K  : Natural)
   with Ghost => Proof_Only, Global => null,
        Pre  => Starts_Ok (Pool, Start) and then K <= Max_Substitutions
                and then Unfold_M (P0, Pool, Start, First, K).Live
                and then All_Zero (Unfold_M (P0, Pool, Start, First, K).R),
        Post => Closes (P0, Pool, Start, First);

   procedure Lemma_Stable
     (P0 : Poly; Pool : Slot_Pool; Start : Start_Array; First : Positive;
      K  : Natural)
   is
   begin
      for J in K + 1 .. Max_Substitutions loop
         pragma Loop_Invariant
           (Unfold_M (P0, Pool, Start, First, J - 1).Live
            and then
            All_Zero (Unfold_M (P0, Pool, Start, First, J - 1).R));
         Lemma_Unfold_Def (P0, Pool, Start, First, J);
         Lemma_Read_Cong
           (Unfold_M (P0, Pool, Start, First, J).R,
            Unfold_M (P0, Pool, Start, First, J - 1).R);
      end loop;
   end Lemma_Stable;

   --  A live state is preceded by live states.
   procedure Lemma_Live_Before
     (P0 : Poly; Pool : Slot_Pool; Start : Start_Array; First : Positive;
      L, K : Natural)
   with Ghost => Proof_Only, Global => null,
        Pre  => Starts_Ok (Pool, Start) and then L <= K
                and then Unfold_M (P0, Pool, Start, First, K).Live,
        Post => Unfold_M (P0, Pool, Start, First, L).Live;

   procedure Lemma_Live_Before
     (P0 : Poly; Pool : Slot_Pool; Start : Start_Array; First : Positive;
      L, K : Natural)
   is
   begin
      for J in reverse L .. K - 1 loop
         Lemma_Unfold_Def (P0, Pool, Start, First, J + 1);
         pragma Loop_Invariant (Unfold_M (P0, Pool, Start, First, J).Live);
      end loop;
   end Lemma_Live_Before;

   procedure Lemma_Unfold_Cong
     (A, B  : Poly; Pool : Slot_Pool; Start : Start_Array; First : Positive;
      K     : Natural)
   is
   begin
      Lemma_Unfold_Def (A, Pool, Start, First, K);
      Lemma_Unfold_Def (B, Pool, Start, First, K);
      if K = 0 then
         Lemma_Read_Cong (A, B);
         Lemma_Same_Sym (Unfold_M (B, Pool, Start, First, 0).R, B);
         Lemma_Same_Trans (A, B, Unfold_M (B, Pool, Start, First, 0).R);
         Lemma_Same_Trans
           (Unfold_M (A, Pool, Start, First, 0).R, A,
            Unfold_M (B, Pool, Start, First, 0).R);
      else
         Lemma_Unfold_Cong (A, B, Pool, Start, First, K - 1);
         declare
            S_A : constant Unfold_State :=
              Unfold_M (A, Pool, Start, First, K - 1);
            S_B : constant Unfold_State :=
              Unfold_M (B, Pool, Start, First, K - 1);
            N_A : constant Unfold_State :=
              Unfold_M (A, Pool, Start, First, K);
            N_B : constant Unfold_State :=
              Unfold_M (B, Pool, Start, First, K);
            H   : constant Natural := Highest_M (S_A.R, S_A.R.N);
         begin
            if not S_A.Live then
               return;
            end if;
            Lemma_Read_Cong (S_A.R, S_B.R);
            pragma Assert (H = Highest_M (S_B.R, S_B.R.N));
            if All_Zero (S_A.R) then
               --  Both keep their state.
               Lemma_Same_Trans (N_A.R, S_A.R, S_B.R);
               Lemma_Same_Sym (N_B.R, S_B.R);
               Lemma_Same_Trans (N_A.R, S_B.R, N_B.R);
            elsif Declared (Start, First, H) then
               declare
                  F : constant Slot_Array := Form_Of (Pool, Start, First, H);
               begin
                  Lemma_Sub_All_Cong (S_A.R, S_B.R, H, F, Max_Degree);
                  if Sub_All_M (S_A.R, H, F, Max_Degree).Ok then
                     Lemma_Read_Cong
                       (Sub_All_M (S_A.R, H, F, Max_Degree).R,
                        Sub_All_M (S_B.R, H, F, Max_Degree).R);
                     Lemma_Same_Trans
                       (N_A.R, Sub_All_M (S_A.R, H, F, Max_Degree).R,
                        Sub_All_M (S_B.R, H, F, Max_Degree).R);
                     Lemma_Same_Sym
                       (N_B.R, Sub_All_M (S_B.R, H, F, Max_Degree).R);
                     Lemma_Same_Trans
                       (N_A.R, Sub_All_M (S_B.R, H, F, Max_Degree).R,
                        N_B.R);
                     Lemma_Read_Cong (N_A.R, N_B.R);
                  end if;
               end;
            end if;
         end;
      end if;
   end Lemma_Unfold_Cong;

   procedure Lemma_Closes_Cong
     (A, B  : Poly; Pool : Slot_Pool; Start : Start_Array; First : Positive)
   is
   begin
      Lemma_Unfold_Cong (A, B, Pool, Start, First, Max_Substitutions);
      if Unfold_M (A, Pool, Start, First, Max_Substitutions).Live then
         Lemma_Read_Cong
           (Unfold_M (A, Pool, Start, First, Max_Substitutions).R,
            Unfold_M (B, Pool, Start, First, Max_Substitutions).R);
      end if;
   end Lemma_Closes_Cong;

   procedure Lemma_Closed
     (P0    : Poly; Pool : Slot_Pool; Start : Start_Array; First : Positive;
      V     : SA.Element_Array)
   is
   begin
      Lemma_Unfold_Def (P0, Pool, Start, First, 0);
      Lemma_Eval_Cong (Unfold_M (P0, Pool, Start, First, 0).R, P0, V);
      for K in 1 .. Max_Substitutions loop
         Lemma_Live_Before
           (P0, Pool, Start, First, K - 1, Max_Substitutions);
         pragma Loop_Invariant
           (Unfold_M (P0, Pool, Start, First, K - 1).Live
            and then
            SA.Same (Eval (Unfold_M (P0, Pool, Start, First, K - 1).R, V),
                     Eval (P0, V)));
         Lemma_Live_Before (P0, Pool, Start, First, K, Max_Substitutions);
         Lemma_Unfold_Def (P0, Pool, Start, First, K);
         declare
            S : constant Unfold_State :=
              Unfold_M (P0, Pool, Start, First, K - 1);
            H : constant Natural := Highest_M (S.R, S.R.N);
         begin
            if All_Zero (S.R) then
               Lemma_Eval_Cong
                 (Unfold_M (P0, Pool, Start, First, K).R, S.R, V);
            else
               pragma Assert (Declared (Start, First, H));
               declare
                  F : constant Slot_Array := Form_Of (Pool, Start, First, H);
                  J : constant Natural := H - First;
               begin
                  pragma Assert (First + J = H);
                  pragma Assert
                    (SA.Same (V_At (V, H),
                              Eval_Form (F, V, Start (J + 1) - Start (J))));
                  Lemma_Sub_All (S.R, H, F, Max_Degree, V);
                  Lemma_Eval_Cong
                    (Unfold_M (P0, Pool, Start, First, K).R,
                     Sub_All_M (S.R, H, F, Max_Degree).R, V);
               end;
            end if;
         end;
      end loop;
      Lemma_All_Zero
        (Unfold_M (P0, Pool, Start, First, Max_Substitutions).R, V);
   end Lemma_Closed;

   procedure Unfold
     (P     : in out Poly;
      Res   : in out Poly;
      Ks    : in out Key_Array;
      Pool  : Slot_Pool;
      Start : Start_Array;
      First : Positive;
      St    : out Unfold_Status)
   is
      P0   : constant Poly := P with Ghost => Proof_Only;
      N    : Natural;
      H    : Natural;
      Ok   : Boolean;
      Deep : Boolean;
   begin
      Lemma_Unfold_Def (P0, Pool, Start, First, 0);
      Count (P, N);
      if N > Max_Claim_Terms then
         St := Too_Large;
         Lemma_Dead (P0, Pool, Start, First, 0);
         return;
      end if;
      Lemma_Same_Sym (Unfold_M (P0, Pool, Start, First, 0).R, P0);
      for K in 1 .. Max_Substitutions loop
         pragma Loop_Invariant (Valid (P));
         pragma Loop_Invariant
           (Proof_Only =>
              Unfold_M (P0, Pool, Start, First, K - 1).Live
              and then
              Same_Poly (P, Unfold_M (P0, Pool, Start, First, K - 1).R));
         Lemma_Unfold_Def (P0, Pool, Start, First, K);
         Lemma_Read_Cong (P, Unfold_M (P0, Pool, Start, First, K - 1).R);
         if All_Zero (P) then
            St := Closed;
            Lemma_Stable (P0, Pool, Start, First, K - 1);
            return;
         end if;
         Highest (P, H);
         if not Declared (Start, First, H) then
            St := Mismatch;
            Lemma_Dead (P0, Pool, Start, First, K);
            return;
         end if;
         declare
            F  : constant Slot_Array := Form_Of (Pool, Start, First, H);
            S  : constant Poly := Unfold_M (P0, Pool, Start, First, K - 1).R
            with Ghost => Proof_Only;
            Pb : constant Poly := P with Ghost => Proof_Only;
         begin
            Lemma_Sub_All_Cong (Pb, S, H, F, Max_Degree);
            Substitute_All (P, Res, Ks, H, F, Ok, Deep);
            if not Ok then
               St := (if Deep then Too_Deep else Too_Large);
               Lemma_Dead (P0, Pool, Start, First, K);
               return;
            end if;
            Lemma_Same_Trans
              (P, Sub_All_M (Pb, H, F, Max_Degree).R,
               Sub_All_M (S, H, F, Max_Degree).R);
            Lemma_Same_Sym
              (Unfold_M (P0, Pool, Start, First, K).R,
               Sub_All_M (S, H, F, Max_Degree).R);
            Lemma_Same_Trans
              (P, Sub_All_M (S, H, F, Max_Degree).R,
               Unfold_M (P0, Pool, Start, First, K).R);
         end;
         Lemma_Read_Cong (P, Unfold_M (P0, Pool, Start, First, K).R);
         Count (P, N);
         if N > Max_Claim_Terms then
            St := Too_Large;
            Lemma_Dead (P0, Pool, Start, First, K);
            return;
         end if;
      end loop;
      Lemma_Read_Cong
        (P, Unfold_M (P0, Pool, Start, First, Max_Substitutions).R);
      if All_Zero (P) then
         St := Closed;
      else
         St := Too_Many;
      end if;
   end Unfold;

end Catalogue_Unfolding;
