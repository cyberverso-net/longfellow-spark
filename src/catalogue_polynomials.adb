pragma SPARK_Mode (On);

package body Catalogue_Polynomials is

   package RL renames SA.RL;

   -------------------------------------------------------------------
   --  Monomials
   -------------------------------------------------------------------

   --  R is M with X inserted at position Q: the variables of M before
   --  Q, then X, then the rest of M.
   function Inserted (M, R : Monomial; X : Natural; Q : Positive)
     return Boolean
   is (M.D < Max_Degree and then R.D = M.D + 1 and then Q <= R.D
       and then (for all I in 1 .. Q - 1 => R.V (I) = M.V (I))
       and then R.V (Q) = X
       and then (for all I in Q + 1 .. R.D => R.V (I) = M.V (I - 1)))
   with Ghost => Proof_Only, Global => null;

   procedure Lemma_Inserted
     (M, R : Monomial; X : Natural; Q : Positive; V : SA.Element_Array)
   with Ghost => Proof_Only, Global => null,
        Pre  => Inserted (M, R, X, Q),
        Post => SA.Same (Value (R, V), Value (M, V) * V_At (V, X));

   procedure Lemma_Inserted
     (M, R : Monomial; X : Natural; Q : Positive; V : SA.Element_Array)
   is
      Vx : constant Element := V_At (V, X);
   begin
      --  Before Q the products agree.
      for I in 1 .. Q - 1 loop
         pragma Loop_Invariant
           (SA.Same (Eval_Mono (R, V, I), Eval_Mono (M, V, I)));
      end loop;
      pragma Assert
        (SA.Same (Eval_Mono (R, V, Q), Eval_Mono (M, V, Q - 1) * Vx));
      --  After Q, R's product is M's one step behind, times X.
      for I in Q + 1 .. R.D loop
         SA.Lemma_Mul_Assoc
           (Eval_Mono (M, V, I - 2), Vx, V_At (V, M.V (I - 1)));
         SA.Lemma_Mul_Comm (Vx, V_At (V, M.V (I - 1)));
         SA.Lemma_Mul_Assoc
           (Eval_Mono (M, V, I - 2), V_At (V, M.V (I - 1)), Vx);
         pragma Loop_Invariant
           (SA.Same (Eval_Mono (R, V, I), Eval_Mono (M, V, I - 1) * Vx));
      end loop;
   end Lemma_Inserted;

   procedure Lemma_Ins
     (M : Monomial; X : Natural; V : SA.Element_Array)
   is
   begin
      pragma Assert
        (Inserted (M, Ins_M (M, X), X, Pos (M, X, M.D)));
      Lemma_Inserted (M, Ins_M (M, X), X, Pos (M, X, M.D), V);
   end Lemma_Ins;

   procedure Lemma_Rem
     (M : Monomial; X : Natural; V : SA.Element_Array)
   is
   begin
      pragma Assert
        (Inserted (Rem_M (M, X), M, X, Find_V (M, X, M.D)));
      Lemma_Inserted (Rem_M (M, X), M, X, Find_V (M, X, M.D), V);
   end Lemma_Rem;

   procedure Lemma_Times
     (M : Monomial; A, B : Natural; V : SA.Element_Array)
   is
      Vm : constant Element := Value (M, V);
      Va : constant Element := V_At (V, A);
      Vb : constant Element := V_At (V, B);
   begin
      if A = 0 and then B = 0 then
         SA.Lemma_Mul_One (One);
         SA.Lemma_Mul_One (Vm);
      elsif A = 0 then
         Lemma_Ins (M, B, V);
         SA.Lemma_Mul_Comm (One, Vb);
         SA.Lemma_Mul_One (Vb);
      elsif B = 0 then
         Lemma_Ins (M, A, V);
         SA.Lemma_Mul_One (Va);
      else
         Lemma_Ins (M, A, V);
         Lemma_Ins (Ins_M (M, A), B, V);
         SA.Lemma_Mul_Assoc (Vm, Va, Vb);
      end if;
   end Lemma_Times;

   procedure Lemma_Value_Cong (M1, M2 : Monomial; V : SA.Element_Array) is
   begin
      for I in 1 .. M1.D loop
         pragma Loop_Invariant
           (SA.Same (Eval_Mono (M1, V, I), Eval_Mono (M2, V, I)));
      end loop;
   end Lemma_Value_Cong;

   -------------------------------------------------------------------
   --  Polynomials
   -------------------------------------------------------------------

   procedure Lemma_All_Zero (P : Poly; V : SA.Element_Array) is
   begin
      for I in 1 .. P.N loop
         Lemma_Same (P.T (I).C, Zero);
         SA.Lemma_Mul_Comm (Zero, Value (P.T (I).M, V));
         RL.Lemma_Mul_Zero (Value (P.T (I).M, V));
         SA.Lemma_Add_Zero (Eval_Poly (P, V, I - 1));
         pragma Loop_Invariant (SA.Same (Eval_Poly (P, V, I), Zero));
      end loop;
   end Lemma_All_Zero;

   --  Two polynomials with the same first K terms have the same sum of
   --  them.
   procedure Lemma_Prefix (A, B : Poly; K : Natural; V : SA.Element_Array)
   with Ghost => Proof_Only, Global => null,
        Pre  => K <= Max_Terms
                and then (for all J in 1 .. K =>
                            A.T (J).M = B.T (J).M
                            and then SA.Same (A.T (J).C, B.T (J).C)),
        Post => SA.Same (Eval_Poly (A, V, K), Eval_Poly (B, V, K));

   procedure Lemma_Prefix (A, B : Poly; K : Natural; V : SA.Element_Array)
   is
   begin
      for J in 1 .. K loop
         Lemma_Value_Cong (A.T (J).M, B.T (J).M, V);
         pragma Loop_Invariant
           (SA.Same (Eval_Poly (A, V, J), Eval_Poly (B, V, J)));
      end loop;
   end Lemma_Prefix;

   procedure Lemma_Eval_Cong (A, B : Poly; V : SA.Element_Array) is
   begin
      Lemma_Prefix (A, B, A.N, V);
   end Lemma_Eval_Cong;

   procedure Lemma_Same_Sym (A, B : Poly) is null;

   procedure Lemma_Same_Trans (A, B, C : Poly) is null;

   --  The first term found stays found.
   procedure Lemma_Find_Cong (A, B : Poly; M : Monomial; I : Natural)
   with Ghost => Proof_Only, Global => null,
        Pre  => I <= Max_Terms
                and then (for all J in 1 .. I => A.T (J).M = B.T (J).M),
        Post => Find (A, M, I) = Find (B, M, I);

   procedure Lemma_Find_Cong (A, B : Poly; M : Monomial; I : Natural) is
   begin
      for J in 1 .. I loop
         pragma Loop_Invariant (Find (A, M, J) = Find (B, M, J));
      end loop;
   end Lemma_Find_Cong;

   --  Res is Old with C * M added to Old's term I, of monomial M.
   function Added_At
     (Old, Res : Poly; M : Monomial; C : Element; I : Natural)
      return Boolean
   is (Res.N = Old.N and then I in 1 .. Old.N
       and then Old.T (I).M = M and then Res.T (I).M = M
       and then SA.Same (Res.T (I).C, Old.T (I).C + C)
       and then (for all J in 1 .. Old.N =>
                   (if J /= I then
                      Res.T (J).M = Old.T (J).M
                      and then SA.Same (Res.T (J).C, Old.T (J).C))))
   with Ghost => Proof_Only, Global => null;

   procedure Lemma_Added_At
     (Old, Res : Poly; M : Monomial; C : Element; I : Natural;
      V : SA.Element_Array)
   with Ghost => Proof_Only, Global => null,
        Pre  => Added_At (Old, Res, M, C, I),
        Post => SA.Same (Eval (Res, V), Eval (Old, V) + C * Value (M, V));

   procedure Lemma_Added_At
     (Old, Res : Poly; M : Monomial; C : Element; I : Natural;
      V : SA.Element_Array)
   is
      X : constant Element := Value (M, V);
   begin
      Lemma_Prefix (Old, Res, I - 1, V);
      Lemma_Value_Cong (Res.T (I).M, M, V);
      Lemma_Value_Cong (Old.T (I).M, M, V);
      --  Term I: (c + C) x = c x + C x, then regrouped.
      RL.Lemma_Mul_Distrib_R (Old.T (I).C, C, X);
      SA.Lemma_Add_Assoc
        (Eval_Poly (Old, V, I - 1), Old.T (I).C * X, C * X);
      pragma Assert
        (SA.Same (Eval_Poly (Res, V, I), Eval_Poly (Old, V, I) + C * X));
      for J in I + 1 .. Old.N loop
         Lemma_Value_Cong (Res.T (J).M, Old.T (J).M, V);
         SA.Lemma_Add_Assoc
           (Eval_Poly (Old, V, J - 1), C * X,
            Old.T (J).C * Value (Old.T (J).M, V));
         SA.Lemma_Add_Comm (C * X, Old.T (J).C * Value (Old.T (J).M, V));
         SA.Lemma_Add_Assoc
           (Eval_Poly (Old, V, J - 1),
            Old.T (J).C * Value (Old.T (J).M, V), C * X);
         pragma Loop_Invariant
           (SA.Same (Eval_Poly (Res, V, J),
                     Eval_Poly (Old, V, J) + C * X));
      end loop;
   end Lemma_Added_At;

   procedure Lemma_Add_M
     (P : Poly; M : Monomial; C : Element; V : SA.Element_Array)
   is
      F : constant Natural := Find (P, M, P.N);
   begin
      if F /= 0 then
         Lemma_Added_At (P, Add_M (P, M, C), M, C, F, V);
      else
         Lemma_Prefix (P, Add_M (P, M, C), P.N, V);
         pragma Assert
           (SA.Same (Eval (Add_M (P, M, C), V),
                     Eval_Poly (Add_M (P, M, C), V, P.N)
                     + C * Value (M, V)));
      end if;
   end Lemma_Add_M;

   procedure Lemma_Add_M_Cong (A, B : Poly; M : Monomial; C : Element) is
   begin
      Lemma_Find_Cong (A, B, M, A.N);
      pragma Assert
        (if Add_Fits (A, M)
         then Same_Poly (Add_M (A, M, C), Add_M (B, M, C)));
   end Lemma_Add_M_Cong;

   procedure Add_Term
     (P  : in out Poly;
      M  : Monomial;
      C  : Element;
      Ok : out Boolean)
   is
      P0 : constant Poly := P with Ghost => Proof_Only;
   begin
      for J in 1 .. P.N loop
         pragma Loop_Invariant (P = P0);
         pragma Loop_Invariant (Find (P0, M, J - 1) = 0);
         if P.T (J).M = M then
            pragma Assert (Find (P0, M, P0.N) = J);
            P.T (J) := (M => M, C => P.T (J).C + C);
            Ok := True;
            return;
         end if;
      end loop;
      pragma Assert (Find (P0, M, P0.N) = 0);
      if P.N = Max_Terms then
         Ok := False;
         return;
      end if;
      P.N := P.N + 1;
      P.T (P.N) := (M => M, C => C);
      Ok := True;
   end Add_Term;

   -------------------------------------------------------------------
   --  Substitution
   -------------------------------------------------------------------

   procedure Lemma_Slots_Def
     (R0 : Poly; Mp : Monomial; C : Element; F : Slot_Array; S : Natural)
   is
      pragma Annotate
        (GNATprove, Unhide_Info, "Expression_Function_Body", Slots_M);
   begin
      null;
   end Lemma_Slots_Def;

   procedure Lemma_Sub_Def
     (P : Poly; U : Positive; F : Slot_Array; I : Natural)
   is
      pragma Annotate
        (GNATprove, Unhide_Info, "Expression_Function_Body", Sub_M);
   begin
      null;
   end Lemma_Sub_Def;

   --  A step that fails fails the rest.
   procedure Lemma_Slots_Ok
     (R0 : Poly; Mp : Monomial; C : Element; F : Slot_Array; L, K : Natural)
   with Ghost => Proof_Only, Global => null,
        Pre  => Form_Ok (F) and then L <= K and then K <= F'Last,
        Post => (if Slots_M (R0, Mp, C, F, K).Ok
                 then Slots_M (R0, Mp, C, F, L).Ok);

   procedure Lemma_Slots_Ok
     (R0 : Poly; Mp : Monomial; C : Element; F : Slot_Array; L, K : Natural)
   is
   begin
      for J in reverse L .. K - 1 loop
         Lemma_Slots_Def (R0, Mp, C, F, J + 1);
         pragma Loop_Invariant
           (if Slots_M (R0, Mp, C, F, K).Ok
            then Slots_M (R0, Mp, C, F, J).Ok);
      end loop;
   end Lemma_Slots_Ok;

   procedure Lemma_Sub_Ok
     (P : Poly; U : Positive; F : Slot_Array; L, K : Natural)
   with Ghost => Proof_Only, Global => null,
        Pre  => Form_Ok (F) and then L <= K and then K <= Max_Terms,
        Post => (if Sub_M (P, U, F, K).Ok then Sub_M (P, U, F, L).Ok);

   procedure Lemma_Sub_Ok
     (P : Poly; U : Positive; F : Slot_Array; L, K : Natural)
   is
   begin
      for J in reverse L .. K - 1 loop
         Lemma_Sub_Def (P, U, F, J + 1);
         pragma Loop_Invariant
           (if Sub_M (P, U, F, K).Ok then Sub_M (P, U, F, J).Ok);
      end loop;
   end Lemma_Sub_Ok;

   --  The value of the slots, where the constant is one.
   procedure Lemma_Slots
     (R0 : Poly; Mp : Monomial; C : Element; F : Slot_Array; S : Natural;
      V  : SA.Element_Array)
   with Ghost => Proof_Only, Global => null,
        Pre  => Form_Ok (F) and then S <= F'Last
                and then SA.Same (V_At (V, 0), One)
                and then Slots_M (R0, Mp, C, F, S).Ok,
        Post => SA.Same (Eval (Slots_M (R0, Mp, C, F, S).R, V),
                         Eval (R0, V)
                         + (C * Value (Mp, V)) * Eval_Form (F, V, S));

   procedure Lemma_Slots
     (R0 : Poly; Mp : Monomial; C : Element; F : Slot_Array; S : Natural;
      V  : SA.Element_Array)
   is
      K : constant Element := C * Value (Mp, V);
   begin
      Lemma_Slots_Def (R0, Mp, C, F, 0);
      Lemma_Eval_Cong (Slots_M (R0, Mp, C, F, 0).R, R0, V);
      RL.Lemma_Mul_Zero (K);
      SA.Lemma_Add_Zero (Eval (R0, V));
      for L in 1 .. S loop
         Lemma_Slots_Ok (R0, Mp, C, F, L - 1, S);
         pragma Loop_Invariant (Slots_M (R0, Mp, C, F, L - 1).Ok);
         pragma Loop_Invariant
           (SA.Same (Eval (Slots_M (R0, Mp, C, F, L - 1).R, V),
                     Eval (R0, V) + K * Eval_Form (F, V, L - 1)));
         declare
            Sl : constant Slot := F (L);
            Ab : constant Element := V_At (V, Sl.A) * V_At (V, Sl.B);
            E  : constant Element := Eval_Form (F, V, L - 1);
            Rp : constant Poly := Slots_M (R0, Mp, C, F, L - 1).R;
         begin
            Lemma_Slots_Ok (R0, Mp, C, F, L, S);
            Lemma_Slots_Def (R0, Mp, C, F, L);
            Lemma_Eval_Cong
              (Slots_M (R0, Mp, C, F, L).R,
               Add_M (Rp, Times_M (Mp, Sl.A, Sl.B), C * Sl.C), V);
            Lemma_Add_M (Rp, Times_M (Mp, Sl.A, Sl.B), C * Sl.C, V);
            Lemma_Times (Mp, Sl.A, Sl.B, V);
            --  (C c) (Vm ab) = (C Vm) (c ab).
            SA.Lemma_Mul_Assoc (C, Sl.C, Value (Mp, V) * Ab);
            RL.Lemma_Scale (Value (Mp, V), Sl.C, Ab);
            SA.Lemma_Mul_Assoc (C, Value (Mp, V), Sl.C * Ab);
            --  K (E + c ab) = K E + K (c ab).
            SA.Lemma_Mul_Distrib (K, E, Sl.C * Ab);
            SA.Lemma_Add_Assoc (Eval (R0, V), K * E, K * (Sl.C * Ab));
         end;
      end loop;
   end Lemma_Slots;

   procedure Lemma_Sub_M
     (P : Poly; U : Positive; F : Slot_Array; V : SA.Element_Array)
   is
   begin
      Lemma_Sub_Def (P, U, F, 0);
      Lemma_Eval_Cong (Sub_M (P, U, F, 0).R, Empty, V);
      for I in 1 .. P.N loop
         Lemma_Sub_Ok (P, U, F, I - 1, P.N);
         pragma Loop_Invariant (Sub_M (P, U, F, I - 1).Ok);
         pragma Loop_Invariant
           (SA.Same (Eval (Sub_M (P, U, F, I - 1).R, V),
                     Eval_Poly (P, V, I - 1)));
         declare
            T  : constant Term := P.T (I);
            Rp : constant Poly := Sub_M (P, U, F, I - 1).R;
         begin
            Lemma_Sub_Ok (P, U, F, I, P.N);
            Lemma_Sub_Def (P, U, F, I);
            if Find_V (T.M, U, T.M.D) /= 0 then
               Lemma_Eval_Cong
                 (Sub_M (P, U, F, I).R,
                  Slots_M (Rp, Rem_M (T.M, U), T.C, F, F'Last).R, V);
               Lemma_Slots (Rp, Rem_M (T.M, U), T.C, F, F'Last, V);
               Lemma_Rem (T.M, U, V);
               --  (C Vrem) V (U) = C (Vrem V (U)) = C Value (M).
               SA.Lemma_Mul_Assoc
                 (T.C, Value (Rem_M (T.M, U), V), V_At (V, U));
            else
               Lemma_Eval_Cong
                 (Sub_M (P, U, F, I).R, Add_M (Rp, T.M, T.C), V);
               Lemma_Add_M (Rp, T.M, T.C, V);
            end if;
         end;
      end loop;
   end Lemma_Sub_M;

   procedure Substitute_Once
     (P   : Poly;
      U   : Positive;
      F   : Slot_Array;
      Res : out Poly;
      Ok  : out Boolean;
      Any : out Boolean)
   is
      Mp : Monomial;
      Mt : Monomial;
      R0 : Poly with Ghost => Proof_Only;
      Rp : Poly with Ghost => Proof_Only;
   begin
      Res := Empty;
      Ok := True;
      Any := False;
      Lemma_Sub_Def (P, U, F, 0);
      Lemma_Same_Sym (Sub_M (P, U, F, 0).R, Empty);
      for I in 1 .. P.N loop
         pragma Loop_Invariant (Valid (Res) and then Ok);
         pragma Loop_Invariant
           (Sub_M (P, U, F, I - 1).Ok
            and then Same_Poly (Res, Sub_M (P, U, F, I - 1).R));
         pragma Loop_Invariant
           (Any = (for some K in 1 .. I - 1 =>
                     Find_V (P.T (K).M, U, P.T (K).M.D) /= 0));
         Rp := Sub_M (P, U, F, I - 1).R;
         Lemma_Sub_Def (P, U, F, I);
         if Find_V (P.T (I).M, U, P.T (I).M.D) /= 0 then
            Any := True;
            Mp := Rem_M (P.T (I).M, U);
            Lemma_Slots_Def (Rp, Mp, P.T (I).C, F, 0);
            Lemma_Same_Sym (Slots_M (Rp, Mp, P.T (I).C, F, 0).R, Rp);
            Lemma_Same_Trans (Res, Rp, Slots_M (Rp, Mp, P.T (I).C, F, 0).R);
            for S in 1 .. F'Last loop
               pragma Loop_Invariant (Valid (Res) and then Valid (Mp));
               pragma Loop_Invariant
                 (Slots_M (Rp, Mp, P.T (I).C, F, S - 1).Ok
                  and then
                  Same_Poly (Res, Slots_M (Rp, Mp, P.T (I).C, F, S - 1).R));
               Lemma_Slots_Def (Rp, Mp, P.T (I).C, F, S);
               if not Times_Fits (Mp, F (S).A, F (S).B) then
                  Ok := False;
                  Lemma_Slots_Ok (Rp, Mp, P.T (I).C, F, S, F'Last);
                  Lemma_Sub_Ok (P, U, F, I, P.N);
                  return;
               end if;
               Mt := Times_M (Mp, F (S).A, F (S).B);
               R0 := Res;
               Lemma_Add_M_Cong
                 (Res, Slots_M (Rp, Mp, P.T (I).C, F, S - 1).R,
                  Mt, P.T (I).C * F (S).C);
               Add_Term (Res, Mt, P.T (I).C * F (S).C, Ok);
               if not Ok then
                  Lemma_Slots_Ok (Rp, Mp, P.T (I).C, F, S, F'Last);
                  Lemma_Sub_Ok (P, U, F, I, P.N);
                  return;
               end if;
               Lemma_Same_Trans
                 (Res, Add_M (R0, Mt, P.T (I).C * F (S).C),
                  Add_M (Slots_M (Rp, Mp, P.T (I).C, F, S - 1).R, Mt,
                         P.T (I).C * F (S).C));
               Lemma_Same_Sym
                 (Slots_M (Rp, Mp, P.T (I).C, F, S).R,
                  Add_M (Slots_M (Rp, Mp, P.T (I).C, F, S - 1).R, Mt,
                         P.T (I).C * F (S).C));
               Lemma_Same_Trans
                 (Res,
                  Add_M (Slots_M (Rp, Mp, P.T (I).C, F, S - 1).R, Mt,
                         P.T (I).C * F (S).C),
                  Slots_M (Rp, Mp, P.T (I).C, F, S).R);
            end loop;
            Lemma_Same_Sym
              (Sub_M (P, U, F, I).R, Slots_M (Rp, Mp, P.T (I).C, F, F'Last).R);
            Lemma_Same_Trans
              (Res, Slots_M (Rp, Mp, P.T (I).C, F, F'Last).R,
               Sub_M (P, U, F, I).R);
         else
            R0 := Res;
            Lemma_Add_M_Cong (Res, Rp, P.T (I).M, P.T (I).C);
            Add_Term (Res, P.T (I).M, P.T (I).C, Ok);
            if not Ok then
               Lemma_Sub_Ok (P, U, F, I, P.N);
               return;
            end if;
            Lemma_Same_Trans
              (Res, Add_M (R0, P.T (I).M, P.T (I).C),
               Add_M (Rp, P.T (I).M, P.T (I).C));
            Lemma_Same_Sym
              (Sub_M (P, U, F, I).R, Add_M (Rp, P.T (I).M, P.T (I).C));
            Lemma_Same_Trans
              (Res, Add_M (Rp, P.T (I).M, P.T (I).C), Sub_M (P, U, F, I).R);
         end if;
      end loop;
   end Substitute_Once;

end Catalogue_Polynomials;
