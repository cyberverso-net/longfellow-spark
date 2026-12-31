pragma SPARK_Mode (On);

package body Catalogue_Values is

   package RL renames SA.RL;

   -------------------------------------------------------------------
   --  The model's lemmas
   -------------------------------------------------------------------

   procedure Lemma_EvalV_Cong (A, B : Value; V : SA.Element_Array) is
   begin
      pragma Assert (Same_Poly (To_P (A), To_P (B)));
      Lemma_Eval_Cong (To_P (A), To_P (B), V);
   end Lemma_EvalV_Cong;

   --  The value of term F of P.
   function TV (P : Poly; F : Positive; V : SA.Element_Array) return Element
   is (CP."*" (P.T (F).C, CP.Value (P.T (F).M, V)))
   with Ghost => Proof_Only, Global => null, Pre => F <= Max_Terms;

   --  P and Q agree on the first I terms but F: the sums differ by the
   --  two terms F.
   procedure Lemma_Replace
     (P, Q : Poly; F : Positive; I : Natural; V : SA.Element_Array)
   with Ghost => Proof_Only, Global => null,
        Pre  => F <= I and then I <= Max_Terms
                and then (for all J in 1 .. I =>
                            (if J /= F then
                               P.T (J).M = Q.T (J).M
                               and then SA.Same (P.T (J).C, Q.T (J).C))),
        Post => SA.Same (CP."+" (Eval_Poly (Q, V, I), TV (P, F, V)),
                         CP."+" (Eval_Poly (P, V, I), TV (Q, F, V)));

   procedure Lemma_Replace
     (P, Q : Poly; F : Positive; I : Natural; V : SA.Element_Array)
   is
      S : constant Element := Eval_Poly (P, V, F - 1) with Ghost => Proof_Only;
   begin
      Lemma_Prefix (P, Q, F - 1, V);
      --  At F: (S + tq) + tp = (S + tp) + tq.
      RL.Lemma_Assoc_Add (S, TV (Q, F, V), TV (P, F, V));
      SA.Lemma_Add_Comm (TV (Q, F, V), TV (P, F, V));
      RL.Lemma_Assoc_Add (S, TV (P, F, V), TV (Q, F, V));
      pragma Assert
        (SA.Same (CP."+" (Eval_Poly (Q, V, F), TV (P, F, V)),
                  CP."+" (Eval_Poly (P, V, F), TV (Q, F, V))));
      for J in F + 1 .. I loop
         Lemma_Value_Cong (P.T (J).M, Q.T (J).M, V);
         pragma Assert (SA.Same (TV (P, J, V), TV (Q, J, V)));
         --  (EQ + t) + tp = (EQ + tp) + t, and the same for P.
         RL.Lemma_Assoc_Add (Eval_Poly (Q, V, J - 1), TV (Q, J, V),
                             TV (P, F, V));
         SA.Lemma_Add_Comm (TV (Q, J, V), TV (P, F, V));
         RL.Lemma_Assoc_Add (Eval_Poly (Q, V, J - 1), TV (P, F, V),
                             TV (Q, J, V));
         RL.Lemma_Assoc_Add (Eval_Poly (P, V, J - 1), TV (P, J, V),
                             TV (Q, F, V));
         SA.Lemma_Add_Comm (TV (P, J, V), TV (Q, F, V));
         RL.Lemma_Assoc_Add (Eval_Poly (P, V, J - 1), TV (Q, F, V),
                             TV (P, J, V));
         pragma Loop_Invariant
           (SA.Same (CP."+" (Eval_Poly (Q, V, J), TV (P, F, V)),
                     CP."+" (Eval_Poly (P, V, J), TV (Q, F, V))));
      end loop;
   end Lemma_Replace;

   procedure Lemma_AddT
     (A : Value; M : Monomial; C : Element; V : SA.Element_Array)
   is
      P  : constant Poly := To_P (A) with Ghost => Proof_Only;
      R  : constant Value := AddT_M (A, M, C) with Ghost => Proof_Only;
      F  : constant Natural := Fnd (A, M) with Ghost => Proof_Only;
   begin
      if C = Zero then
         Lemma_Eq_Same (C, Zero);
         SA.Lemma_Mul_Comm (C, CP.Value (M, V));
         RL.Lemma_Mul_Zero (CP.Value (M, V));
         SA.Lemma_Add_Zero (EvalV (A, V));
         return;
      end if;
      pragma Assert (Add_Fits (P, M));
      Lemma_Add_M (P, M, C, V);
      if F = 0 or else CP."+" (A.T (F).C, C) /= Zero then
         --  Appended, or the term of M changed: Add_M's terms.
         pragma Assert (Same_Poly (To_P (R), Add_M (P, M, C)));
         Lemma_Eval_Cong (To_P (R), Add_M (P, M, C), V);
      else
         --  The term of M goes: Add_M has a zero at F, and term F of
         --  the result is A's last term.
         declare
            Q  : constant Poly := Add_M (P, M, C) with Ghost => Proof_Only;
            QR : constant Poly := To_P (R) with Ghost => Proof_Only;
         begin
            Lemma_Eq_Same (CP."+" (A.T (F).C, C), Zero);
            pragma Assert (SA.Same (Q.T (F).C, Zero));
            SA.Lemma_Mul_Comm (Q.T (F).C, CP.Value (Q.T (F).M, V));
            RL.Lemma_Mul_Zero (CP.Value (Q.T (F).M, V));
            pragma Assert (SA.Same (TV (Q, F, V), Zero));
            --  Eval (Q) = E (Q, N - 1) + t_N.
            pragma Assert
              (Eval (Q, V) = CP."+" (Eval_Poly (Q, V, A.N - 1), TV (Q, A.N, V)));
            if F = A.N then
               Lemma_Prefix (QR, Q, A.N - 1, V);
               SA.Lemma_Add_Zero (Eval_Poly (Q, V, A.N - 1));
            else
               --  QR's term F is Q's term N.
               Lemma_Replace (Q, QR, F, A.N - 1, V);
               Lemma_Value_Cong (QR.T (F).M, Q.T (A.N).M, V);
               pragma Assert (SA.Same (TV (QR, F, V), TV (Q, A.N, V)));
               RL.Lemma_Zero_Add (Eval_Poly (QR, V, A.N - 1));
               SA.Lemma_Add_Zero (Eval_Poly (QR, V, A.N - 1));
            end if;
            pragma Assert (SA.Same (Eval (QR, V), Eval (Q, V)));
         end;
      end if;
   end Lemma_AddT;

   procedure Lemma_AddT_Cong (A, B : Value; Ma, Mb : Monomial; C : Element)
   is
   begin
      for J in 1 .. A.N loop
         pragma Loop_Invariant
           (Find (To_P (A), Ma, J) = Find (To_P (B), Mb, J));
      end loop;
      pragma Assert (Fnd (A, Ma) = Fnd (B, Mb));
   end Lemma_AddT_Cong;

   procedure Lemma_Same_Value_Trans (A, B, C : Value) is null;

   --  The value of AddF, term by term.
   procedure Lemma_AddF (A, B : Value; I : Natural; V : SA.Element_Array)
   with Ghost => Proof_Only, Global => null,
        Pre  => Max_Value_Terms <= Max_Terms and then I <= B.N
                and then AddF_Fits (A, B, I),
        Post => SA.Same (EvalV (AddF (A, B, I), V),
                         CP."+" (EvalV (A, V), EvalV_To (B, V, I))),
        Subprogram_Variant => (Decreases => I);

   procedure Lemma_AddF (A, B : Value; I : Natural; V : SA.Element_Array)
   is
   begin
      if I = 0 then
         SA.Lemma_Add_Zero (EvalV (A, V));
      else
         Lemma_AddF (A, B, I - 1, V);
         Lemma_AddT (AddF (A, B, I - 1), B.T (I).M, B.T (I).C, V);
         RL.Lemma_Assoc_Add
           (EvalV (A, V), EvalV_To (B, V, I - 1),
            CP."*" (B.T (I).C, CP.Value (B.T (I).M, V)));
      end if;
   end Lemma_AddF;

   procedure Lemma_Sum (R, A, B : Value; V : SA.Element_Array) is
   begin
      Lemma_AddF (A, B, B.N, V);
      Lemma_EvalV_Cong (R, AddF (A, B, B.N), V);
   end Lemma_Sum;

   --  The value of ScaleF, term by term.
   procedure Lemma_ScaleF
     (K : Element; A : Value; I : Natural; V : SA.Element_Array)
   with Ghost => Proof_Only, Global => null,
        Pre  => Max_Value_Terms <= Max_Terms and then I <= A.N
                and then ScaleF_Fits (K, A, I),
        Post => SA.Same (EvalV (ScaleF (K, A, I), V),
                         CP."*" (K, EvalV_To (A, V, I))),
        Subprogram_Variant => (Decreases => I);

   procedure Lemma_ScaleF
     (K : Element; A : Value; I : Natural; V : SA.Element_Array)
   is
   begin
      if I = 0 then
         RL.Lemma_Mul_Zero (K);
      else
         Lemma_ScaleF (K, A, I - 1, V);
         Lemma_AddT
           (ScaleF (K, A, I - 1), A.T (I).M, CP."*" (K, A.T (I).C), V);
         SA.Lemma_Mul_Assoc (K, A.T (I).C, CP.Value (A.T (I).M, V));
         SA.Lemma_Mul_Distrib
           (K, EvalV_To (A, V, I - 1),
            CP."*" (A.T (I).C, CP.Value (A.T (I).M, V)));
      end if;
   end Lemma_ScaleF;

   procedure Lemma_Scaled
     (R : Value; K : Element; A : Value; V : SA.Element_Array)
   is
   begin
      Lemma_ScaleF (K, A, A.N, V);
      Lemma_EvalV_Cong (R, ScaleF (K, A, A.N), V);
   end Lemma_Scaled;

   --  The value of MonoF, variable by variable.
   procedure Lemma_MonoF_To
     (A, B : Monomial; I : Natural; V : SA.Element_Array)
   with Ghost => Proof_Only, Global => null,
        Pre  => I <= B.D and then A.D + B.D <= Max_Degree,
        Post => SA.Same (CP.Value (MonoF (A, B, I), V),
                         CP."*" (CP.Value (A, V), Eval_Mono (B, V, I))),
        Subprogram_Variant => (Decreases => I);

   procedure Lemma_MonoF_To
     (A, B : Monomial; I : Natural; V : SA.Element_Array)
   is
   begin
      if I = 0 then
         SA.Lemma_Mul_One (CP.Value (A, V));
      else
         Lemma_MonoF_To (A, B, I - 1, V);
         Lemma_Ins (MonoF (A, B, I - 1), B.V (I), V);
         SA.Lemma_Mul_Assoc
           (CP.Value (A, V), Eval_Mono (B, V, I - 1), V_At (V, B.V (I)));
      end if;
   end Lemma_MonoF_To;

   procedure Lemma_MonoF (A, B : Monomial; V : SA.Element_Array) is
   begin
      Lemma_MonoF_To (A, B, B.D, V);
   end Lemma_MonoF;

   --  The value of term I of A.
   function TA (A : Value; I : Positive; V : SA.Element_Array)
     return Element
   is (CP."*" (A.T (I).C, CP.Value (A.T (I).M, V)))
   with Ghost => Proof_Only, Global => null, Pre => I <= Max_Value_Terms;

   --  The last step of Lemma_RowF, by the ring laws alone, in a context
   --  that holds only its four facts: if the row to J is the row to
   --  J - 1 plus product P, the row to J - 1 is s + t e0, P is t u, and
   --  the first J terms of B are e0 + u, then the row to J is s + t
   --  times the first J terms of B.
   procedure Lemma_RowF_Step (R_J, R_J1, P, S, T, E0, U, E_J : Element)
   with Ghost => Proof_Only, Global => null,
        Pre  => SA.Same (R_J, CP."+" (R_J1, P))
                and then SA.Same (R_J1, CP."+" (S, CP."*" (T, E0)))
                and then SA.Same (P, CP."*" (T, U))
                and then SA.Same (E_J, CP."+" (E0, U)),
        Post => SA.Same (R_J, CP."+" (S, CP."*" (T, E_J)));

   procedure Lemma_RowF_Step (R_J, R_J1, P, S, T, E0, U, E_J : Element) is
   begin
      --  (s + t e0) + t u = s + t (e0 + u).
      RL.Lemma_Assoc_Add (S, CP."*" (T, E0), CP."*" (T, U));
      SA.Lemma_Mul_Distrib (T, E0, U);
   end Lemma_RowF_Step;

   --  The value of RowF, term by term.
   procedure Lemma_RowF
     (A, B : Value; I : Positive; S : Value; J : Natural;
      V    : SA.Element_Array)
   with Ghost => Proof_Only, Global => null,
        Pre  => Max_Value_Terms <= Max_Terms and then I <= A.N
                and then J <= B.N
                and then RowF_Fits (A, B, I, S, J),
        Post => SA.Same (EvalV (RowF (A, B, I, S, J), V),
                         CP."+" (EvalV (S, V),
                                 CP."*" (TA (A, I, V), EvalV_To (B, V, J)))),
        Subprogram_Variant => (Decreases => J);

   procedure Lemma_RowF
     (A, B : Value; I : Positive; S : Value; J : Natural;
      V    : SA.Element_Array)
   is
   begin
      if J = 0 then
         RL.Lemma_Mul_Zero (TA (A, I, V));
         SA.Lemma_Add_Zero (EvalV (S, V));
      else
         declare
            Ca : constant Element := A.T (I).C with Ghost => Proof_Only;
            Cb : constant Element := B.T (J).C with Ghost => Proof_Only;
            Va : constant Element := CP.Value (A.T (I).M, V)
            with Ghost => Proof_Only;
            Vb : constant Element := CP.Value (B.T (J).M, V)
            with Ghost => Proof_Only;
            E0 : constant Element := EvalV_To (B, V, J - 1)
            with Ghost => Proof_Only;
         begin
            Lemma_RowF (A, B, I, S, J - 1, V);
            Lemma_AddT
              (RowF (A, B, I, S, J - 1), ProdM (A, B, I, J),
               CP."*" (Ca, Cb), V);
            Lemma_MonoF (A.T (I).M, B.T (J).M, V);
            --  (Ca Cb) (Va Vb) = (Ca Va) (Cb Vb).
            SA.Lemma_Mul_Assoc (Ca, Cb, CP."*" (Va, Vb));
            RL.Lemma_Scale (Va, Cb, Vb);
            SA.Lemma_Mul_Assoc (Ca, Va, CP."*" (Cb, Vb));
            pragma Assert
              (SA.Same (CP."*" (CP."*" (Ca, Cb), CP."*" (Va, Vb)),
                        CP."*" (TA (A, I, V), CP."*" (Cb, Vb))));
            --  The four facts of the last step, then the step itself in
            --  Lemma_RowF_Step's small context.
            pragma Assert
              (SA.Same (EvalV (RowF (A, B, I, S, J), V),
                        CP."+" (EvalV (RowF (A, B, I, S, J - 1), V),
                                CP."*" (CP."*" (Ca, Cb),
                                        CP.Value (ProdM (A, B, I, J), V)))));
            pragma Assert
              (SA.Same (CP."*" (CP."*" (Ca, Cb),
                                CP.Value (ProdM (A, B, I, J), V)),
                        CP."*" (TA (A, I, V), CP."*" (Cb, Vb))));
            pragma Assert
              (SA.Same (EvalV_To (B, V, J), CP."+" (E0, CP."*" (Cb, Vb))));
            Lemma_RowF_Step
              (R_J  => EvalV (RowF (A, B, I, S, J), V),
               R_J1 => EvalV (RowF (A, B, I, S, J - 1), V),
               P    => CP."*" (CP."*" (Ca, Cb),
                               CP.Value (ProdM (A, B, I, J), V)),
               S    => EvalV (S, V),
               T    => TA (A, I, V),
               E0   => E0,
               U    => CP."*" (Cb, Vb),
               E_J  => EvalV_To (B, V, J));
         end;
      end if;
   end Lemma_RowF;

   --  The value of MulF, row by row.
   procedure Lemma_MulF (A, B : Value; I : Natural; V : SA.Element_Array)
   with Ghost => Proof_Only, Global => null,
        Pre  => Max_Value_Terms <= Max_Terms and then I <= A.N
                and then MulF_Fits (A, B, I),
        Post => SA.Same (EvalV (MulF (A, B, I), V),
                         CP."*" (EvalV_To (A, V, I), EvalV (B, V))),
        Subprogram_Variant => (Decreases => I);

   procedure Lemma_MulF (A, B : Value; I : Natural; V : SA.Element_Array)
   is
   begin
      if I = 0 then
         SA.Lemma_Mul_Comm (Zero, EvalV (B, V));
         RL.Lemma_Mul_Zero (EvalV (B, V));
      else
         Lemma_MulF (A, B, I - 1, V);
         Lemma_RowF (A, B, I, MulF (A, B, I - 1), B.N, V);
         RL.Lemma_Mul_Distrib_R
           (EvalV_To (A, V, I - 1), TA (A, I, V), EvalV (B, V));
      end if;
   end Lemma_MulF;

   procedure Lemma_Product (R, A, B : Value; V : SA.Element_Array) is
   begin
      Lemma_MulF (A, B, A.N, V);
      Lemma_EvalV_Cong (R, MulF (A, B, A.N), V);
   end Lemma_Product;

   procedure Lemma_Var (X : Positive; V : SA.Element_Array) is
      M : constant Monomial := Var (X).T (1).M with Ghost => Proof_Only;
   begin
      pragma Assert (M.D = 1 and then M.V (1) = X);
      pragma Assert
        (SA.Same (CP.Value (M, V), CP."*" (One, V_At (V, X))));
      RL.Lemma_One_Mul (V_At (V, X));
      RL.Lemma_One_Mul (CP.Value (M, V));
      RL.Lemma_Zero_Add (CP."*" (One, CP.Value (M, V)));
   end Lemma_Var;

   procedure Lemma_Const_Value (A : Value; V : SA.Element_Array) is
      P : constant Poly := To_P (A) with Ghost => Proof_Only;
   begin
      if A.N >= 2 then
         pragma Assert (A.T (1).M = Unit and then A.T (2).M = Unit);
         pragma Assert (False);
      elsif A.N = 1 then
         pragma Assert (A.T (1).M = Unit);
         pragma Assert (P.T (1) = A.T (1));
         pragma Assert (CP.Value (Unit, V) = One);
         pragma Assert
           (EvalV (A, V) = CP."+" (Zero, CP."*" (A.T (1).C, One)));
         SA.Lemma_Mul_One (A.T (1).C);
         RL.Lemma_Zero_Add (CP."*" (A.T (1).C, One));
      end if;
   end Lemma_Const_Value;

   procedure Lemma_Point_Claim
     (X : Value; B : Positive; Ng, D : Value; V : SA.Element_Array)
   is
      A  : constant Element := V_At (V, B) with Ghost => Proof_Only;
      Ex : constant Element := EvalV (X, V) with Ghost => Proof_Only;
   begin
      Lemma_Sum (D, Var (B), Ng, V);
      Lemma_Scaled (Ng, SA.Neg (One), X, V);
      Lemma_Var (B, V);
      --  Neg (One) * x = Neg (x).
      SA.Lemma_Mul_Comm (SA.Neg (One), Ex);
      RL.Lemma_Mul_Neg (Ex, One);
      SA.Lemma_Mul_One (Ex);
      pragma Assert (SA.Same (CP."+" (A, SA.Neg (Ex)), Zero));
      --  a = (a + Neg (x)) + x = x.
      RL.Lemma_Assoc_Add (A, SA.Neg (Ex), Ex);
      SA.Lemma_Add_Comm (SA.Neg (Ex), Ex);
      SA.Lemma_Add_Neg (Ex);
      SA.Lemma_Add_Zero (A);
      RL.Lemma_Zero_Add (Ex);
   end Lemma_Point_Claim;

   procedure Lemma_Same_Terms (P : Poly; A : Value; V : SA.Element_Array) is
   begin
      Lemma_Prefix (P, To_P (A), A.N, V);
   end Lemma_Same_Terms;

   --  The search of Add_Term finds Fnd: F is the first term of
   --  monomial M, or 0 when none has it.
   procedure Lemma_Fnd (A : Value; M : Monomial; F : Natural)
   with Ghost => Proof_Only, Global => null,
        Pre  => Max_Value_Terms <= Max_Terms and then F <= A.N
                and then (if F /= 0 then A.T (F).M = M)
                and then (for all J in 1 .. (if F = 0 then A.N else F - 1) =>
                            A.T (J).M /= M),
        Post => F = Fnd (A, M);

   procedure Lemma_Fnd (A : Value; M : Monomial; F : Natural) is
      P : constant Poly := To_P (A) with Ghost => Proof_Only;
      Q : constant Natural := Find (P, M, A.N) with Ghost => Proof_Only;
   begin
      pragma Assert (for all J in 1 .. A.N => P.T (J).M = A.T (J).M);
      if F = 0 then
         pragma Assert (Q = 0);
      else
         pragma Assert (P.T (F).M = M);
         pragma Assert (Q /= 0);
         pragma Assert (not (Q < F));
         pragma Assert (not (Q > F));
      end if;
   end Lemma_Fnd;

   --------------
   -- Add_Term --
   --------------

   procedure Add_Term
     (A  : in out Value;
      M  : Monomial;
      C  : Element;
      Ok : out Boolean)
   is
      F : Natural := 0;
   begin
      Ok := True;
      if C = Zero then
         return;
      end if;
      for I in 1 .. A.N loop
         if A.T (I).M = M then
            F := I;
            exit;
         end if;
         pragma Loop_Invariant (F = 0);
         pragma Loop_Invariant (for all J in 1 .. I => A.T (J).M /= M);
      end loop;
      if Max_Value_Terms <= Max_Terms then
         Lemma_Fnd (A, M, F);
      end if;
      if F = 0 then
         if A.N = Max_Value_Terms then
            Ok := False;
            return;
         end if;
         A.N := A.N + 1;
         A.T (A.N) := (M => M, C => C);
      elsif CP."+" (A.T (F).C, C) = Zero then
         --  The term goes: the last term takes its place.
         A.T (F) := A.T (A.N);
         A.T (A.N) := (M => Unit, C => Zero);
         A.N := A.N - 1;
      else
         A.T (F).C := CP."+" (A.T (F).C, C);
      end if;
   end Add_Term;

   ---------
   -- Add --
   ---------

   procedure Add
     (A, B : Value;
      R    : out Value;
      Ok   : out Boolean)
   is
   begin
      R := A;
      Ok := True;
      for I in 1 .. B.N loop
         pragma Loop_Invariant (Valid (R) and then Ok);
         pragma Loop_Invariant
           (Proof_Only =>
              (if Max_Value_Terms <= Max_Terms then
                 AddF_Fits (A, B, I - 1)
                 and then Same_Value (R, AddF (A, B, I - 1))));
         declare
            R0 : constant Value := R with Ghost => Proof_Only;
         begin
            Add_Term (R, B.T (I).M, B.T (I).C, Ok);
            if Max_Value_Terms <= Max_Terms then
               Lemma_AddT_Cong
                 (R0, AddF (A, B, I - 1), B.T (I).M, B.T (I).M, B.T (I).C);
               if Ok then
                  Lemma_Same_Value_Trans
                    (R, AddT_M (R0, B.T (I).M, B.T (I).C), AddF (A, B, I));
               end if;
            end if;
         end;
         exit when not Ok;
      end loop;
   end Add;

   -----------
   -- Scale --
   -----------

   procedure Scale
     (K  : Element;
      A  : Value;
      R  : out Value;
      Ok : out Boolean)
   is
   begin
      R := Zero_Value;
      Ok := True;
      for I in 1 .. A.N loop
         pragma Loop_Invariant (Valid (R) and then Ok);
         pragma Loop_Invariant
           (Proof_Only =>
              (if Max_Value_Terms <= Max_Terms then
                 ScaleF_Fits (K, A, I - 1)
                 and then Same_Value (R, ScaleF (K, A, I - 1))));
         declare
            R0 : constant Value := R with Ghost => Proof_Only;
         begin
            Add_Term (R, A.T (I).M, CP."*" (K, A.T (I).C), Ok);
            if Max_Value_Terms <= Max_Terms then
               Lemma_AddT_Cong
                 (R0, ScaleF (K, A, I - 1), A.T (I).M, A.T (I).M,
                  CP."*" (K, A.T (I).C));
               if Ok then
                  Lemma_Same_Value_Trans
                    (R, AddT_M (R0, A.T (I).M, CP."*" (K, A.T (I).C)),
                     ScaleF (K, A, I));
               end if;
            end if;
         end;
         exit when not Ok;
      end loop;
   end Scale;

   --------------
   -- Mul_Mono --
   --------------

   procedure Mul_Mono
     (A, B : Monomial;
      R    : out Monomial;
      Ok   : out Boolean)
   is
   begin
      R := A;
      if A.D + B.D > Max_Degree then
         Ok := False;
         return;
      end if;
      Ok := True;
      for I in 1 .. B.D loop
         pragma Loop_Invariant (Valid (R) and then R.D = A.D + I - 1);
         pragma Loop_Invariant (Proof_Only => R = MonoF (A, B, I - 1));
         Lemma_Ins_Cong (R, MonoF (A, B, I - 1), B.V (I));
         R := Ins_M (R, B.V (I));
      end loop;
   end Mul_Mono;

   ---------
   -- Mul --
   ---------

   procedure Mul
     (A, B : Value;
      R    : out Value;
      Ok   : out Boolean;
      Deep : out Boolean)
   is
      M : Monomial;
   begin
      R := Zero_Value;
      Ok := True;
      Deep := False;
      for I in 1 .. A.N loop
         pragma Loop_Invariant (Valid (R) and then Ok and then not Deep);
         pragma Loop_Invariant
           (Proof_Only =>
              (if Max_Value_Terms <= Max_Terms then
                 MulF_Fits (A, B, I - 1)
                 and then Same_Value (R, MulF (A, B, I - 1))));
         for J in 1 .. B.N loop
            pragma Loop_Invariant (Valid (R) and then Ok and then not Deep);
            pragma Loop_Invariant
              (Proof_Only =>
                 (if Max_Value_Terms <= Max_Terms then
                    MulF_Fits (A, B, I - 1)
                    and then RowF_Fits (A, B, I, MulF (A, B, I - 1), J - 1)
                    and then
                    Same_Value
                      (R, RowF (A, B, I, MulF (A, B, I - 1), J - 1))));
            Mul_Mono (A.T (I).M, B.T (J).M, M, Ok);
            if not Ok then
               Deep := True;
               return;
            end if;
            declare
               R0 : constant Value := R with Ghost => Proof_Only;
            begin
               Add_Term (R, M, CP."*" (A.T (I).C, B.T (J).C), Ok);
               if Max_Value_Terms <= Max_Terms then
                  Lemma_AddT_Cong
                    (R0, RowF (A, B, I, MulF (A, B, I - 1), J - 1),
                     M, ProdM (A, B, I, J), CP."*" (A.T (I).C, B.T (J).C));
                  if Ok then
                     Lemma_Same_Value_Trans
                       (R, AddT_M (R0, M, CP."*" (A.T (I).C, B.T (J).C)),
                        RowF (A, B, I, MulF (A, B, I - 1), J));
                  end if;
               end if;
            end;
            if not Ok then
               return;
            end if;
         end loop;
      end loop;
   end Mul;

   -------------
   -- To_Poly --
   -------------

   procedure To_Poly (A : Value; P : in out Poly) is
   begin
      for I in 1 .. A.N loop
         P.T (I) := A.T (I);
         pragma Loop_Invariant
           (for all J in 1 .. I => P.T (J) = A.T (J));
         pragma Loop_Invariant
           (Proof_Only =>
              (for all J in 1 .. I =>
                 P.T (J).M = A.T (J).M
                 and then SA.Same (P.T (J).C, A.T (J).C)));
      end loop;
      P.N := A.N;
   end To_Poly;

end Catalogue_Values;
