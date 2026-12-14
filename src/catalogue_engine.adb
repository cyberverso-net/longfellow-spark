pragma SPARK_Mode (On);

with Ada.Unchecked_Deallocation;

package body Catalogue_Engine is

   use type CK.SA.F.Element;
   use type CU.Unfold_Status;
   use type CP.Monomial;

   procedure Free is new Ada.Unchecked_Deallocation (CP.Poly, Poly_Access);
   procedure Free is new Ada.Unchecked_Deallocation
     (CP.Key_Array, Keys_Access);

   Empty_Terms : constant CP.Term_Array :=
     [others => (M => CP.Unit, C => CP.Zero)];

   ---------------------
   -- Lemma_Points_At --
   ---------------------

   procedure Lemma_Points_At
     (Wt : Witness; Cx : Context; K : CC.Certificate;
      V  : CK.SA.Element_Array)
   is
   begin
      for I in 1 .. Wt.NB loop
         if Wt.Points (I).Var /= 0 then
            CU.Lemma_Closed
              (CV.To_P (Wt.Points (I).D), Cx.Pool.all, Cx.Start.all,
               Cx.First, V);
            CV.Lemma_Point_Claim
              (Wt.Points (I).Expr, Wt.Points (I).Var, Wt.Points (I).Ng,
               Wt.Points (I).D, V);
         end if;
         pragma Loop_Invariant
           (for all J in 1 .. I =>
              (if Wt.Points (J).Var /= 0 then
                 CV.Max_Value_Terms <= CP.Max_Terms
                 and then
                 CK.SA.Same (CP.V_At (V, Wt.Points (J).Var),
                             CV.EvalV (Wt.Points (J).Expr, V))));
      end loop;
   end Lemma_Points_At;

   -------------------
   -- Lemma_Meaning --
   -------------------

   --  The value of MeanF, entry by entry.
   procedure Lemma_MeanF
     (M : CF.Meaning; I : Natural; V : CK.SA.Element_Array)
   with Ghost => Proof_Only, Global => null,
        Pre  => CV.Model_Fits and then I <= CK.Max_Entries
                and then MeanF_Fits (M, I)
                and then CK.SA.Same (CP.V_At (V, 0), CP.One),
        Post => CK.SA.Same (CV.EvalV (MeanF (M, I), V),
                            CK.Eval_Meaning (M.S, M.C, V, I)),
        Subprogram_Variant => (Decreases => I);

   procedure Lemma_MeanF
     (M : CF.Meaning; I : Natural; V : CK.SA.Element_Array)
   is
   begin
      if I > 0 then
         Lemma_MeanF (M, I - 1, V);
         CV.Lemma_AddT
           (MeanF (M, I - 1), Entry_Mono (M.S.V (I)), M.C (I), V);
         if M.S.V (I) /= 0 then
            pragma Assert
              (CP.Value (Entry_Mono (M.S.V (I)), V)
               = CP."*" (CP.One, CP.V_At (V, M.S.V (I))));
            CK.SA.RL.Lemma_One_Mul (CP.V_At (V, M.S.V (I)));
         end if;
         pragma Assert
           (CK.SA.Same (CP.Value (Entry_Mono (M.S.V (I)), V),
                        CK.V_At (V, M.S.V (I))));
      end if;
   end Lemma_MeanF;

   procedure Lemma_Meaning
     (R : Value; M : CF.Meaning; V : CK.SA.Element_Array)
   is
   begin
      Lemma_MeanF (M, M.S.N, V);
      CV.Lemma_EvalV_Cong (R, MeanF (M, M.S.N), V);
   end Lemma_Meaning;

   ----------------------
   -- Lemma_Asserts_At --
   ----------------------

   --  One required assertion at V.
   procedure Lemma_Assert_At
     (Ar : Assert_Rec; Cx : Context; V : CK.SA.Element_Array)
   with Ghost => Proof_Only, Global => null,
        Pre  => Context_Ok (Cx) and then Assert_Closes (Ar, Cx)
                and then CU.Forms_Hold (Cx.Pool.all, Cx.Start.all,
                                        Cx.First, V)
                and then CK.SA.Same (CP.V_At (V, 0), CP.One)
                and then
                CK.SA.Same
                  (CK.SA."*" (CF.Meaning_At (Cx.Asserts (Ar.I).A, V),
                              CF.Meaning_At (Cx.Asserts (Ar.I).B, V)),
                   CP.Zero),
        Post => CV.Model_Fits
                and then CK.SA.Same (CV.EvalV (Ar.X, V), CP.Zero);

   procedure Lemma_Assert_At
     (Ar : Assert_Rec; Cx : Context; V : CK.SA.Element_Array)
   is
   begin
      CU.Lemma_Closed
        (CV.To_P (Ar.D), Cx.Pool.all, Cx.Start.all, Cx.First, V);
      Lemma_Meaning (Ar.MA, Cx.Asserts (Ar.I).A, V);
      Lemma_Meaning (Ar.MB, Cx.Asserts (Ar.I).B, V);
      CV.Lemma_Product (Ar.A, Ar.MA, Ar.MB, V);
      pragma Assert (CK.SA.Same (CV.EvalV (Ar.A, V), CP.Zero));
      CV.Lemma_Scaled (Ar.CA, CK.SA.Neg (Ar.C), Ar.A, V);
      CK.SA.RL.Lemma_Mul_Zero (CK.SA.Neg (Ar.C));
      pragma Assert (CK.SA.Same (CV.EvalV (Ar.CA, V), CP.Zero));
      CV.Lemma_Sum (Ar.D, Ar.X, Ar.CA, V);
      CK.SA.Lemma_Add_Zero (CV.EvalV (Ar.X, V));
   end Lemma_Assert_At;

   procedure Lemma_Done_At
     (Ad : Assert_Done; X : Value; Cx : Context; V : CK.SA.Element_Array)
   is
   begin
      if Ad.Zero then
         pragma Assert (CV.To_P (X).N = 0);
         pragma Assert
           (CK.SA.Same (CV.EvalV (X, V),
                        CP.Eval_Poly (CV.To_P (X), V, 0)));
         pragma Assert
           (CK.SA.Same (CP.Eval_Poly (CV.To_P (X), V, 0), CP.Zero));
      else
         Lemma_Assert_At (Ad.Ar, Cx, V);
         CV.Lemma_EvalV_Cong (Ad.Ar.X, X, V);
      end if;
   end Lemma_Done_At;

   --------------------
   -- Lemma_Times_At --
   --------------------

   --  The value after a place is the value before it.
   procedure Lemma_Place_At
     (Pl : Place_Rec; Cx : Context; V : CK.SA.Element_Array)
   with Ghost => Proof_Only, Global => null,
        Pre  => Context_Ok (Cx) and then CV.Model_Fits
                and then Place_Ok (Pl, Cx)
                and then CU.Forms_Hold (Cx.Pool.all, Cx.Start.all,
                                        Cx.First, V)
                and then CK.SA.Same (CP.V_At (V, 0), CP.One),
        Post => CK.SA.Same (CV.EvalV (Pl.After, V), CV.EvalV (Pl.Before, V));

   procedure Lemma_Place_At
     (Pl : Place_Rec; Cx : Context; V : CK.SA.Element_Array)
   is
   begin
      if Pl.Made and then Pl.Pt.Var /= 0 then
         CU.Lemma_Closed
           (CV.To_P (Pl.Pt.D), Cx.Pool.all, Cx.Start.all, Cx.First, V);
         CV.Lemma_Point_Claim
           (Pl.Pt.Expr, Pl.Pt.Var, Pl.Pt.Ng, Pl.Pt.D, V);
         CV.Lemma_Var (Pl.Pt.Var, V);
         pragma Assert (CV.Same_Value (Pl.After, CV.Var (Pl.Pt.Var)));
         CV.Lemma_EvalV_Cong (Pl.After, CV.Var (Pl.Pt.Var), V);
         CV.Lemma_EvalV_Cong (Pl.Pt.Expr, Pl.Before, V);
         pragma Assert
           (CK.SA.Same (CV.EvalV (Pl.After, V), CP.V_At (V, Pl.Pt.Var)));
      else
         pragma Assert (CV.Same_Value (Pl.After, Pl.Before));
         CV.Lemma_EvalV_Cong (Pl.After, Pl.Before, V);
      end if;
   end Lemma_Place_At;

   procedure Lemma_Times_At
     (Tr : Times_Rec; Cx : Context; V : CK.SA.Element_Array)
   is
   begin
      case Tr.Kind is
         when By_X =>
            CV.Lemma_Const_Value (Tr.X, V);
            CV.Lemma_Scaled (Tr.R, CV.Const_Of (Tr.X), Tr.Y, V);
         when By_Y =>
            CV.Lemma_Const_Value (Tr.Y, V);
            CV.Lemma_Scaled (Tr.R, CV.Const_Of (Tr.Y), Tr.X, V);
            CK.SA.Lemma_Mul_Comm (CV.EvalV (Tr.X, V), CV.EvalV (Tr.Y, V));
         when Product =>
            Lemma_Place_At (Tr.PX, Cx, V);
            Lemma_Place_At (Tr.PY, Cx, V);
            Lemma_Place_At (Tr.PR, Cx, V);
            CV.Lemma_EvalV_Cong (Tr.PX.Before, Tr.X, V);
            CV.Lemma_EvalV_Cong (Tr.PY.Before, Tr.Y, V);
            CV.Lemma_EvalV_Cong (Tr.R, Tr.PR.After, V);
            CV.Lemma_Product (Tr.PR.Before, Tr.PX.After, Tr.PY.After, V);
            pragma Assert
              (CK.SA.Same (CV.EvalV (Tr.R, V), CV.EvalV (Tr.PR.Before, V)));
            pragma Assert
              (CK.SA.Same (CV.EvalV (Tr.PR.Before, V),
                           CP."*" (CV.EvalV (Tr.X, V),
                                   CV.EvalV (Tr.Y, V))));
      end case;
   end Lemma_Times_At;

   procedure Lemma_Asserts_At
     (Wt : Witness; Cx : Context; K : CC.Certificate;
      V  : CK.SA.Element_Array)
   is
   begin
      for I in 1 .. Wt.NA loop
         Lemma_Assert_At (Wt.Asserts (I), Cx, V);
         pragma Loop_Invariant
           (for all J in 1 .. I =>
              CV.Model_Fits
              and then CK.SA.Same (CV.EvalV (Wt.Asserts (J).X, V),
                                   CP.Zero));
      end loop;
   end Lemma_Asserts_At;

   ---------------
   -- Start_Run --
   ---------------

   procedure Start_Run (E : out Engine) is
   begin
      E := (NB    => 0, NA => 0, St => Running,
            Claim => new CP.Poly'(N => 0, T => Empty_Terms),
            Work  => new CP.Poly'(N => 0, T => Empty_Terms),
            PA    => new CP.Poly'(N => 0, T => Empty_Terms),
            AA    => new CP.Poly'(N => 0, T => Empty_Terms),
            Keys  => new CP.Key_Array'(others => 0));
      Run :=
        (NB      => 0,
         Points  => [others => (Expr => CV.Zero_Value, Var => 0,
                                Ng   => CV.Zero_Value,
                                D    => CV.Zero_Value)],
         NA      => 0,
         Asserts => [others => (X  => CV.Zero_Value, I => 0, C => CP.Zero,
                                MA => CV.Zero_Value, MB => CV.Zero_Value,
                                A  => CV.Zero_Value, CA => CV.Zero_Value,
                                D  => CV.Zero_Value)]);
   end Start_Run;

   -------------
   -- End_Run --
   -------------

   procedure End_Run (E : in out Engine) is
   begin
      Free (E.Claim);
      Free (E.Work);
      Free (E.PA);
      Free (E.AA);
      Free (E.Keys);
   end End_Run;

   --  The status of a claim the unfolding refuses.
   function Refusal (U : CU.Unfold_Status) return Status is
     (case U is
         when CU.Closed    => Running,
         when CU.Too_Large => Claim_Too_Large,
         when CU.Too_Deep  => Claim_Too_Deep,
         when CU.Too_Many  => Too_Many_Substitutions,
         when CU.Mismatch  => Claim_Mismatch);

   --  The status of a value that does not fit.
   function Overflow (Deep : Boolean) return Status is
     (if Deep then Claim_Too_Deep else Claim_Too_Large);

   --  A declared variable: neither an input nor beyond the last one.
   function Declared (Cx : Context; B : Natural) return Boolean is
     (B >= Cx.First and then B - Cx.First < Cx.Start'Last)
   with Pre => Context_Ok (Cx);

   --  The claim D is unfolded in E.Claim; a refusal sets the status.
   procedure Close (E : in out Engine; Cx : Context; D : Value)
   with
     Pre  => Buffers_Ok (E) and then Context_Ok (Cx) and then CV.Valid (D),
     Post =>
       (Proof_Only =>
          Buffers_Ok (E)
          and then E.NB = E.NB'Old and then E.NA = E.NA'Old
          and then (E.St = E.St'Old or else E.St /= Running)
          and then
          (if E.St = Running then
             CV.Max_Value_Terms <= CP.Max_Terms
             and then CU.Closes (CV.To_P (D), Cx.Pool.all,
                                 Cx.Start.all, Cx.First)))
   is
      U : CU.Unfold_Status;
   begin
      if CV.Max_Value_Terms > CP.Max_Terms then
         E.St := Claim_Too_Large;
         return;
      end if;
      CV.To_Poly (D, E.Claim.all);
      declare
         P0 : constant CP.Poly := E.Claim.all with Ghost => Proof_Only;
      begin
         CP.Lemma_Same_Sym (P0, P0);
         pragma Assert (Proof_Only => CP.Same_Poly (P0, CV.To_P (D)));
         CU.Lemma_Closes_Cong
           (P0, CV.To_P (D), Cx.Pool.all, Cx.Start.all, Cx.First);
         CU.Unfold (E.Claim.all, E.Work.all, E.Keys.all, Cx.Pool.all,
                    Cx.Start.all, Cx.First, U);
      end;
      if U /= CU.Closed then
         E.St := Refusal (U);
      end if;
   end Close;

   -----------
   -- Point --
   -----------

   procedure Point
     (E  : in out Engine;
      Cx : Context;
      K  : CC.Certificate;
      X  : in out Value)
   is
      B   : Natural;
      Neg : Value;
      D   : Value;
      Ok  : Boolean;
   begin
      if E.St /= Running then
         return;
      end if;
      if E.NB = K.NB then
         E.St := Bindings_Short;
         return;
      end if;
      E.NB := E.NB + 1;
      B := K.Bindings (E.NB);
      if B = 0 then
         Run.NB := E.NB;
         Run.Points (E.NB) :=
           (Expr => X, Var => 0, Ng => CV.Zero_Value, D => CV.Zero_Value);
         return;
      end if;
      if not Declared (Cx, B) then
         E.St := Bad_Binding;
         return;
      end if;
      --  The claim: the variable minus the value.
      CV.Scale (CK.SA.Neg (CP.One), X, Neg, Ok);
      if not Ok then
         E.St := Claim_Too_Large;
         return;
      end if;
      CV.Add (CV.Var (B), Neg, D, Ok);
      if not Ok then
         E.St := Claim_Too_Large;
         return;
      end if;
      Close (E, Cx, D);
      Run.NB := E.NB;
      Run.Points (E.NB) := (Expr => X, Var => B, Ng => Neg, D => D);
      X := CV.Var (B);
   end Point;

   ---------
   -- Add --
   ---------

   procedure Add
     (E    : in out Engine;
      X, Y : Value;
      R    : out Value)
   is
      Ok : Boolean;
   begin
      R := CV.Zero_Value;
      if E.St /= Running then
         return;
      end if;
      CV.Add (X, Y, R, Ok);
      if not Ok then
         E.St := Claim_Too_Large;
      end if;
   end Add;

   -----------
   -- Scale --
   -----------

   procedure Scale
     (E : in out Engine;
      C : CP.Element;
      X : Value;
      R : out Value)
   is
      Ok : Boolean;
   begin
      R := CV.Zero_Value;
      if E.St /= Running then
         return;
      end if;
      CV.Scale (C, X, R, Ok);
      if not Ok then
         E.St := Claim_Too_Large;
      end if;
   end Scale;

   -----------
   -- Times --
   -----------

   procedure Times
     (E      : in out Engine;
      Cx     : Context;
      K      : CC.Certificate;
      X, Y   : Value;
      R      : out Value;
      Points : Point_Flags := All_Points)
   is
      Xo   : Value := X;
      Yo   : Value := Y;
      Ok   : Boolean;
      Deep : Boolean;
   begin
      R := CV.Zero_Value;
      if E.St /= Running then
         return;
      end if;
      if CV.Is_Const (X) then
         Scale (E, CV.Const_Of (X), Y, R);
         Last_Times := (Last_Times with delta Kind => By_X, X => X, Y => Y,
                                              R => R);
         return;
      end if;
      if CV.Is_Const (Y) then
         Scale (E, CV.Const_Of (Y), X, R);
         Last_Times := (Last_Times with delta Kind => By_Y, X => X, Y => Y,
                                              R => R);
         return;
      end if;
      Last_Times :=
        (Kind => Product, X => X, Y => Y, R => CV.Zero_Value,
         PX   => (Made => False, Pt => No_Point, Before | After => X),
         PY   => (Made => False, Pt => No_Point, Before | After => Y),
         PR   => (Made => False, Pt => No_Point,
                  Before | After => CV.Zero_Value));
      if Points (1) and then not CV.Is_Short (Xo) then
         Point (E, Cx, K, Xo);
         if E.St = Running then
            Last_Times.PX := (Made => True, Pt => Run.Points (Run.NB),
                              Before => X, After => Xo);
         end if;
      end if;
      pragma Assert
        (Proof_Only =>
           (if E.St = Running then
              Place_Ok (Last_Times.PX, Cx) and then Last_Times.PX.After = Xo
              and then Last_Times.PX.Before = X));
      if Points (2) and then not CV.Is_Short (Yo) then
         Point (E, Cx, K, Yo);
         if E.St = Running then
            Last_Times.PY := (Made => True, Pt => Run.Points (Run.NB),
                              Before => Y, After => Yo);
         end if;
      end if;
      pragma Assert
        (Proof_Only =>
           (if E.St = Running then
              Place_Ok (Last_Times.PX, Cx) and then Last_Times.PX.After = Xo
              and then Last_Times.PX.Before = X
              and then Place_Ok (Last_Times.PY, Cx)
              and then Last_Times.PY.After = Yo
              and then Last_Times.PY.Before = Y));
      if E.St /= Running then
         return;
      end if;
      CV.Mul (Xo, Yo, R, Ok, Deep);
      if not Ok then
         E.St := Overflow (Deep);
         R := CV.Zero_Value;
         return;
      end if;
      Last_Times.PR := (Made => False, Pt => No_Point, Before | After => R);
      if Points (3) then
         Point (E, Cx, K, R);
         if E.St = Running then
            Last_Times.PR.Made := True;
            Last_Times.PR.Pt := Run.Points (Run.NB);
            Last_Times.PR.After := R;
         end if;
      end if;
      Last_Times.R := R;
   end Times;

   -------------------------------------------------------------------
   --  The required assertions
   -------------------------------------------------------------------

   --  The table's entry of term T, by bisection over the terms in the
   --  order of their numbers; 0 when T is no assertion term. An entry
   --  is returned only when its number is T.
   function Find_Assert (Cx : Context; T : Positive) return Natural
   with Pre  => Context_Ok (Cx),
        Post => Find_Assert'Result = 0
                or else (Find_Assert'Result in Cx.Asserts'Range
                         and then Cx.Asserts (Find_Assert'Result).Term = T)
   is
      Lo : Natural := 1;
      Hi : Natural := Cx.Asserts'Last;
      Mi : Positive;
   begin
      while Lo <= Hi loop
         pragma Loop_Invariant
           (Lo >= 1 and then Hi <= Cx.Asserts'Last
            and then Hi < Natural'Last);
         pragma Loop_Variant (Decreases => Hi - Lo);
         Mi := Lo + (Hi - Lo) / 2;
         if Cx.Asserts (Mi).Term = T then
            return Mi;
         elsif Cx.Asserts (Mi).Term < T then
            Lo := Mi + 1;
         else
            exit when Mi = 1;
            Hi := Mi - 1;
         end if;
      end loop;
      return 0;
   end Find_Assert;

   --  A meaning, coefficient times variable entry by entry, as a value.
   procedure Meaning_Value
     (M  : CF.Meaning;
      R  : out Value;
      Ok : out Boolean)
   with Post =>
          (Proof_Only =>
             CV.Valid (R)
             and then (if Ok and then CV.Model_Fits then Is_Meaning (R, M)))
   is
      Mo : CP.Monomial;
   begin
      R := CV.Zero_Value;
      Ok := True;
      for I in 1 .. M.S.N loop
         pragma Loop_Invariant (CV.Valid (R) and then Ok);
         pragma Loop_Invariant
           (Proof_Only =>
              (if CV.Model_Fits then
                 MeanF_Fits (M, I - 1)
                 and then CV.Same_Value (R, MeanF (M, I - 1))));
         if M.S.V (I) = 0 then
            Mo := CP.Unit;
         elsif CP.Max_Degree >= 1 then
            Mo := (D => 1, V => [1 => M.S.V (I), others => 0]);
         else
            Ok := False;
            return;
         end if;
         declare
            R0 : constant Value := R with Ghost => Proof_Only;
         begin
            CV.Add_Term (R, Mo, M.C (I), Ok);
            if CV.Model_Fits then
               CV.Lemma_AddT_Cong
                 (R0, MeanF (M, I - 1), Mo, Entry_Mono (M.S.V (I)),
                  M.C (I));
               if Ok then
                  CV.Lemma_Same_Value_Trans
                    (R, CV.AddT_M (R0, Mo, M.C (I)), MeanF (M, I));
               end if;
            end if;
         end;
         if not Ok then
            return;
         end if;
      end loop;
   end Meaning_Value;

   --  The order of monomials: their variables from the highest down,
   --  compared in turn; a monomial that is a prefix of another is lower.
   function Mkey_Less (A, B : CP.Monomial) return Boolean
   is
   begin
      for I in 0 .. Integer'Min (A.D, B.D) - 1 loop
         if A.V (A.D - I) /= B.V (B.D - I) then
            return A.V (A.D - I) < B.V (B.D - I);
         end if;
      end loop;
      return A.D < B.D;
   end Mkey_Less;

   --  The term of P, among those whose coefficient is not zero, whose
   --  monomial is highest; 0 when every coefficient is zero.
   function Highest_Term (P : CP.Poly) return Natural
   with Post => Highest_Term'Result <= P.N
   is
      H : Natural := 0;
   begin
      for I in 1 .. P.N loop
         pragma Loop_Invariant (H < I);
         if P.T (I).C /= CP.Zero
           and then (H = 0 or else Mkey_Less (P.T (H).M, P.T (I).M))
         then
            H := I;
         end if;
      end loop;
      return H;
   end Highest_Term;

   --  The term of P of monomial M whose coefficient is not zero; 0 if
   --  none.
   function Term_Of (P : CP.Poly; M : CP.Monomial) return Natural
   with Post => Term_Of'Result <= P.N
   is
   begin
      for I in 1 .. P.N loop
         if P.T (I).M = M and then P.T (I).C /= CP.Zero then
            return I;
         end if;
      end loop;
      return 0;
   end Term_Of;

   --  The constant c with which P is c times A (ADR 0095, the check):
   --  P and A unfolded together, the highest declared variable of
   --  either first, until A's highest monomial is a monomial of P; c is
   --  the ratio of the two coefficients. Soundness does not depend on
   --  it: a wrong c only makes the claim refuse.
   procedure Assertion_Constant
     (E  : in out Engine;
      Cx : Context;
      P  : Value;
      A  : Value;
      C  : out CP.Element)
   with
     Pre  => Buffers_Ok (E) and then Context_Ok (Cx)
             and then CV.Valid (P) and then CV.Valid (A),
     Post => Buffers_Ok (E)
             and then E.NB = E.NB'Old and then E.NA = E.NA'Old
             and then (E.St = E.St'Old or else E.St /= Running)
   is
      Ha, Tp   : Natural;
      Hp, Hq   : Natural;
      U        : Natural;
      Inv      : CP.Element;
      Ok, Deep : Boolean;
   begin
      C := CP.Zero;
      if CV.Max_Value_Terms > CP.Max_Terms then
         E.St := Claim_Too_Large;
         return;
      end if;
      CV.To_Poly (P, E.PA.all);
      CV.To_Poly (A, E.AA.all);
      for Round in 0 .. CU.Max_Substitutions loop
         pragma Loop_Invariant
           (Buffers_Ok (E)
            and then CP.Valid (E.PA.all) and then CP.Valid (E.AA.all)
            and then E.NB = E.NB'Loop_Entry
            and then E.NA = E.NA'Loop_Entry);
         Ha := Highest_Term (E.AA.all);
         if Ha = 0 then
            E.St := Claim_Mismatch;
            return;
         end if;
         Tp := Term_Of (E.PA.all, E.AA.T (Ha).M);
         if Tp /= 0 then
            CK.SA.F.Checked_Inv (E.AA.T (Ha).C, Inv, Ok);
            if not Ok then
               E.St := Claim_Mismatch;
               return;
            end if;
            C := CP."*" (E.PA.T (Tp).C, Inv);
            return;
         end if;
         CU.Highest (E.PA.all, Hp);
         CU.Highest (E.AA.all, Hq);
         U := Natural'Max (Hp, Hq);
         if Round = CU.Max_Substitutions or else not Declared (Cx, U) then
            E.St := Claim_Mismatch;
            return;
         end if;
         CU.Substitute_All
           (E.PA.all, E.Work.all, E.Keys.all, U,
            CU.Form_Of (Cx.Pool.all, Cx.Start.all, Cx.First, U), Ok, Deep);
         if not Ok then
            E.St := Overflow (Deep);
            return;
         end if;
         CU.Substitute_All
           (E.AA.all, E.Work.all, E.Keys.all, U,
            CU.Form_Of (Cx.Pool.all, Cx.Start.all, Cx.First, U), Ok, Deep);
         if not Ok then
            E.St := Overflow (Deep);
            return;
         end if;
      end loop;
   end Assertion_Constant;

   -------------
   -- Assert0 --
   -------------

   procedure Assert0
     (E  : in out Engine;
      Cx : Context;
      K  : CC.Certificate;
      X  : Value)
   is
      I        : Natural;
      MA, MB   : Value;
      A, CA, D : Value;
      C        : CP.Element;
      Ok, Deep : Boolean;
   begin
      if E.St /= Running then
         return;
      end if;
      if X.N = 0 then
         Last_Assert.Zero := True;
         return;
      end if;
      if CV.Is_Const (X) then
         --  A constant other than zero is no assertion's multiple.
         E.St := Claim_Mismatch;
         return;
      end if;
      if E.NA = K.NA then
         E.St := Bindings_Short;
         return;
      end if;
      E.NA := E.NA + 1;
      I := Find_Assert (Cx, K.Asserts (E.NA));
      if I = 0 then
         E.St := Not_An_Assertion;
         return;
      end if;
      --  A: the product of the two meanings the term reads.
      Meaning_Value (Cx.Asserts (I).A, MA, Ok);
      if Ok then
         Meaning_Value (Cx.Asserts (I).B, MB, Ok);
      else
         MB := CV.Zero_Value;
      end if;
      if not Ok then
         E.St := Claim_Too_Large;
         return;
      end if;
      CV.Mul (MA, MB, A, Ok, Deep);
      if not Ok then
         E.St := Overflow (Deep);
         return;
      end if;
      Assertion_Constant (E, Cx, X, A, C);
      if E.St /= Running then
         return;
      end if;
      --  The claim: X - c A.
      CV.Scale (CK.SA.Neg (C), A, CA, Ok);
      if Ok then
         CV.Add (X, CA, D, Ok);
      else
         D := CV.Zero_Value;
      end if;
      if not Ok then
         E.St := Claim_Too_Large;
         return;
      end if;
      Close (E, Cx, D);
      Run.NA := E.NA;
      Run.Asserts (E.NA) :=
        (X => X, I => I, C => C, MA => MA, MB => MB, A => A, CA => CA,
         D => D);
      Last_Assert := (Zero => False, Ar => Run.Asserts (E.NA));
   end Assert0;

end Catalogue_Engine;
