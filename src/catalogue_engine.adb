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
     Post => Buffers_Ok (E)
             and then E.NB = E.NB'Old and then E.NA = E.NA'Old
   is
      U : CU.Unfold_Status;
   begin
      if CV.Max_Value_Terms > CP.Max_Terms then
         E.St := Claim_Too_Large;
         return;
      end if;
      CV.To_Poly (D, E.Claim.all);
      CU.Unfold (E.Claim.all, E.Work.all, E.Keys.all, Cx.Pool.all,
                 Cx.Start.all, Cx.First, U);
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
      B  : Natural;
      D  : Value;
      Ok : Boolean;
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
         return;
      end if;
      if not Declared (Cx, B) then
         E.St := Bad_Binding;
         return;
      end if;
      --  The claim: the variable minus the value.
      declare
         Neg : Value;
      begin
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
      end;
      Close (E, Cx, D);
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
         return;
      end if;
      if CV.Is_Const (Y) then
         Scale (E, CV.Const_Of (Y), X, R);
         return;
      end if;
      if Points (1) and then not CV.Is_Short (Xo) then
         Point (E, Cx, K, Xo);
      end if;
      if Points (2) and then not CV.Is_Short (Yo) then
         Point (E, Cx, K, Yo);
      end if;
      if E.St /= Running then
         return;
      end if;
      CV.Mul (Xo, Yo, R, Ok, Deep);
      if not Ok then
         E.St := Overflow (Deep);
         R := CV.Zero_Value;
         return;
      end if;
      if Points (3) then
         Point (E, Cx, K, R);
      end if;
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
   with Post => CV.Valid (R)
   is
      Mo : CP.Monomial;
   begin
      R := CV.Zero_Value;
      Ok := True;
      for I in 1 .. M.S.N loop
         pragma Loop_Invariant (CV.Valid (R) and then Ok);
         if M.S.V (I) = 0 then
            Mo := CP.Unit;
         elsif CP.Max_Degree >= 1 then
            Mo := (D => 1, V => [1 => M.S.V (I), others => 0]);
         else
            Ok := False;
            return;
         end if;
         CV.Add_Term (R, Mo, M.C (I), Ok);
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
      if E.St /= Running or else X.N = 0 then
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
   end Assert0;

end Catalogue_Engine;
