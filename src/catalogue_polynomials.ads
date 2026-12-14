--  Catalogue_Polynomials: polynomials over the circuit's variables, in
--  the form the catalogue's check computes with (ADR 0095), generic
--  over the field (ADR 0024).
--
--  A polynomial is a list of terms, each a coefficient times a
--  monomial; a monomial is a list of variables, in nondecreasing order,
--  with repetitions (v * v is the monomial [v, v]). Variable 0, the
--  constant one, never enters a monomial: a factor 0 is dropped, so the
--  constant term is the monomial of degree 0.
--
--  The value of a polynomial at V, Eval, is the sum of its terms in
--  list order, each the coefficient times the product of the values of
--  its variables. Every operation states its result's value in terms of
--  its operands' values: that is all the soundness of the check needs.
--  A list whose coefficients are all zero has the value zero
--  (Lemma_All_Zero), whatever its monomials; whether the operations
--  reach such a list is a matter of the check accepting, not of what an
--  acceptance means.
--
--  Two terms of one monomial are merged by Add_Term, which searches the
--  list, so a polynomial built by Add_Term has distinct monomials and
--  the check's "zero" is the exact one.
--
--  The search compares a 64-bit key of each monomial (Key) before the
--  monomial itself. The key is a function of the monomial, so equal
--  monomials have equal keys: the term found is the one the model Find
--  names. Two different monomials with the same key (a collision) cost
--  one comparison of monomials more, and cannot give a wrong answer.
--
--  The operations on monomials are expression functions, so that the
--  code computes the model's monomial itself. The operations on
--  polynomials are procedures, in place; each is stated against a ghost
--  model (Add_M, Sub_M) with Same_Poly: the same monomials and, term by
--  term, coefficients equal by Same, the field's logical equality (the
--  predefined "=" on elements is opaque to the provers).
--
--  Documentation: docs/guide/10-certified-circuits.md, the section on
--  the catalogue. Decision: ADR 0095.
--
--  Proof status (per instance): Gold. Each operation against Eval;
--  Silver on the bounds (a result that would exceed Max_Terms or
--  Max_Degree is refused by Ok = False, the operand unchanged).
--
--  Trusted: Same as the equality of the field (register row T6), through
--  which the run-time test of a coefficient against Zero enters (the
--  formal Lemma_Same); the
--  contracts at Proof_Only, never compiled (T8).
--
--  Constant-time discipline (ADR 0006): NOT APPLICABLE, the circuits
--  and their certificates are public data (ADR 0037; register row S4).

pragma SPARK_Mode (On);

with Interfaces;
with Proof_Levels;
with Sumcheck_Algebra;

generic
   with package SA is new Sumcheck_Algebra (<>);
   Max_Degree : Positive;
   Max_Terms  : Positive;
   --  X = Y gives Same (X, Y), by the actual's contract: the run-time
   --  test of a coefficient against Zero enters the proof through it.
   --  The formal carries no contract; GNATprove proves the instances,
   --  where it is its actual (Field_GF2_128.Laws.Lemma_Same), as for
   --  Local_Check.
   with procedure Lemma_Same (X, Y : SA.F.Element) with Ghost => Proof_Only;
package Catalogue_Polynomials is

   subtype Element is SA.Element;
   Zero : Element renames SA.Zero;
   One  : Element renames SA.One;
   use type SA.F.Element;

   function "+" (A, B : Element) return Element renames SA."+";
   function "*" (A, B : Element) return Element renames SA."*";

   -------------------------------------------------------------------
   --  Monomials
   -------------------------------------------------------------------

   subtype Degree is Natural range 0 .. Max_Degree;
   subtype Var_Index is Positive range 1 .. Max_Degree;
   type Var_Array is array (Var_Index) of Natural;

   --  Variables 1 .. D in nondecreasing order, none of them 0, the rest
   --  0: so two monomials of the same variables are equal records.
   type Monomial is record
      D : Degree;
      V : Var_Array;
   end record;

   function Valid (M : Monomial) return Boolean is
     ((for all I in 1 .. M.D => M.V (I) /= 0)
      and then (for all I in 1 .. M.D - 1 => M.V (I) <= M.V (I + 1))
      and then (for all I in M.D + 1 .. Max_Degree => M.V (I) = 0))
   with Global => null;

   Unit : constant Monomial := (D => 0, V => [others => 0]);

   --  The value of variable X in V, Zero beyond it.
   function V_At (V : SA.Element_Array; X : Natural) return Element is
     (if X in V'Range then V (X) else Zero)
   with Ghost => Proof_Only, Global => null;

   --  The product of the values of the first I variables of M.
   function Eval_Mono
     (M : Monomial; V : SA.Element_Array; I : Natural) return Element
   is (if I = 0 then One
       else Eval_Mono (M, V, I - 1)
            * V_At (V, M.V (Integer'Min (I, Max_Degree))))
   with Ghost => Proof_Only, Global => null,
        Pre  => I <= Max_Degree,
        Subprogram_Variant => (Decreases => I);

   function Value (M : Monomial; V : SA.Element_Array) return Element is
     (Eval_Mono (M, V, M.D))
   with Ghost => Proof_Only, Global => null;

   --  The place of X among the first I variables of M: the first not
   --  below X, or one past them.
   function Pos (M : Monomial; X : Natural; I : Natural) return Positive
   is (if I = 0 then 1
       else
         (declare
            Q : constant Positive := Pos (M, X, I - 1);
          begin
            (if Q < I then Q
             elsif M.V (Integer'Min (I, Max_Degree)) < X then I + 1
             else I)))
   with Global => null,
        Pre  => I <= Max_Degree,
        Post => Pos'Result <= I + 1
                and then (for all J in 1 .. Pos'Result - 1 => M.V (J) < X)
                and then (if Pos'Result <= I
                          then X <= M.V (Pos'Result)),
        Subprogram_Variant => (Decreases => I);

   --  M * X: X at its place.
   function Ins_M (M : Monomial; X : Natural) return Monomial is
     (declare
        Q : constant Positive := Pos (M, X, M.D);
      begin
        Monomial'
          (D => M.D + 1,
           V => [for I in Var_Index =>
                   (if I < Q then M.V (I)
                    elsif I = Q then X
                    elsif I <= M.D + 1 then M.V (I - 1)
                    else 0)]))
   with Global => null,
        Pre  => M.D < Max_Degree,
        Post => Ins_M'Result.D = M.D + 1
                and then (if Valid (M) and then X /= 0
                          then Valid (Ins_M'Result));

   --  The first occurrence of X among the first I variables of M, 0 if
   --  none.
   function Find_V (M : Monomial; X : Natural; I : Natural) return Natural
   is (if I = 0 then 0
       else
         (declare
            Q : constant Natural := Find_V (M, X, I - 1);
          begin
            (if Q /= 0 then Q
             elsif M.V (Integer'Min (I, Max_Degree)) = X then I
             else 0)))
   with Global => null,
        Pre  => I <= Max_Degree,
        Post => Find_V'Result <= I
                and then (if Find_V'Result /= 0
                          then M.V (Find_V'Result) = X)
                and then (for all J in 1 .. (if Find_V'Result = 0 then I
                                             else Find_V'Result - 1) =>
                            M.V (J) /= X),
        Subprogram_Variant => (Decreases => I);

   --  M with the first occurrence of X taken out.
   function Rem_M (M : Monomial; X : Natural) return Monomial is
     (declare
        Q : constant Positive := Find_V (M, X, M.D);
      begin
        Monomial'
          (D => M.D - 1,
           V => [for I in Var_Index =>
                   (if I < Q then M.V (I)
                    elsif I <= M.D - 1 then M.V (I + 1)
                    else 0)]))
   with Global => null,
        Pre  => Find_V (M, X, M.D) /= 0,
        Post => Rem_M'Result.D = M.D - 1
                and then (if Valid (M) then Valid (Rem_M'Result));

   --  M * v_A * v_B, a factor 0 (the constant one) dropped.
   function Times_Fits (M : Monomial; A, B : Natural) return Boolean is
     (M.D + (if A = 0 then 0 else 1) + (if B = 0 then 0 else 1)
      <= Max_Degree)
   with Global => null;

   function Times_M (M : Monomial; A, B : Natural) return Monomial is
     (if A = 0 and then B = 0 then M
      elsif A = 0 then Ins_M (M, B)
      elsif B = 0 then Ins_M (M, A)
      else Ins_M (Ins_M (M, A), B))
   with Global => null,
        Pre  => Times_Fits (M, A, B),
        Post => (if Valid (M) then Valid (Times_M'Result));

   --  The values of the monomial operations, where the constant is one.
   procedure Lemma_Ins
     (M : Monomial; X : Natural; V : SA.Element_Array)
   with Ghost => Proof_Only, Global => null,
        Pre  => M.D < Max_Degree,
        Post => SA.Same (Value (Ins_M (M, X), V), Value (M, V) * V_At (V, X));

   procedure Lemma_Rem
     (M : Monomial; X : Natural; V : SA.Element_Array)
   with Ghost => Proof_Only, Global => null,
        Pre  => Find_V (M, X, M.D) /= 0,
        Post => SA.Same (Value (M, V), Value (Rem_M (M, X), V) * V_At (V, X));

   procedure Lemma_Times
     (M : Monomial; A, B : Natural; V : SA.Element_Array)
   with Ghost => Proof_Only, Global => null,
        Pre  => Times_Fits (M, A, B) and then SA.Same (V_At (V, 0), One),
        Post => SA.Same (Value (Times_M (M, A, B), V),
                         Value (M, V) * (V_At (V, A) * V_At (V, B)));

   --  Equal monomials have the same first occurrence of X.
   procedure Lemma_Find_V_Eq (M1, M2 : Monomial; X : Natural)
   with Ghost => Proof_Only, Global => null,
        Pre  => M1 = M2,
        Post => Find_V (M1, X, M1.D) = Find_V (M2, X, M2.D);

   --  Equal monomials, the same insertion.
   procedure Lemma_Ins_Cong (M1, M2 : Monomial; X : Natural)
   with Ghost => Proof_Only, Global => null,
        Pre  => M1 = M2 and then M1.D < Max_Degree,
        Post => Ins_M (M1, X) = Ins_M (M2, X);

   --  Equal monomials have equal values.
   procedure Lemma_Value_Cong (M1, M2 : Monomial; V : SA.Element_Array)
   with Ghost => Proof_Only, Global => null,
        Pre  => M1 = M2,
        Post => SA.Same (Value (M1, V), Value (M2, V));

   -------------------------------------------------------------------
   --  Polynomials
   -------------------------------------------------------------------

   type Term is record
      M : Monomial;
      C : Element;
   end record;

   subtype Term_Count is Natural range 0 .. Max_Terms;
   subtype Term_Index is Positive range 1 .. Max_Terms;
   type Term_Array is array (Term_Index) of Term;

   type Poly is record
      N : Term_Count;
      T : Term_Array;
   end record;

   function Valid (P : Poly) return Boolean is
     (for all I in 1 .. P.N => Valid (P.T (I).M))
   with Global => null;

   --  The sum of the first I terms of P.
   function Eval_Poly
     (P : Poly; V : SA.Element_Array; I : Natural) return Element
   is (if I = 0 then Zero
       else Eval_Poly (P, V, I - 1)
            + P.T (Integer'Min (I, Max_Terms)).C
              * Value (P.T (Integer'Min (I, Max_Terms)).M, V))
   with Ghost => Proof_Only, Global => null,
        Pre  => I <= Max_Terms,
        Subprogram_Variant => (Decreases => I);

   function Eval (P : Poly; V : SA.Element_Array) return Element is
     (Eval_Poly (P, V, P.N))
   with Ghost => Proof_Only, Global => null;

   --  Every coefficient is zero.
   function All_Zero (P : Poly) return Boolean is
     (for all I in 1 .. P.N => P.T (I).C = Zero)
   with Global => null;

   Empty : constant Poly :=
     (N => 0, T => [others => (M => Unit, C => Zero)]);

   --  The same terms: the same monomials, coefficients Same.
   function Same_Poly (A, B : Poly) return Boolean is
     (A.N = B.N
      and then (for all I in 1 .. A.N =>
                  A.T (I).M = B.T (I).M
                  and then SA.Same (A.T (I).C, B.T (I).C)))
   with Ghost => Proof_Only, Global => null;

   --  The first term of P among the first I of monomial M, 0 if none.
   function Find (P : Poly; M : Monomial; I : Natural) return Natural
   is (if I = 0 then 0
       else
         (declare
            Q : constant Natural := Find (P, M, I - 1);
          begin
            (if Q /= 0 then Q
             elsif P.T (Integer'Min (I, Max_Terms)).M = M then I
             else 0)))
   with Ghost => Proof_Only, Global => null,
        Pre  => I <= Max_Terms,
        Post => Find'Result <= I
                and then (if Find'Result /= 0
                          then P.T (Find'Result).M = M)
                and then (for all J in 1 .. (if Find'Result = 0 then I
                                             else Find'Result - 1) =>
                            P.T (J).M /= M),
        Subprogram_Variant => (Decreases => I);

   --  Adding C * M fits: P has a term of M, or room for one.
   function Add_Fits (P : Poly; M : Monomial) return Boolean is
     (Find (P, M, P.N) /= 0 or else P.N < Max_Terms)
   with Ghost => Proof_Only, Global => null;

   --  P with C * M added, as Add_Term computes it.
   function Add_M (P : Poly; M : Monomial; C : Element) return Poly is
     (if Find (P, M, P.N) /= 0 then
        (P with delta
           T => (P.T with delta
                   Find (P, M, P.N) =>
                     (M => M, C => P.T (Find (P, M, P.N)).C + C)))
      elsif P.N < Max_Terms then
        (N => P.N + 1, T => (P.T with delta P.N + 1 => (M => M, C => C)))
      else P)
   with Ghost => Proof_Only, Global => null;

   --  A list of zero coefficients has the value zero.
   procedure Lemma_All_Zero (P : Poly; V : SA.Element_Array)
   with Ghost => Proof_Only, Global => null,
        Pre  => All_Zero (P),
        Post => SA.Same (Eval (P, V), Zero);

   --  The first K terms the same: the same partial sums.
   procedure Lemma_Prefix (A, B : Poly; K : Natural; V : SA.Element_Array)
   with Ghost => Proof_Only, Global => null,
        Pre  => K <= Max_Terms
                and then (for all J in 1 .. K =>
                            A.T (J).M = B.T (J).M
                            and then SA.Same (A.T (J).C, B.T (J).C)),
        Post => SA.Same (Eval_Poly (A, V, K), Eval_Poly (B, V, K));

   --  X = Y gives Same (X, Y): the formal Lemma_Same, for the units
   --  generic over this one (Catalogue_Values).
   procedure Lemma_Eq_Same (X, Y : Element)
   with Ghost => Proof_Only, Global => null,
        Pre  => X = Y,
        Post => SA.Same (X, Y);

   --  The same terms have the same value.
   procedure Lemma_Eval_Cong (A, B : Poly; V : SA.Element_Array)
   with Ghost => Proof_Only, Global => null,
        Pre  => Same_Poly (A, B),
        Post => SA.Same (Eval (A, V), Eval (B, V));

   procedure Lemma_Same_Sym (A, B : Poly)
   with Ghost => Proof_Only, Global => null,
        Pre  => Same_Poly (A, B),
        Post => Same_Poly (A => B, B => A);

   procedure Lemma_Same_Trans (A, B, C : Poly)
   with Ghost => Proof_Only, Global => null,
        Pre  => Same_Poly (A, B) and then Same_Poly (B, C),
        Post => Same_Poly (A, C);

   --  The value of Add_M.
   procedure Lemma_Add_M
     (P : Poly; M : Monomial; C : Element; V : SA.Element_Array)
   with Ghost => Proof_Only, Global => null,
        Pre  => Add_Fits (P, M),
        Post => SA.Same (Eval (Add_M (P, M, C), V),
                         Eval (P, V) + C * Value (M, V));

   --  Add_M of the same terms.
   procedure Lemma_Add_M_Cong (A, B : Poly; M : Monomial; C : Element)
   with Ghost => Proof_Only, Global => null,
        Pre  => Same_Poly (A, B),
        Post => Add_Fits (A, M) = Add_Fits (B, M)
                and then (if Add_Fits (A, M)
                          then Same_Poly (Add_M (A, M, C), Add_M (B, M, C)));

   --  The key of a monomial, compared before the monomial (see the
   --  header): a function of its degree and variables. Key_M is its
   --  model, the first I variables folded in after the degree.
   Key_Prime : constant Interfaces.Unsigned_64 := 16#0000_0100_0000_01B3#;

   function Key_M (M : Monomial; I : Natural) return Interfaces.Unsigned_64
   is (if I = 0 then Interfaces.Unsigned_64 (M.D)
       else Interfaces."*"
              (Interfaces."xor"
                 (Key_M (M, I - 1),
                  Interfaces.Unsigned_64 (M.V (Integer'Min (I, Max_Degree)))),
               Key_Prime))
   with Ghost => Proof_Only, Global => null,
        Pre  => I <= Max_Degree,
        Subprogram_Variant => (Decreases => I);

   function Key (M : Monomial) return Interfaces.Unsigned_64
   with Global => null,
        Post   => (Proof_Only => Interfaces."=" (Key'Result,
                                                  Key_M (M, Max_Degree)));

   --  Equal monomials have equal keys.
   procedure Lemma_Key_Cong (A, B : Monomial)
   with Ghost => Proof_Only, Global => null,
        Post => (if A = B then
                   Interfaces."=" (Key_M (A, Max_Degree),
                                   Key_M (B, Max_Degree)));

   --  The keys of P's terms, in a buffer of the caller.
   type Key_Array is array (Term_Index) of Interfaces.Unsigned_64;

   --  Not ghost: Add_Term's precondition, at the default level, names
   --  it, and the test build checks that precondition.
   function Keys_Ok (P : Poly; Ks : Key_Array) return Boolean is
     (for all J in 1 .. P.N => Interfaces."=" (Ks (J), Key (P.T (J).M)))
   with Global => null;

   --  Adds C * M to P: to the term of monomial M if P has one, as a new
   --  last term otherwise. Ok is False, and P unchanged, when P is full
   --  and has no term of monomial M. Ks holds the keys of P's terms.
   procedure Add_Term
     (P  : in out Poly;
      Ks : in out Key_Array;
      M  : Monomial;
      C  : Element;
      Ok : out Boolean)
   with
     Global => null,
     Pre    => Valid (P) and then Valid (M) and then Keys_Ok (P, Ks),
     Post   =>
       (Proof_Only =>
          --  At this level and not Runtime: checking it would visit
          --  every term at each addition.
          Valid (P)
          and then Keys_Ok (P, Ks)
          and then Ok = Add_Fits (P'Old, M)
          and then (if Ok then Same_Poly (P, Add_M (P'Old, M, C))));

   -------------------------------------------------------------------
   --  The form of a declared variable, and substitution
   -------------------------------------------------------------------

   --  One slot of a form: C * v_A * v_B, variable 0 standing for one.
   --  The defaults let a pool of slots be allocated in place, without an
   --  aggregate the compiler builds on the stack first.
   type Slot is record
      A, B : Natural := 0;
      C    : Element := Zero;
   end record;
   type Slot_Array is array (Natural range <>) of Slot;

   --  A form indexed from 1 (an empty form has F'Last = 0).
   function Form_Ok (F : Slot_Array) return Boolean is
     (F'First = 1 and then F'Last >= 0)
   with Global => null;

   --  The value of the first S slots of F.
   function Eval_Form
     (F : Slot_Array; V : SA.Element_Array; S : Natural) return Element
   is (if S = 0 or else F'First /= 1 then Zero
       else Eval_Form (F, V, S - 1)
            + F (Integer'Min (S, F'Last)).C
              * (V_At (V, F (Integer'Min (S, F'Last)).A)
                 * V_At (V, F (Integer'Min (S, F'Last)).B)))
   with Ghost => Proof_Only, Global => null,
        Pre  => S <= F'Last,
        Subprogram_Variant => (Decreases => S);

   --  The state of a substitution: the polynomial so far, and whether
   --  every step fitted.
   type Sub_State is record
      R  : Poly;
      Ok : Boolean;
   end record;

   --  For a term C * Mp * U, the first S slots of F, each adding
   --  (C * c) * Mp * v_A * v_B to R0.
   function Slots_M
     (R0 : Poly; Mp : Monomial; C : Element; F : Slot_Array; S : Natural)
      return Sub_State
   is (if S = 0 or else F'First /= 1 then (R => R0, Ok => True)
       else
         (declare
            St : constant Sub_State := Slots_M (R0, Mp, C, F, S - 1);
            Sl : constant Slot := F (Integer'Min (S, F'Last));
          begin
            (if not St.Ok or else not Times_Fits (Mp, Sl.A, Sl.B)
                or else not Add_Fits (St.R, Times_M (Mp, Sl.A, Sl.B))
             then (R => St.R, Ok => False)
             else (R  => Add_M (St.R, Times_M (Mp, Sl.A, Sl.B), C * Sl.C),
                   Ok => True))))
   with Ghost => Proof_Only, Global => null,
        Annotate => (GNATprove, Hide_Info, "Expression_Function_Body"),
        Pre  => Form_Ok (F) and then S <= F'Last,
        Subprogram_Variant => (Decreases => S);

   --  One step of Slots_M.
   procedure Lemma_Slots_Def
     (R0 : Poly; Mp : Monomial; C : Element; F : Slot_Array; S : Natural)
   with Ghost => Proof_Only, Global => null,
        Pre  => Form_Ok (F) and then S <= F'Last,
        Post =>
          (if S = 0 then
             Slots_M (R0, Mp, C, F, S).Ok
             and then Same_Poly (Slots_M (R0, Mp, C, F, S).R, R0)
           else
             Slots_M (R0, Mp, C, F, S).Ok
             = (Slots_M (R0, Mp, C, F, S - 1).Ok
                and then Times_Fits (Mp, F (S).A, F (S).B)
                and then Add_Fits (Slots_M (R0, Mp, C, F, S - 1).R,
                                   Times_M (Mp, F (S).A, F (S).B)))
             and then
             (if Slots_M (R0, Mp, C, F, S).Ok then
                Same_Poly
                  (Slots_M (R0, Mp, C, F, S).R,
                   Add_M (Slots_M (R0, Mp, C, F, S - 1).R,
                          Times_M (Mp, F (S).A, F (S).B), C * F (S).C))));

   --  The first I terms of P with one occurrence of U replaced by F in
   --  each term that has one. A term whose coefficient is zero is
   --  dropped: its value is zero.
   function Sub_M
     (P : Poly; U : Positive; F : Slot_Array; I : Natural)
      return Sub_State
   is (if I = 0 then (R => Empty, Ok => True)
       else
         (declare
            St : constant Sub_State := Sub_M (P, U, F, I - 1);
            T  : constant Term := P.T (Integer'Min (I, Max_Terms));
          begin
            (if not St.Ok or else T.C = Zero then St
             elsif Find_V (T.M, U, T.M.D) /= 0 then
               Slots_M (St.R, Rem_M (T.M, U), T.C, F, F'Last)
             elsif Add_Fits (St.R, T.M) then
               (R => Add_M (St.R, T.M, T.C), Ok => True)
             else (R => St.R, Ok => False))))
   with Ghost => Proof_Only, Global => null,
        Annotate => (GNATprove, Hide_Info, "Expression_Function_Body"),
        Pre  => Form_Ok (F) and then I <= Max_Terms,
        Subprogram_Variant => (Decreases => I);

   --  One step of Sub_M.
   procedure Lemma_Sub_Def
     (P : Poly; U : Positive; F : Slot_Array; I : Natural)
   with Ghost => Proof_Only, Global => null,
        Pre  => Form_Ok (F) and then I <= Max_Terms,
        Post =>
          (if I = 0 then
             Sub_M (P, U, F, I).Ok
             and then Same_Poly (Sub_M (P, U, F, I).R, Empty)
           elsif P.T (I).C = Zero then
             Sub_M (P, U, F, I).Ok = Sub_M (P, U, F, I - 1).Ok
             and then Same_Poly (Sub_M (P, U, F, I).R,
                                 Sub_M (P, U, F, I - 1).R)
           elsif Find_V (P.T (I).M, U, P.T (I).M.D) /= 0 then
             Sub_M (P, U, F, I).Ok
             = (Sub_M (P, U, F, I - 1).Ok
                and then Slots_M (Sub_M (P, U, F, I - 1).R,
                                  Rem_M (P.T (I).M, U), P.T (I).C, F,
                                  F'Last).Ok)
             and then
             (if Sub_M (P, U, F, I).Ok then
                Same_Poly (Sub_M (P, U, F, I).R,
                           Slots_M (Sub_M (P, U, F, I - 1).R,
                                    Rem_M (P.T (I).M, U), P.T (I).C, F,
                                    F'Last).R))
           else
             Sub_M (P, U, F, I).Ok
             = (Sub_M (P, U, F, I - 1).Ok
                and then Add_Fits (Sub_M (P, U, F, I - 1).R, P.T (I).M))
             and then
             (if Sub_M (P, U, F, I).Ok then
                Same_Poly (Sub_M (P, U, F, I).R,
                           Add_M (Sub_M (P, U, F, I - 1).R, P.T (I).M,
                                  P.T (I).C))));

   --  The value is kept, where the constant is one and U is F's value.
   procedure Lemma_Sub_M
     (P : Poly; U : Positive; F : Slot_Array; V : SA.Element_Array)
   with Ghost => Proof_Only, Global => null,
        Pre  => Form_Ok (F)
                and then SA.Same (V_At (V, 0), One)
                and then SA.Same (V_At (V, U), Eval_Form (F, V, F'Last))
                and then Sub_M (P, U, F, P.N).Ok,
        Post => SA.Same (Eval (Sub_M (P, U, F, P.N).R, V), Eval (P, V));

   --  Same_Poly carries Sub_M across.
   procedure Lemma_Sub_Cong (A, B : Poly; U : Positive; F : Slot_Array)
   with Ghost => Proof_Only, Global => null,
        Pre  => Form_Ok (F) and then Same_Poly (A, B),
        Post => Sub_M (A, U, F, A.N).Ok = Sub_M (B, U, F, B.N).Ok
                and then (if Sub_M (A, U, F, A.N).Ok
                          then Same_Poly (Sub_M (A, U, F, A.N).R,
                                          Sub_M (B, U, F, B.N).R));

   --  One occurrence of U taken out of every term of P that has one and
   --  a coefficient not zero, and replaced by the slots of F; the terms
   --  of coefficient zero dropped. Res is a buffer of the caller: only
   --  its first Res.N terms are written, so a substitution costs its
   --  terms, not the buffer. Ok is False when a step does not fit
   --  (Max_Terms or Max_Degree); Deep then says it was the degree. Ks is
   --  a buffer of the caller for the keys of Res's terms.
   procedure Substitute_Once
     (P    : Poly;
      U    : Positive;
      F    : Slot_Array;
      Res  : in out Poly;
      Ks   : in out Key_Array;
      Ok   : out Boolean;
      Deep : out Boolean)
   with
     Global => null,
     Pre    => Valid (P) and then Form_Ok (F),
     Post   =>
       (Proof_Only =>
          Valid (Res)
          and then Ok = Sub_M (P, U, F, P.N).Ok
          and then (if Ok then Same_Poly (Res, Sub_M (P, U, F, P.N).R)));

end Catalogue_Polynomials;
