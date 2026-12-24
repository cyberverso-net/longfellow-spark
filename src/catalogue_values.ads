--  The values of the catalogue's templates (ADR 0095): small
--  polynomials over the circuit's variables, the template's arithmetic
--  on them, and their copy into a claim of the large instance.
--
--  A template value is a polynomial in normal form: its terms have
--  distinct monomials and coefficients not zero, so that a value is
--  zero exactly when it has no term, and whether it is a constant or a
--  short linear form is read from its monomials, as the rule of the
--  binding points asks. The monomials are those of the large instance
--  CP, so a value is copied into a claim term by term. For the four
--  clauses of ADR 0095 a value of the registered hash circuit has at
--  most 45 terms of degree 3; the MAC's sum has 128, and the claim of
--  its point 129 (ADR 0099). Max_Value_Terms is the capacity, and a
--  value beyond it is refused (Ok False).
--
--  Proof status: free of run-time errors (Silver). The functional
--  contracts that the witness reads come with it (ADR 0095, the
--  witness).

pragma SPARK_Mode (On);

with Proof_Levels;
with Catalogue_Polynomials;

generic
   with package CP is new Catalogue_Polynomials (<>);
   Max_Value_Terms : Positive;
   --  The short linear forms: at most Max_Form variables of degree 1.
   Max_Form : Positive;
package Catalogue_Values is

   use CP;
   use type CP.SA.F.Element;

   subtype Value_Count is Natural range 0 .. Max_Value_Terms;
   subtype Value_Index is Positive range 1 .. Max_Value_Terms;
   type Value_Terms is array (Value_Index) of Term;

   type Value is record
      N : Value_Count;
      T : Value_Terms;
   end record;

   --  Valid monomials, coefficients not zero, distinct monomials.
   function Valid (A : Value) return Boolean is
     ((for all I in 1 .. A.N =>
         Valid (A.T (I).M) and then A.T (I).C /= Zero)
      and then
      (for all I in 1 .. A.N =>
         (for all J in 1 .. A.N => (if I /= J then A.T (I).M /= A.T (J).M))))
   with Global => null;

   Zero_Value : constant Value :=
     (N => 0, T => [others => (M => Unit, C => Zero)]);

   --  The constant C.
   function Const (C : Element) return Value is
     (if C = Zero then Zero_Value
      else (N => 1, T => [1 => (M => Unit, C => C),
                          others => (M => Unit, C => Zero)]))
   with Global => null,
        Post => Valid (Const'Result);

   --  The variable X; variable 0 is the constant one.
   function Var (X : Natural) return Value is
     (if X = 0 then Const (One)
      else (N => 1,
            T => [1 => (M => (D => 1,
                              V => [1 => X, others => 0]),
                        C => One),
                  others => (M => Unit, C => Zero)]))
   with Global => null,
        Post => Valid (Var'Result);

   --  Every monomial is the unit: the value is a constant, zero
   --  included. A product by a constant is a scaling.
   function Is_Const (A : Value) return Boolean is
     (for all I in 1 .. A.N => A.T (I).M.D = 0)
   with Global => null;

   --  The constant of a value that is one: its unit term's coefficient.
   function Const_Of (A : Value) return Element is
     (if A.N = 0 then Zero else A.T (1).C)
   with Global => null;

   --  At most Max_Form variables, each of degree 1, besides a constant.
   function Count_Linear (A : Value; I : Natural) return Natural is
     (if I = 0 then 0
      else Count_Linear (A, I - 1)
           + (if A.T (Integer'Min (I, Max_Value_Terms)).M.D = 1 then 1
              else 0))
   with Global => null,
        Pre  => I <= Max_Value_Terms,
        Post => Count_Linear'Result <= I,
        Subprogram_Variant => (Decreases => I);

   function Is_Short (A : Value) return Boolean is
     ((for all I in 1 .. A.N => A.T (I).M.D <= 1)
      and then Count_Linear (A, A.N) <= Max_Form)
   with Global => null;

   --  The value is the variable X alone, with coefficient one.
   function Is_Var (A : Value; X : Natural) return Boolean is
     (A.N = 1 and then A.T (1).M.D = 1 and then A.T (1).M.V (1) = X
      and then A.T (1).C = One)
   with Global => null;

   -------------------------------------------------------------------
   --  The model (ADR 0095, the witness): a value as a polynomial of
   --  CP, and each operation as a ghost function, with the lemma that
   --  gives its value. Proof only. Max_Value_Terms <= Max_Terms, as
   --  Close requires at run time, is the premise of every part.
   -------------------------------------------------------------------

   Blank : constant Term := (M => Unit, C => Zero);

   --  The premise of the model, for the units that see the instance.
   function Model_Fits return Boolean is (Max_Value_Terms <= Max_Terms)
   with Global => null;

   --  The polynomial of A: its terms, then blanks.
   function To_P (A : Value) return Poly is
     (N => A.N,
      T => [for I in Term_Index =>
              (if I <= A.N then A.T (I) else Blank)])
   with Ghost => Proof_Only, Global => null,
        Pre => Max_Value_Terms <= Max_Terms;

   --  The value of A at V.
   function EvalV (A : Value; V : SA.Element_Array) return Element is
     (Eval (To_P (A), V))
   with Ghost => Proof_Only, Global => null,
        Pre => Max_Value_Terms <= Max_Terms;

   --  The same terms: the same monomials, coefficients Same.
   function Same_Value (A, B : Value) return Boolean is
     (A.N = B.N
      and then (for all I in 1 .. A.N =>
                  A.T (I).M = B.T (I).M
                  and then SA.Same (A.T (I).C, B.T (I).C)))
   with Ghost => Proof_Only, Global => null;

   procedure Lemma_EvalV_Cong (A, B : Value; V : SA.Element_Array)
   with Ghost => Proof_Only, Global => null,
        Pre  => Max_Value_Terms <= Max_Terms and then Same_Value (A, B),
        Post => SA.Same (EvalV (A, V), EvalV (B, V));

   --  The first term of A with monomial M, 0 if none.
   function Fnd (A : Value; M : Monomial) return Natural is
     (Find (To_P (A), M, A.N))
   with Ghost => Proof_Only, Global => null,
        Pre  => Max_Value_Terms <= Max_Terms,
        Post => Fnd'Result <= A.N;

   --  Add_Term succeeds: nothing to add, a term of M, or room.
   function AddT_Fits (A : Value; M : Monomial; C : Element) return Boolean
   is (C = Zero or else Fnd (A, M) /= 0 or else A.N < Max_Value_Terms)
   with Ghost => Proof_Only, Global => null,
        Pre => Max_Value_Terms <= Max_Terms;

   --  A + C * M as Add_Term computes it.
   function AddT_M (A : Value; M : Monomial; C : Element) return Value is
     (if C = Zero then A
      elsif Fnd (A, M) = 0 then
        (if A.N < Max_Value_Terms then
           (N => A.N + 1, T => (A.T with delta A.N + 1 => (M => M, C => C)))
         else A)
      elsif CP."+" (A.T (Fnd (A, M)).C, C) = Zero then
        (N => A.N - 1,
         T => ((A.T with delta Fnd (A, M) => A.T (A.N))
                 with delta A.N => Blank))
      else
        (N => A.N,
         T => (A.T with delta Fnd (A, M) =>
                 (M => M, C => CP."+" (A.T (Fnd (A, M)).C, C)))))
   with Ghost => Proof_Only, Global => null,
        Pre => Max_Value_Terms <= Max_Terms;

   procedure Lemma_AddT
     (A : Value; M : Monomial; C : Element; V : SA.Element_Array)
   with Ghost => Proof_Only, Global => null,
        Pre  => Max_Value_Terms <= Max_Terms
                and then AddT_Fits (A, M, C),
        Post => SA.Same (EvalV (AddT_M (A, M, C), V),
                         CP."+" (EvalV (A, V), CP."*" (C, CP.Value (M, V))));

   --  AddT_M under Same_Value, and the same monomial.
   procedure Lemma_AddT_Cong (A, B : Value; Ma, Mb : Monomial; C : Element)
   with Ghost => Proof_Only, Global => null,
        Pre  => Max_Value_Terms <= Max_Terms
                and then Same_Value (A, B) and then Ma = Mb,
        Post => AddT_Fits (A, Ma, C) = AddT_Fits (B, Mb, C)
                and then Same_Value (AddT_M (A, Ma, C), AddT_M (B, Mb, C));

   procedure Lemma_Same_Value_Trans (A, B, C : Value)
   with Ghost => Proof_Only, Global => null,
        Pre  => Same_Value (A, B) and then Same_Value (B, C),
        Post => Same_Value (A, C);

   --  The value of the first I terms of A.
   function EvalV_To (A : Value; V : SA.Element_Array; I : Natural)
     return Element
   is (Eval_Poly (To_P (A), V, I))
   with Ghost => Proof_Only, Global => null,
        Pre => Max_Value_Terms <= Max_Terms and then I <= Max_Value_Terms;

   --  A plus the first I terms of B, one Add_Term at a time, as Add
   --  computes it; Add_Fits says that each step succeeds.
   function AddF (A, B : Value; I : Natural) return Value is
     (if I = 0 then A
      else AddT_M (AddF (A, B, I - 1), B.T (I).M, B.T (I).C))
   with Ghost => Proof_Only, Global => null,
        Pre => Max_Value_Terms <= Max_Terms and then I <= Max_Value_Terms,
        Subprogram_Variant => (Decreases => I);

   function AddF_Fits (A, B : Value; I : Natural) return Boolean is
     (I = 0
      or else (AddF_Fits (A, B, I - 1)
               and then AddT_Fits (AddF (A, B, I - 1), B.T (I).M,
                                   B.T (I).C)))
   with Ghost => Proof_Only, Global => null,
        Pre => Max_Value_Terms <= Max_Terms and then I <= Max_Value_Terms,
        Subprogram_Variant => (Decreases => I);

   --  R is A + B as Add computes it.
   function Is_Sum (R, A, B : Value) return Boolean is
     (AddF_Fits (A, B, B.N) and then Same_Value (R, AddF (A, B, B.N)))
   with Ghost => Proof_Only, Global => null,
        Pre => Max_Value_Terms <= Max_Terms;

   procedure Lemma_Sum (R, A, B : Value; V : SA.Element_Array)
   with Ghost => Proof_Only, Global => null,
        Pre  => Max_Value_Terms <= Max_Terms and then Is_Sum (R, A, B),
        Post => SA.Same (EvalV (R, V), CP."+" (EvalV (A, V), EvalV (B, V)));

   --  K times the first I terms of A, as Scale computes it.
   function ScaleF (K : Element; A : Value; I : Natural) return Value is
     (if I = 0 then Zero_Value
      else AddT_M (ScaleF (K, A, I - 1), A.T (I).M,
                   CP."*" (K, A.T (I).C)))
   with Ghost => Proof_Only, Global => null,
        Pre => Max_Value_Terms <= Max_Terms and then I <= Max_Value_Terms,
        Subprogram_Variant => (Decreases => I);

   function ScaleF_Fits (K : Element; A : Value; I : Natural) return Boolean
   is (I = 0
       or else (ScaleF_Fits (K, A, I - 1)
                and then AddT_Fits (ScaleF (K, A, I - 1), A.T (I).M,
                                    CP."*" (K, A.T (I).C))))
   with Ghost => Proof_Only, Global => null,
        Pre => Max_Value_Terms <= Max_Terms and then I <= Max_Value_Terms,
        Subprogram_Variant => (Decreases => I);

   --  R is K * A as Scale computes it.
   function Is_Scaled (R : Value; K : Element; A : Value) return Boolean is
     (ScaleF_Fits (K, A, A.N) and then Same_Value (R, ScaleF (K, A, A.N)))
   with Ghost => Proof_Only, Global => null,
        Pre => Max_Value_Terms <= Max_Terms;

   procedure Lemma_Scaled
     (R : Value; K : Element; A : Value; V : SA.Element_Array)
   with Ghost => Proof_Only, Global => null,
        Pre  => Max_Value_Terms <= Max_Terms and then Is_Scaled (R, K, A),
        Post => SA.Same (EvalV (R, V), CP."*" (K, EvalV (A, V)));

   --  A times the first I variables of B, inserted one at a time, as
   --  Mul_Mono computes it.
   function MonoF (A, B : Monomial; I : Natural) return Monomial is
     (if I = 0 then A else Ins_M (MonoF (A, B, I - 1), B.V (I)))
   with Ghost => Proof_Only, Global => null,
        Pre  => I <= B.D and then A.D + B.D <= Max_Degree,
        Post => MonoF'Result.D = A.D + I,
        Subprogram_Variant => (Decreases => I);

   procedure Lemma_MonoF (A, B : Monomial; V : SA.Element_Array)
   with Ghost => Proof_Only, Global => null,
        Pre  => A.D + B.D <= Max_Degree,
        Post => SA.Same (CP.Value (MonoF (A, B, B.D), V),
                         CP."*" (CP.Value (A, V), CP.Value (B, V)));

   --  The product of the monomials of term I of A and term J of B.
   function Deg_Fits (A, B : Value; I, J : Positive) return Boolean is
     (A.T (I).M.D + B.T (J).M.D <= Max_Degree)
   with Ghost => Proof_Only, Global => null,
        Pre => I <= Max_Value_Terms and then J <= Max_Value_Terms;

   function ProdM (A, B : Value; I, J : Positive) return Monomial is
     (if Deg_Fits (A, B, I, J)
      then MonoF (A.T (I).M, B.T (J).M, B.T (J).M.D)
      else Unit)
   with Ghost => Proof_Only, Global => null,
        Pre => I <= Max_Value_Terms and then J <= Max_Value_Terms;

   --  S plus term I of A times the first J terms of B, as Mul computes
   --  it.
   function RowF (A, B : Value; I : Positive; S : Value; J : Natural)
     return Value
   is (if J = 0 then S
       else AddT_M (RowF (A, B, I, S, J - 1), ProdM (A, B, I, J),
                    CP."*" (A.T (I).C, B.T (J).C)))
   with Ghost => Proof_Only, Global => null,
        Pre => Max_Value_Terms <= Max_Terms and then I <= Max_Value_Terms
               and then J <= Max_Value_Terms,
        Subprogram_Variant => (Decreases => J);

   function RowF_Fits (A, B : Value; I : Positive; S : Value; J : Natural)
     return Boolean
   is (J = 0
       or else (RowF_Fits (A, B, I, S, J - 1)
                and then Deg_Fits (A, B, I, J)
                and then AddT_Fits (RowF (A, B, I, S, J - 1),
                                    ProdM (A, B, I, J),
                                    CP."*" (A.T (I).C, B.T (J).C))))
   with Ghost => Proof_Only, Global => null,
        Pre => Max_Value_Terms <= Max_Terms and then I <= Max_Value_Terms
               and then J <= Max_Value_Terms,
        Subprogram_Variant => (Decreases => J);

   --  The first I terms of A times B.
   function MulF (A, B : Value; I : Natural) return Value is
     (if I = 0 then Zero_Value
      else RowF (A, B, I, MulF (A, B, I - 1), B.N))
   with Ghost => Proof_Only, Global => null,
        Pre => Max_Value_Terms <= Max_Terms and then I <= Max_Value_Terms,
        Subprogram_Variant => (Decreases => I);

   function MulF_Fits (A, B : Value; I : Natural) return Boolean is
     (I = 0
      or else (MulF_Fits (A, B, I - 1)
               and then RowF_Fits (A, B, I, MulF (A, B, I - 1), B.N)))
   with Ghost => Proof_Only, Global => null,
        Pre => Max_Value_Terms <= Max_Terms and then I <= Max_Value_Terms,
        Subprogram_Variant => (Decreases => I);

   --  R is A * B as Mul computes it.
   function Is_Product (R, A, B : Value) return Boolean is
     (MulF_Fits (A, B, A.N) and then Same_Value (R, MulF (A, B, A.N)))
   with Ghost => Proof_Only, Global => null,
        Pre => Max_Value_Terms <= Max_Terms;

   procedure Lemma_Product (R, A, B : Value; V : SA.Element_Array)
   with Ghost => Proof_Only, Global => null,
        Pre  => Max_Value_Terms <= Max_Terms and then Is_Product (R, A, B),
        Post => SA.Same (EvalV (R, V), CP."*" (EvalV (A, V), EvalV (B, V)));

   --  P has the terms of A.
   function Same_Terms (P : Poly; A : Value) return Boolean is
     (P.N = A.N
      and then (for all J in 1 .. A.N =>
                  P.T (J).M = A.T (J).M
                  and then SA.Same (P.T (J).C, A.T (J).C)))
   with Ghost => Proof_Only, Global => null,
        Pre => Max_Value_Terms <= Max_Terms;

   procedure Lemma_Same_Terms (P : Poly; A : Value; V : SA.Element_Array)
   with Ghost => Proof_Only, Global => null,
        Pre  => Max_Value_Terms <= Max_Terms and then Same_Terms (P, A),
        Post => SA.Same (Eval (P, V), EvalV (A, V));

   --  The value of variable X is X's value.
   procedure Lemma_Var (X : Positive; V : SA.Element_Array)
   with Ghost => Proof_Only, Global => null,
        Pre  => Max_Value_Terms <= Max_Terms,
        Post => SA.Same (EvalV (Var (X), V), V_At (V, X));

   --  A valid constant has at most one term, the unit's: its value is
   --  Const_Of.
   procedure Lemma_Const_Value (A : Value; V : SA.Element_Array)
   with Ghost => Proof_Only, Global => null,
        Pre  => Max_Value_Terms <= Max_Terms
                and then Valid (A) and then Is_Const (A),
        Post => SA.Same (EvalV (A, V), Const_Of (A));

   --  The claim of a binding point, X's variable minus the value, is
   --  zero at V: the variable's value is the value's.
   procedure Lemma_Point_Claim
     (X : Value; B : Positive; Ng, D : Value; V : SA.Element_Array)
   with Ghost => Proof_Only, Global => null,
        Pre  => Max_Value_Terms <= Max_Terms
                and then Is_Scaled (Ng, SA.Neg (One), X)
                and then Is_Sum (D, Var (B), Ng)
                and then SA.Same (EvalV (D, V), Zero),
        Post => SA.Same (V_At (V, B), EvalV (X, V));

   --  A + C * M, kept in normal form: the term of M changed, removed
   --  when its coefficient becomes zero, or added. Ok is False when A
   --  is full and has no term of M.
   procedure Add_Term
     (A  : in out Value;
      M  : Monomial;
      C  : Element;
      Ok : out Boolean)
   with
     Global => null,
     Pre    => Valid (A) and then Valid (M),
     Post   =>
       (Proof_Only =>
          Valid (A)
          and then
          (if Max_Value_Terms <= Max_Terms then
             Ok = AddT_Fits (A'Old, M, C)
             and then
             (if Ok then Same_Value (A, AddT_M (A'Old, M, C))
              else Same_Value (A, A'Old))));

   --  R := A + B.
   procedure Add
     (A, B : Value;
      R    : out Value;
      Ok   : out Boolean)
   with
     Global => null,
     Pre    => Valid (A) and then Valid (B),
     Post   =>
       (Proof_Only =>
          Valid (R)
          and then
          (if Max_Value_Terms <= Max_Terms and then Ok
           then Is_Sum (R, A, B)));

   --  R := K * A.
   procedure Scale
     (K  : Element;
      A  : Value;
      R  : out Value;
      Ok : out Boolean)
   with
     Global => null,
     Pre    => Valid (A),
     Post   =>
       (Proof_Only =>
          Valid (R)
          and then
          (if Max_Value_Terms <= Max_Terms and then Ok
           then Is_Scaled (R, K, A)));

   --  The product of two monomials; Ok is False beyond Max_Degree.
   procedure Mul_Mono
     (A, B : Monomial;
      R    : out Monomial;
      Ok   : out Boolean)
   with
     Global => null,
     Pre    => Valid (A) and then Valid (B),
     Post   =>
       (Proof_Only =>
          Valid (R)
          and then Ok = (A.D + B.D <= Max_Degree)
          and then (if Ok then R = MonoF (A, B, B.D)));

   --  R := A * B. Ok is False beyond Max_Value_Terms terms or
   --  Max_Degree variables; Deep then says it was the degree.
   procedure Mul
     (A, B : Value;
      R    : out Value;
      Ok   : out Boolean;
      Deep : out Boolean)
   with
     Global => null,
     Pre    => Valid (A) and then Valid (B),
     Post   =>
       (Proof_Only =>
          Valid (R)
          and then
          (if Max_Value_Terms <= Max_Terms and then Ok
           then Is_Product (R, A, B)));

   --  P := A, as a polynomial of the large instance.
   procedure To_Poly (A : Value; P : in out Poly)
   with
     Global => null,
     Pre    => Valid (A) and then Max_Value_Terms <= Max_Terms,
     Post   =>
       (Proof_Only => Valid (P) and then Same_Terms (P, A));

end Catalogue_Values;
