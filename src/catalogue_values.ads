--  The values of the catalogue's templates (ADR 0095): small
--  polynomials over the circuit's variables, the template's arithmetic
--  on them, and their copy into a claim of the large instance.
--
--  A template value is a polynomial in normal form: its terms have
--  distinct monomials and coefficients not zero, so that a value is
--  zero exactly when it has no term, and whether it is a constant or a
--  short linear form is read from its monomials, as the rule of the
--  binding points asks. The monomials are those of the large instance
--  CP, so a value is copied into a claim term by term. On the
--  registered hash circuit a value has at most 45 terms of degree 3;
--  Max_Value_Terms is the capacity, and a value beyond it is refused
--  (Ok False).
--
--  Proof status: free of run-time errors (Silver). The functional
--  contracts that the witness reads come with it (ADR 0095, the
--  witness).

pragma SPARK_Mode (On);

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
     Post   => Valid (A);

   --  R := A + B.
   procedure Add
     (A, B : Value;
      R    : out Value;
      Ok   : out Boolean)
   with
     Global => null,
     Pre    => Valid (A) and then Valid (B),
     Post   => Valid (R);

   --  R := K * A.
   procedure Scale
     (K  : Element;
      A  : Value;
      R  : out Value;
      Ok : out Boolean)
   with
     Global => null,
     Pre    => Valid (A),
     Post   => Valid (R);

   --  The product of two monomials; Ok is False beyond Max_Degree.
   procedure Mul_Mono
     (A, B : Monomial;
      R    : out Monomial;
      Ok   : out Boolean)
   with
     Global => null,
     Pre    => Valid (A) and then Valid (B),
     Post   => Valid (R);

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
     Post   => Valid (R);

   --  P := A, as a polynomial of the large instance.
   procedure To_Poly (A : Value; P : in out Poly)
   with
     Global => null,
     Pre    => Valid (A) and then Max_Value_Terms <= Max_Terms,
     Post   => Valid (P) and then P.N = A.N;

end Catalogue_Values;
