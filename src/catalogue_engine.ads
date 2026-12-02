--  The engine that runs the catalogue's templates (ADR 0095): the
--  template's arithmetic on values, the binding points, and the
--  required assertions, each claim unfolded as it is met.
--
--  The templates (Catalogue_Templates) call the operations below in
--  the order of upstream's code. The engine reads the certificate's
--  section in that order: at each binding point the next binding, a
--  declared variable or none; at each required assertion the next
--  term. The status is sticky: after a refusal every operation leaves
--  the state as it is, so a template needs no test after each step.
--
--  The rule of the binding points, as scripts/bindings.py writes it:
--  - after each product the template writes, and before each operand of
--    a product that is not a short linear form; a product by a constant
--    is a scaling, with no point;
--  - with a variable w, the claim w minus the value is unfolded and must
--    close, and the value becomes w; with none, the value stays the
--    expression.
--
--  Proof status: free of run-time errors (Silver). The postconditions
--  that the witness reads come with it (ADR 0095, the witness).

pragma SPARK_Mode (On);

with Circuit_Certificates;
with Circuit_Checker;
with Catalogue_Polynomials;
with Catalogue_Unfolding;
with Catalogue_Forms;
with Catalogue_Values;

generic
   with package CK is new Circuit_Checker (<>);
   with package CP is new Catalogue_Polynomials (SA => CK.SA, others => <>);
   with package CU is new Catalogue_Unfolding (CP => CP, others => <>);
   with package CF is new Catalogue_Forms
     (CK => CK, CP => CP, CU => CU, others => <>);
   with package CV is new Catalogue_Values (CP => CP, others => <>);
package Catalogue_Engine is

   package CC renames Circuit_Certificates;
   subtype Value is CV.Value;
   use type CF.Pool_Access;
   use type CF.Start_Access;
   use type CF.Assert_Access;

   type Status is
     (Running,                 --  no refusal so far
      Claim_Too_Large,         --  a claim or a value beyond its bound
      Claim_Too_Deep,          --  a monomial beyond Max_Degree
      Too_Many_Substitutions,  --  a claim not zero after the limit
      Claim_Mismatch,          --  a claim not zero, no variable left
      Bad_Binding,             --  a bound variable not declared
      Not_An_Assertion,        --  a named term not an assertion
      Bindings_Short);         --  the section ends before the run

   type Poly_Access is access CP.Poly;
   type Keys_Access is access CP.Key_Array;

   --  What the run reads: the forms and the assertion terms that
   --  Catalogue_Forms.Build gives, and the first declared variable.
   type Context is record
      Pool    : CF.Pool_Access;
      Start   : CF.Start_Access;
      Asserts : CF.Assert_Access;
      First   : Positive;
   end record;

   function Context_Ok (Cx : Context) return Boolean is
     (Cx.Pool /= null and then Cx.Start /= null and then Cx.Asserts /= null
      and then CU.Starts_Ok (Cx.Pool.all, Cx.Start.all)
      and then Cx.First <= Natural'Last - Cx.Start'Last
      and then Cx.Asserts'First = 1
      and then Cx.Asserts'Last in 0 .. Natural'Last - 1)
   with Global => null;

   --  The state of a run: the bindings and terms read so far, the
   --  status, four claim buffers of the large instance, and the keys of
   --  the terms of the claim being built.
   type Engine is record
      NB, NA : Natural;
      St     : Status;
      Claim  : Poly_Access;
      Work   : Poly_Access;
      PA     : Poly_Access;
      AA     : Poly_Access;
      Keys   : Keys_Access;
   end record;

   function Buffers_Ok (E : Engine) return Boolean is
     (E.Claim /= null and then E.Work /= null
      and then E.PA /= null and then E.AA /= null and then E.Keys /= null)
   with Global => null;

   function Engine_Ok (E : Engine; K : CC.Certificate) return Boolean is
     (Buffers_Ok (E) and then E.NB <= K.NB and then E.NA <= K.NA)
   with Global => null;

   --  Every binding and every term of the section has been read: what a
   --  run that is not refused must end with (Bindings_Left otherwise).
   function Section_Read (E : Engine; K : CC.Certificate) return Boolean is
     (E.NB = K.NB and then E.NA = K.NA)
   with Global => null;

   procedure Start_Run (E : out Engine)
   with Global => null,
        Post   => Buffers_Ok (E)
                  and then E.NB = 0 and then E.NA = 0
                  and then E.St = Running;

   procedure End_Run (E : in out Engine)
   with Global => null,
        Post   => E.Claim = null and then E.Work = null
                  and then E.PA = null and then E.AA = null
                  and then E.Keys = null;

   --  The value of a binding point: the next binding of the section.
   procedure Point
     (E  : in out Engine;
      Cx : Context;
      K  : CC.Certificate;
      X  : in out Value)
   with
     Global => null,
     Pre    => Engine_Ok (E, K) and then Context_Ok (Cx)
               and then CV.Valid (X),
     Post   => Engine_Ok (E, K) and then CV.Valid (X);

   --  R := X + Y.
   procedure Add
     (E    : in out Engine;
      X, Y : Value;
      R    : out Value)
   with
     Global => null,
     Pre    => Buffers_Ok (E) and then CV.Valid (X) and then CV.Valid (Y),
     Post   => CV.Valid (R) and then Buffers_Ok (E)
               and then E.NB = E.NB'Old and then E.NA = E.NA'Old;

   --  R := C * X, a scaling.
   procedure Scale
     (E : in out Engine;
      C : CP.Element;
      X : Value;
      R : out Value)
   with
     Global => null,
     Pre    => Buffers_Ok (E) and then CV.Valid (X),
     Post   => CV.Valid (R) and then Buffers_Ok (E)
               and then E.NB = E.NB'Old and then E.NA = E.NA'Old;

   --  R := X * Y as the template writes it: a scaling when one side is a
   --  constant; otherwise a point before each operand that is not short
   --  and one after the product. Points says which of the three the
   --  template makes binding points (the plucker's powers that are
   --  never bound have none).
   type Point_Flags is array (1 .. 3) of Boolean;
   All_Points : constant Point_Flags := [others => True];

   procedure Times
     (E      : in out Engine;
      Cx     : Context;
      K      : CC.Certificate;
      X, Y   : Value;
      R      : out Value;
      Points : Point_Flags := All_Points)
   with
     Global => null,
     Pre    => Engine_Ok (E, K) and then Context_Ok (Cx)
               and then CV.Valid (X) and then CV.Valid (Y),
     Post   => Engine_Ok (E, K) and then CV.Valid (R);

   --  A required assertion: X is zero. A value that is zero needs no
   --  term; otherwise the next term of the section names the circuit's
   --  assertion A, and X - c A must close.
   procedure Assert0
     (E  : in out Engine;
      Cx : Context;
      K  : CC.Certificate;
      X  : Value)
   with
     Global => null,
     Pre    => Engine_Ok (E, K) and then Context_Ok (Cx)
               and then CV.Valid (X),
     Post   => Engine_Ok (E, K);

end Catalogue_Engine;
