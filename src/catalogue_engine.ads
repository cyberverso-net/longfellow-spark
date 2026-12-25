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

with Proof_Levels;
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
   use type CV.Value;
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
      Not_An_Assertion,        --  a named term not an assertion or an output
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

   -------------------------------------------------------------------
   --  The witness (ADR 0095): what the run met, ghost state at the
   --  level Proof_Only, never compiled
   -------------------------------------------------------------------

   --  At each binding the run read: the template's expression, and the
   --  variable bound, 0 for none. When bound, Ng and D are the values
   --  the claim was built of: Ng is -1 times the expression, D the
   --  variable plus Ng.
   type Point_Rec is record
      Expr  : Value;
      Var   : Natural;
      Ng, D : Value;
   end record;
   type Point_Array is array (1 .. CC.Max_Bindings) of Point_Rec;

   --  At each required assertion that read a term of the section: the
   --  value required zero, the entry of the assertion table the term
   --  names, the constant c, and the values the claim was built of: the
   --  entry's two meanings MA and MB, their product A, CA = -c A, and
   --  the claim D = X + CA.
   type Assert_Rec is record
      X                : Value;
      I                : Natural;
      C                : CP.Element;
      MA, MB, A, CA, D : Value;
   end record;
   type Assert_Array is array (1 .. CC.Max_Required) of Assert_Rec;

   type Witness is record
      NB      : Natural;
      Points  : Point_Array;
      NA      : Natural;
      Asserts : Assert_Array;
   end record;

   Run : Witness :=
     (NB      => 0,
      Points  => [others => (Expr => CV.Zero_Value, Var => 0,
                             Ng   => CV.Zero_Value, D => CV.Zero_Value)],
      NA      => 0,
      Asserts => [others => (X  => CV.Zero_Value, I => 0, C => CP.Zero,
                             MA => CV.Zero_Value, MB => CV.Zero_Value,
                             A  => CV.Zero_Value, CA => CV.Zero_Value,
                             D  => CV.Zero_Value)])
   with Ghost => Proof_Only;

   --  The values of the meanings of the assertion table, as
   --  Meaning_Value computes them: entry I adds C (I) times the
   --  monomial of variable S.V (I), the unit for variable 0.
   function Entry_Mono (X : Natural) return CP.Monomial is
     (if X = 0 or else CP.Max_Degree = 0 then CP.Unit
      else (D => 1, V => [1 => X, others => 0]))
   with Ghost => Proof_Only, Global => null;

   function MeanF (M : CF.Meaning; I : Natural) return Value is
     (if I = 0 then CV.Zero_Value
      else CV.AddT_M (MeanF (M, I - 1), Entry_Mono (M.S.V (I)), M.C (I)))
   with Ghost => Proof_Only, Global => null,
        Pre => CV.Model_Fits and then I <= CK.Max_Entries,
        Subprogram_Variant => (Decreases => I);

   function MeanF_Fits (M : CF.Meaning; I : Natural) return Boolean is
     (I = 0
      or else (MeanF_Fits (M, I - 1)
               and then (M.S.V (I) = 0 or else CP.Max_Degree >= 1)
               and then CV.AddT_Fits (MeanF (M, I - 1),
                                      Entry_Mono (M.S.V (I)), M.C (I))))
   with Ghost => Proof_Only, Global => null,
        Pre => CV.Model_Fits and then I <= CK.Max_Entries,
        Subprogram_Variant => (Decreases => I);

   --  R is the meaning M as a value.
   function Is_Meaning (R : Value; M : CF.Meaning) return Boolean is
     (MeanF_Fits (M, M.S.N) and then CV.Same_Value (R, MeanF (M, M.S.N)))
   with Ghost => Proof_Only, Global => null,
        Pre => CV.Model_Fits;

   procedure Lemma_Meaning (R : Value; M : CF.Meaning; V : CK.SA.Element_Array)
   with Ghost => Proof_Only, Global => null,
        Pre  => CV.Model_Fits and then Is_Meaning (R, M)
                and then CK.SA.Same (CP.V_At (V, 0), CP.One),
        Post => CK.SA.Same (CV.EvalV (R, V), CF.Meaning_At (M, V));

   --  A required assertion closes: its claim, the value minus c times
   --  the named entry's product of meanings, unfolds to zero.
   function Assert_Closes (Ar : Assert_Rec; Cx : Context) return Boolean is
     (Ar.I in Cx.Asserts'Range
      and then CV.Model_Fits
      and then Is_Meaning (Ar.MA, Cx.Asserts (Ar.I).A)
      and then Is_Meaning (Ar.MB, Cx.Asserts (Ar.I).B)
      and then CV.Is_Product (Ar.A, Ar.MA, Ar.MB)
      and then CV.Is_Scaled (Ar.CA, CK.SA.Neg (Ar.C), Ar.A)
      and then CV.Is_Sum (Ar.D, Ar.X, Ar.CA)
      and then CU.Closes (CV.To_P (Ar.D), Cx.Pool.all, Cx.Start.all,
                          Cx.First))
   with Ghost => Proof_Only, Global => null,
        Pre => Context_Ok (Cx);

   --  A bound point closes: the claim D, the variable minus the
   --  expression, unfolds to zero under the forms.
   function Point_Closes (Pt : Point_Rec; Cx : Context) return Boolean is
     (Pt.Var = 0
      or else
      (CV.Max_Value_Terms <= CP.Max_Terms
       and then CV.Is_Scaled (Pt.Ng, CK.SA.Neg (CP.One), Pt.Expr)
       and then CV.Is_Sum (Pt.D, CV.Var (Pt.Var), Pt.Ng)
       and then CU.Closes (CV.To_P (Pt.D), Cx.Pool.all, Cx.Start.all,
                           Cx.First)))
   with Ghost => Proof_Only, Global => null,
        Pre => Context_Ok (Cx);

   --  The witness of a run that is not refused: one point for each
   --  binding read, its variable the binding, each point closing.
   function Witness_Ok
     (Wt : Witness; E : Engine; Cx : Context; K : CC.Certificate)
      return Boolean
   is (Wt.NB <= CC.Max_Bindings and then Wt.NA <= CC.Max_Required
       and then Wt.NB = E.NB
       and then E.NB <= K.NB
       and then
       (for all I in 1 .. Wt.NB =>
          Wt.Points (I).Var = K.Bindings (I)
          and then Point_Closes (Wt.Points (I), Cx))
       and then Wt.NA = E.NA
       and then E.NA <= K.NA
       and then
       (for all I in 1 .. Wt.NA =>
          Assert_Closes (Wt.Asserts (I), Cx)
          and then Cx.Asserts (Wt.Asserts (I).I).Term = K.Asserts (I)))
   with Ghost => Proof_Only, Global => null,
        Pre => Context_Ok (Cx);

   --  The points of a whole run: every binding of the section read,
   --  each bound point closing.
   function Points_Valid
     (Wt : Witness; Cx : Context; K : CC.Certificate) return Boolean
   is (Wt.NB = K.NB and then Wt.NB <= CC.Max_Bindings
       and then
       (for all I in 1 .. Wt.NB =>
          Wt.Points (I).Var = K.Bindings (I)
          and then Point_Closes (Wt.Points (I), Cx)))
   with Ghost => Proof_Only, Global => null,
        Pre => Context_Ok (Cx);

   --  The required assertions of a whole run: every term of the
   --  section read, each claim closing.
   function Asserts_Valid
     (Wt : Witness; Cx : Context; K : CC.Certificate) return Boolean
   is (Wt.NA = K.NA and then Wt.NA <= CC.Max_Required
       and then
       (for all I in 1 .. Wt.NA =>
          Assert_Closes (Wt.Asserts (I), Cx)
          and then Cx.Asserts (Wt.Asserts (I).I).Term = K.Asserts (I)))
   with Ghost => Proof_Only, Global => null,
        Pre => Context_Ok (Cx);

   --  At values V where the forms hold, the constant is one and each
   --  entry of the assertion table has the product zero, each required
   --  assertion's value is zero.
   procedure Lemma_Asserts_At
     (Wt : Witness; Cx : Context; K : CC.Certificate;
      V  : CK.SA.Element_Array)
   with Ghost => Proof_Only, Global => null,
        Pre  => Context_Ok (Cx) and then Asserts_Valid (Wt, Cx, K)
                and then CU.Forms_Hold (Cx.Pool.all, Cx.Start.all,
                                        Cx.First, V)
                and then CK.SA.Same (CP.V_At (V, 0), CP.One)
                and then
                (for all I in Cx.Asserts'Range =>
                   CK.SA.Same
                     (CK.SA."*" (CF.Meaning_At (Cx.Asserts (I).A, V),
                                 CF.Meaning_At (Cx.Asserts (I).B, V)),
                      CP.Zero)),
        Post => (for all I in 1 .. Wt.NA =>
                   CV.Model_Fits
                   and then CK.SA.Same (CV.EvalV (Wt.Asserts (I).X, V),
                                        CP.Zero));

   --  At values V where the forms hold and the constant is one, each
   --  bound variable of a valid run has its expression's value: the
   --  claim of the point closes, so its value is zero (Lemma_Closed).
   procedure Lemma_Points_At
     (Wt : Witness; Cx : Context; K : CC.Certificate;
      V  : CK.SA.Element_Array)
   with Ghost => Proof_Only, Global => null,
        Pre  => Context_Ok (Cx) and then Points_Valid (Wt, Cx, K)
                and then CU.Forms_Hold (Cx.Pool.all, Cx.Start.all,
                                        Cx.First, V)
                and then CK.SA.Same (CP.V_At (V, 0), CP.One),
        Post => (for all I in 1 .. Wt.NB =>
                   (if Wt.Points (I).Var /= 0 then
                      CV.Max_Value_Terms <= CP.Max_Terms
                      and then
                      CK.SA.Same (CP.V_At (V, Wt.Points (I).Var),
                                  CV.EvalV (Wt.Points (I).Expr, V))));

   --  The witness holds while the run is not refused.
   function Run_Ok
     (Wt : Witness; E : Engine; Cx : Context; K : CC.Certificate)
      return Boolean
   is (K.NB <= CC.Max_Bindings and then K.NA <= CC.Max_Required
       and then (if E.St = Running then Witness_Ok (Wt, E, Cx, K)))
   with Ghost => Proof_Only, Global => null,
        Pre => Context_Ok (Cx);

   -------------------------------------------------------------------
   --  The records of the instances (ADR 0095, Run_Shape): what one
   --  product or one required assertion did, self-contained, so that a
   --  template keeps it at its instance's place in the layout. Whether
   --  a point is made is decided at run time from the bindings before
   --  it, so the record says it, with the point itself.
   -------------------------------------------------------------------

   No_Point : constant Point_Rec :=
     (Expr => CV.Zero_Value, Var => 0,
      Ng   => CV.Zero_Value, D => CV.Zero_Value);

   --  A place where a point may be made. When made, Pt is the point
   --  over Before, closing, and After is its variable, or Before when
   --  the binding is none; otherwise After is Before carried.
   type Place_Rec is record
      Made          : Boolean;
      Pt            : Point_Rec;
      Before, After : Value;
   end record;

   function Place_Ok (Pl : Place_Rec; Cx : Context) return Boolean is
     (if not Pl.Made then CV.Same_Value (Pl.After, Pl.Before)
      else CV.Same_Value (Pl.Pt.Expr, Pl.Before)
           and then Point_Closes (Pl.Pt, Cx)
           and then CV.Same_Value
                      (Pl.After, (if Pl.Pt.Var = 0 then Pl.Before
                                  else CV.Var (Pl.Pt.Var))))
   with Ghost => Proof_Only, Global => null,
        Pre => Context_Ok (Cx);

   --  A product X * Y as Times ran it: a scaling when an operand is a
   --  constant, otherwise the product of the operands after their
   --  places, then the place after it.
   type Times_Kind is (By_X, By_Y, Product);

   type Times_Rec is record
      Kind       : Times_Kind;
      X, Y, R    : Value;
      PX, PY, PR : Place_Rec;
   end record;

   function Times_Ok (Tr : Times_Rec; Cx : Context) return Boolean is
     (CV.Model_Fits
      and then
      (case Tr.Kind is
         when By_X =>
            CV.Valid (Tr.X) and then CV.Is_Const (Tr.X)
            and then CV.Is_Scaled (Tr.R, CV.Const_Of (Tr.X), Tr.Y),
         when By_Y =>
            CV.Valid (Tr.Y) and then CV.Is_Const (Tr.Y)
            and then CV.Is_Scaled (Tr.R, CV.Const_Of (Tr.Y), Tr.X),
         when Product =>
            CV.Same_Value (Tr.PX.Before, Tr.X) and then Place_Ok (Tr.PX, Cx)
            and then CV.Same_Value (Tr.PY.Before, Tr.Y)
            and then Place_Ok (Tr.PY, Cx)
            and then CV.Is_Product (Tr.PR.Before, Tr.PX.After, Tr.PY.After)
            and then Place_Ok (Tr.PR, Cx)
            and then CV.Same_Value (Tr.R, Tr.PR.After)))
   with Ghost => Proof_Only, Global => null,
        Pre => Context_Ok (Cx);

   --  At values V where the forms hold, a product's value is the
   --  product of its operands' values.
   procedure Lemma_Times_At
     (Tr : Times_Rec; Cx : Context; V : CK.SA.Element_Array)
   with Ghost => Proof_Only, Global => null,
        Pre  => Context_Ok (Cx) and then Times_Ok (Tr, Cx)
                and then CU.Forms_Hold (Cx.Pool.all, Cx.Start.all,
                                        Cx.First, V)
                and then CK.SA.Same (CP.V_At (V, 0), CP.One),
        Post => CV.Model_Fits
                and then
                CK.SA.Same (CV.EvalV (Tr.R, V),
                            CP."*" (CV.EvalV (Tr.X, V),
                                    CV.EvalV (Tr.Y, V)));

   --  A required assertion X as Assert0 ran it: a value that is zero
   --  reads no term (Zero); otherwise Ar is the assertion, closing.
   type Assert_Done is record
      Zero : Boolean;
      Ar   : Assert_Rec;
   end record;

   function Done_Ok (Ad : Assert_Done; X : Value; Cx : Context)
     return Boolean
   is (if Ad.Zero then X.N = 0
       else CV.Same_Value (Ad.Ar.X, X) and then Assert_Closes (Ad.Ar, Cx))
   with Ghost => Proof_Only, Global => null,
        Pre => Context_Ok (Cx);

   --  At values V where the forms hold and each entry of the assertion
   --  table has the product zero, a required assertion's value is zero.
   procedure Lemma_Done_At
     (Ad : Assert_Done; X : Value; Cx : Context; V : CK.SA.Element_Array)
   with Ghost => Proof_Only, Global => null,
        Pre  => Context_Ok (Cx) and then Done_Ok (Ad, X, Cx)
                and then CV.Model_Fits
                and then CU.Forms_Hold (Cx.Pool.all, Cx.Start.all,
                                        Cx.First, V)
                and then CK.SA.Same (CP.V_At (V, 0), CP.One)
                and then
                (for all I in Cx.Asserts'Range =>
                   CK.SA.Same
                     (CK.SA."*" (CF.Meaning_At (Cx.Asserts (I).A, V),
                                 CF.Meaning_At (Cx.Asserts (I).B, V)),
                      CP.Zero)),
        Post => CK.SA.Same (CV.EvalV (X, V), CP.Zero);

   --  The record of the last product, and of the last required
   --  assertion, that the templates copy to their instances' places.
   No_Times : constant Times_Rec :=
     (Kind => By_X, X | Y | R => CV.Zero_Value,
      PX | PY | PR => (Made => False, Pt => No_Point,
                       Before | After => CV.Zero_Value))
   with Ghost => Proof_Only;

   No_Done : constant Assert_Done :=
     (Zero => True,
      Ar   => (X  => CV.Zero_Value, I => 0, C => CP.Zero,
               MA => CV.Zero_Value, MB => CV.Zero_Value,
               A  => CV.Zero_Value, CA => CV.Zero_Value,
               D  => CV.Zero_Value))
   with Ghost => Proof_Only;

   Last_Times : Times_Rec := No_Times with Ghost => Proof_Only;

   Last_Assert : Assert_Done := No_Done with Ghost => Proof_Only;

   procedure Start_Run (E : out Engine)
   with Global => (Output => Run),
        Post   =>
          (Proof_Only =>
             Buffers_Ok (E)
             and then E.NB = 0 and then E.NA = 0
             and then E.St = Running
             and then Run.NB = 0 and then Run.NA = 0);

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
     Global => (In_Out => Run),
     Pre    =>
       (Proof_Only =>
          Engine_Ok (E, K) and then Context_Ok (Cx)
          and then CV.Valid (X) and then Run_Ok (Run, E, Cx, K)),
     Post   =>
       (Proof_Only =>
          Engine_Ok (E, K) and then CV.Valid (X)
          and then Run_Ok (Run, E, Cx, K)
          and then (E.St = E.St'Old or else E.St /= Running)
          and then
          (if E.St = Running then
             Run.NB in 1 .. CC.Max_Bindings
             and then
             Place_Ok ((Made => True, Pt => Run.Points (Run.NB),
                        Before => X'Old, After => X), Cx)));

   --  R := X + Y.
   procedure Add
     (E    : in out Engine;
      X, Y : Value;
      R    : out Value)
   with
     Global => null,
     Pre    => Buffers_Ok (E) and then CV.Valid (X) and then CV.Valid (Y),
     Post   =>
       (Proof_Only =>
          CV.Valid (R) and then Buffers_Ok (E)
          and then E.NB = E.NB'Old and then E.NA = E.NA'Old
          and then (E.St = E.St'Old or else E.St /= Running)
          and then
          (if E.St = Running then
             CV.Model_Fits and then CV.Is_Sum (R, X, Y)));

   --  R := C * X, a scaling.
   procedure Scale
     (E : in out Engine;
      C : CP.Element;
      X : Value;
      R : out Value)
   with
     Global => null,
     Pre    => Buffers_Ok (E) and then CV.Valid (X),
     Post   =>
       (Proof_Only =>
          CV.Valid (R) and then Buffers_Ok (E)
          and then E.NB = E.NB'Old and then E.NA = E.NA'Old
          and then (E.St = E.St'Old or else E.St /= Running)
          and then
          (if E.St = Running then
             CV.Model_Fits and then CV.Is_Scaled (R, C, X)));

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
     Global => (In_Out => (Run, Last_Times)),
     Pre    =>
       (Proof_Only =>
          Engine_Ok (E, K) and then Context_Ok (Cx)
          and then CV.Valid (X) and then CV.Valid (Y)
          and then Run_Ok (Run, E, Cx, K)),
     Post   =>
       (Proof_Only =>
          Engine_Ok (E, K) and then CV.Valid (R)
          and then Run_Ok (Run, E, Cx, K)
          and then (E.St = E.St'Old or else E.St /= Running)
          and then
          (if E.St = Running then
             Times_Ok (Last_Times, Cx)
             and then CV.Same_Value (Last_Times.X, X)
             and then CV.Same_Value (Last_Times.Y, Y)
             and then CV.Same_Value (Last_Times.R, R)));

   --  A required assertion: X is zero. A value that is zero needs no
   --  term; otherwise the next term of the section names the circuit's
   --  assertion A, and X - c A must close.
   procedure Assert0
     (E  : in out Engine;
      Cx : Context;
      K  : CC.Certificate;
      X  : Value)
   with
     Global => (In_Out => (Run, Last_Assert)),
     Pre    =>
       (Proof_Only =>
          Engine_Ok (E, K) and then Context_Ok (Cx)
          and then CV.Valid (X) and then Run_Ok (Run, E, Cx, K)),
     Post   =>
       (Proof_Only =>
          Engine_Ok (E, K) and then Run_Ok (Run, E, Cx, K)
          and then (E.St = E.St'Old or else E.St /= Running)
          and then
          (if E.St = Running then Done_Ok (Last_Assert, X, Cx)));

end Catalogue_Engine;
