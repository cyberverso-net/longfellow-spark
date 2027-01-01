--  The records of the plucker of two bits over P-256
--  (logic/bit_plucker.h 140 to 152, with Polynomial::eval and
--  powers_of_x, logic/polynomial.h 36 to 67), as private types for the
--  reason of Catalogue_Sig.Lt_Cells: they hold several values each.
--
--  - A powers cell: x^2 = x x and x^3 = x^2 x, as Times ran them.
--  - A row cell, one bit: from 0, add C (I) x^I for I from 0 to 3, each
--    term as Scale ran it and each sum as Add ran it, then the check
--    that the sum v is a bit (assert_is_bit, v - v v asserted zero).
--
--  At values V where the circuit's facts hold, the row's result is
--  the polynomial at x, and v v = v there (Lemma_Row_At). That v is
--  then 0 or 1 needs a field without zero divisors, which the clause
--  of the bits states.
--
--  Nothing here is trusted. Ghost, proof only.
--
--  Proof status: Gold. Partition catalogue-sig.

pragma SPARK_Mode (On);

package Catalogue_Sig.Pluck_Cells with Ghost => Proof_Only is

   function "+" (A, B : Element) return Element renames SA."+";
   function "*" (A, B : Element) return Element renames SA."*";

   type Pow_Cell is private;
   type Row_Cell is private;

   No_Pow_Cell : constant Pow_Cell;
   No_Row_Cell : constant Row_Cell;

   --  The powers x^2 and x^3 of a powers cell, the result v of a row.
   function X2 (C : Pow_Cell) return CV.Value with Global => null;
   function X3 (C : Pow_Cell) return CV.Value with Global => null;
   function R (C : Row_Cell) return CV.Value with Global => null;

   function Pow_Ok (C : Pow_Cell; X : CV.Value; Cx : CE.Context)
     return Boolean
   with Global => null, Pre => CE.Context_Ok (Cx);

   function Row_Ok
     (C : Row_Cell; Co : Pluck_Coefs; X, Y2, Y3 : CV.Value;
      Cx : CE.Context) return Boolean
   with Global => null, Pre => CE.Context_Ok (Cx);

   --  The polynomial of a row at E, as the row sums it.
   function Poly_At (Co : Pluck_Coefs; E : Element) return Element is
     ((((SA.Zero + Co (0) * SA.One) + Co (1) * E) + Co (2) * (E * E))
      + Co (3) * ((E * E) * E))
   with Global => null;

   --  The cells the templates make.
   function Make_Pow (T2, T3 : CE.Times_Rec; Q2, Q3 : CV.Value)
     return Pow_Cell
   with Global => null,
        Post => CV.Same_Value (X2 (Make_Pow'Result), Q2)
                and then CV.Same_Value (X3 (Make_Pow'Result), Q3);

   procedure Lemma_Make_Pow
     (T2, T3 : CE.Times_Rec; Q2, Q3, X : CV.Value; Cx : CE.Context)
   with Global => null,
        Pre  => CE.Context_Ok (Cx)
                and then And_Ok (T2, X, X, Q2, Cx)
                and then And_Ok (T3, Q2, X, Q3, Cx),
        Post => Pow_Ok (Make_Pow (T2, T3, Q2, Q3), X, Cx);

   type Terms is array (Pow_Index) of CV.Value;

   --  The rows of the two bits.
   type Row_Pair is array (0 .. 1) of Row_Cell;

   function Make_Row (Sc, Acc : Terms; B : Bit_Rec) return Row_Cell
   with Global => null,
        Post => CV.Same_Value (R (Make_Row'Result), Acc (3));

   procedure Lemma_Make_Row
     (Sc, Acc : Terms; B : Bit_Rec; Co : Pluck_Coefs; X, Y2, Y3 : CV.Value;
      Cx : CE.Context)
   with Global => null,
        Pre  => CE.Context_Ok (Cx)
                and then CV.Model_Fits
                and then CV.Is_Scaled (Sc (0), Co (0), CV.Const (SA.One))
                and then CV.Is_Sum (Acc (0), CV.Const (SA.Zero), Sc (0))
                and then CV.Is_Scaled (Sc (1), Co (1), X)
                and then CV.Is_Sum (Acc (1), Acc (0), Sc (1))
                and then CV.Is_Scaled (Sc (2), Co (2), Y2)
                and then CV.Is_Sum (Acc (2), Acc (1), Sc (2))
                and then CV.Is_Scaled (Sc (3), Co (3), Y3)
                and then CV.Is_Sum (Acc (3), Acc (2), Sc (3))
                and then Bit_Ok (B, Acc (3), Cx),
        Post => Row_Ok (Make_Row (Sc, Acc, B), Co, X, Y2, Y3, Cx);

   --  The meaning at V.
   procedure Lemma_Pow_At
     (C : Pow_Cell; X : CV.Value; Cx : CE.Context; V : SA.Element_Array)
   with Global => null,
        Pre  => CE.Context_Ok (Cx) and then Pow_Ok (C, X, Cx)
                and then Facts_At (Cx, V),
        Post => CV.Model_Fits
                and then SA.Same (CV.EvalV (X2 (C), V),
                                  CV.EvalV (X, V) * CV.EvalV (X, V))
                and then SA.Same (CV.EvalV (X3 (C), V),
                                  (CV.EvalV (X, V) * CV.EvalV (X, V))
                                  * CV.EvalV (X, V));

   procedure Lemma_Row_At
     (C : Row_Cell; Co : Pluck_Coefs; X, Y2, Y3 : CV.Value;
      Cx : CE.Context; V : SA.Element_Array)
   with Global => null,
        Pre  => CE.Context_Ok (Cx) and then Row_Ok (C, Co, X, Y2, Y3, Cx)
                and then Facts_At (Cx, V)
                and then SA.Same (CV.EvalV (Y2, V),
                                  CV.EvalV (X, V) * CV.EvalV (X, V))
                and then SA.Same (CV.EvalV (Y3, V),
                                  (CV.EvalV (X, V) * CV.EvalV (X, V))
                                  * CV.EvalV (X, V)),
        Post => CV.Model_Fits
                and then SA.Same (CV.EvalV (R (C), V),
                                  Poly_At (Co, CV.EvalV (X, V)))
                and then SA.Same (CV.EvalV (R (C), V) * CV.EvalV (R (C), V),
                                  CV.EvalV (R (C), V));

   --  A bit of the plucker at V: its row's result is the polynomial at
   --  x, and a bit in the sense v v = v, from the powers cell P whose
   --  results the row read as Y2 and Y3.
   procedure Lemma_Pluck_At
     (P : Pow_Cell; C : Row_Cell; Co : Pluck_Coefs; X, Y2, Y3 : CV.Value;
      Cx : CE.Context; V : SA.Element_Array)
   with Global => null,
        Pre  => CE.Context_Ok (Cx) and then Pow_Ok (P, X, Cx)
                and then CV.Same_Value (X2 (P), Y2)
                and then CV.Same_Value (X3 (P), Y3)
                and then Row_Ok (C, Co, X, Y2, Y3, Cx)
                and then Facts_At (Cx, V),
        Post => CV.Model_Fits
                and then SA.Same (CV.EvalV (R (C), V),
                                  Poly_At (Co, CV.EvalV (X, V)))
                and then SA.Same (CV.EvalV (R (C), V) * CV.EvalV (R (C), V),
                                  CV.EvalV (R (C), V));

private
   pragma Annotate (GNATprove, Hide_Info, "Private_Part");

   type Pow_Cell is record
      T2, T3 : CE.Times_Rec;
      Q2, Q3 : CV.Value;
   end record;

   type Row_Cell is record
      Sc, Acc : Terms;
      B       : Bit_Rec;
   end record;

   No_Pow_Cell : constant Pow_Cell :=
     (T2 | T3 => CE.No_Times, Q2 | Q3 => CV.Zero_Value);
   No_Row_Cell : constant Row_Cell :=
     (Sc | Acc => [others => CV.Zero_Value], B => No_Bit);

   function X2 (C : Pow_Cell) return CV.Value is (C.Q2);
   function X3 (C : Pow_Cell) return CV.Value is (C.Q3);
   function R (C : Row_Cell) return CV.Value is (C.Acc (3));

   function Pow_Ok (C : Pow_Cell; X : CV.Value; Cx : CE.Context)
     return Boolean
   is (And_Ok (C.T2, X, X, C.Q2, Cx)
       and then And_Ok (C.T3, C.Q2, X, C.Q3, Cx));

   function Row_Ok
     (C : Row_Cell; Co : Pluck_Coefs; X, Y2, Y3 : CV.Value;
      Cx : CE.Context) return Boolean
   is (CV.Model_Fits
       and then CV.Is_Scaled (C.Sc (0), Co (0), CV.Const (SA.One))
       and then CV.Is_Sum (C.Acc (0), CV.Const (SA.Zero), C.Sc (0))
       and then CV.Is_Scaled (C.Sc (1), Co (1), X)
       and then CV.Is_Sum (C.Acc (1), C.Acc (0), C.Sc (1))
       and then CV.Is_Scaled (C.Sc (2), Co (2), Y2)
       and then CV.Is_Sum (C.Acc (2), C.Acc (1), C.Sc (2))
       and then CV.Is_Scaled (C.Sc (3), Co (3), Y3)
       and then CV.Is_Sum (C.Acc (3), C.Acc (2), C.Sc (3))
       and then Bit_Ok (C.B, C.Acc (3), Cx));

   function Make_Pow (T2, T3 : CE.Times_Rec; Q2, Q3 : CV.Value)
     return Pow_Cell
   is ((T2 => T2, T3 => T3, Q2 => Q2, Q3 => Q3));

   function Make_Row (Sc, Acc : Terms; B : Bit_Rec) return Row_Cell
   is ((Sc => Sc, Acc => Acc, B => B));

end Catalogue_Sig.Pluck_Cells;
