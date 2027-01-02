--  The records of one round of Routing::shift (routing.h 217 to 257,
--  unroll 3) in the second run of the catalogue (ADR 0099), in a unit
--  of their own so that their contents stay out of the proofs of the
--  tables that hold them: a record holds the records of its products,
--  which are large. Clients see private types; the private part is
--  hidden from them, and the records are read through Cell_Ok, Sel_Ok
--  and the lemmas of their meaning.
--
--  - A selector: whether three bits of the amount are J (shift_step,
--    routing.h 310 to 315), eq_reduce against J's bits.
--  - A cell: one output bit of one round (really_shift, 408 to 420),
--    the lor_exclusive of the products of the eight selectors and the
--    eight sources.
--
--  Nothing here is trusted. Ghost, proof only.
--
--  Proof status: Gold. Partition catalogue-mso.

pragma SPARK_Mode (On);

with Interfaces;
with Catalogue_Engine_GF2_128;
with Catalogue_Hash;
with Sumcheck_Algebra_GF2_128;

package Catalogue_Shift_Cells with Ghost => Proof_Only is

   package CE renames Catalogue_Engine_GF2_128;
   package CH renames Catalogue_Hash;
   package CVG renames CH.CVG;
   package SA renames Sumcheck_Algebra_GF2_128;

   use type Interfaces.Unsigned_64;

   subtype Sel_Index is Natural range 0 .. 7;
   type Sel_Values is array (Sel_Index) of CVG.Value;

   subtype Bit3 is CH.Bit_Vector (0 .. 2);

   --  The number three bits give at V, the bit of weight 2 ** I at I.
   function Value3 (B0, B1, B2 : Boolean) return Sel_Index is
     ((if B0 then 1 else 0) + (if B1 then 2 else 0) + (if B2 then 4 else 0))
   with Global => null;

   function Am_At (Am : Bit3; V : SA.Element_Array) return Sel_Index is
     (Value3 (CH.B_Of (CVG.EvalV (Am (0), V)),
              CH.B_Of (CVG.EvalV (Am (1), V)),
              CH.B_Of (CVG.EvalV (Am (2), V))))
   with Global => null, Pre => CVG.Model_Fits;

   --  Three bits are J's exactly when they give J.
   procedure Lemma_Value3 (J : Sel_Index; B0, B1, B2 : Boolean)
   with Global => null,
        Post => (CH.Bit_Set (Interfaces.Unsigned_64 (J), 0) = B0
                 and then CH.Bit_Set (Interfaces.Unsigned_64 (J), 1) = B1
                 and then CH.Bit_Set (Interfaces.Unsigned_64 (J), 2) = B2)
                = (J = Value3 (B0, B1, B2));

   ----------------------------------------------------------------
   --  The selector
   ----------------------------------------------------------------

   type Sel is private;

   No_Sel : constant Sel;

   function Sel_Out (S : Sel) return CVG.Value with Global => null;

   --  S is eq_reduce over the bits 0 to 2 of J's constant bits and Am.
   function Sel_Ok
     (S : Sel; J : Sel_Index; Am : Bit3; Cx : CE.Context) return Boolean
   with Global => null, Pre => CE.Context_Ok (Cx);

   function Make_Sel (Cs : Bit3; Tb : CH.Eq_Table; R : CVG.Value) return Sel
   with Global => null;

   procedure Lemma_Make_Sel
     (Cs : Bit3; Tb : CH.Eq_Table; R : CVG.Value; J : Sel_Index; Am : Bit3;
      Cx : CE.Context)
   with Global => null,
        Pre  => CE.Context_Ok (Cx)
                and then
                (for all I in 0 .. 2 =>
                   CVG.Same_Value
                     (Cs (I), CH.VBit_Of (Interfaces.Unsigned_64 (J), I)))
                and then CH.Eq_Ok (Tb, 0, 3, Cs, Am, Cx)
                and then CVG.Same_Value (Tb (3) (0).R, R),
        Post => Sel_Ok (Make_Sel (Cs, Tb, R), J, Am, Cx)
                and then CVG.Same_Value (R, Sel_Out (Make_Sel (Cs, Tb, R)));

   --  At V, with Am's bits bits: the selector is 1 exactly when they
   --  give J.
   procedure Lemma_Sel_At
     (S : Sel; J : Sel_Index; Am : Bit3; Cx : CE.Context;
      V : SA.Element_Array)
   with Global => null,
        Pre  => CE.Context_Ok (Cx) and then Sel_Ok (S, J, Am, Cx)
                and then CH.Facts_At (Cx, V) and then CVG.Model_Fits
                and then (for all I in 0 .. 2 =>
                            CH.Is_B (CVG.EvalV (Am (I), V))),
        Post => CH.Is_B (CVG.EvalV (Sel_Out (S), V))
                and then CH.B_Of (CVG.EvalV (Sel_Out (S), V))
                         = (J = Am_At (Am, V));

   ----------------------------------------------------------------
   --  The cell
   ----------------------------------------------------------------

   type Cell is private;

   No_Cell : constant Cell;

   function Out_Of (C : Cell) return CVG.Value with Global => null;

   --  C is the sum, from zero, of the products S (J) X (J).
   function Cell_Ok
     (C : Cell; S, X : Sel_Values; Cx : CE.Context) return Boolean
   with Global => null, Pre => CE.Context_Ok (Cx);

   type Prods is array (Sel_Index) of CE.Times_Rec;
   subtype Sum_Index is Natural range 0 .. 8;
   type Sums is array (Sum_Index) of CVG.Value;

   function Make_Cell (P : Prods; Pv : Sel_Values; Sm : Sums) return Cell
   with Global => null;

   procedure Lemma_Make_Cell
     (P : Prods; Pv : Sel_Values; Sm : Sums; S, X : Sel_Values;
      Cx : CE.Context)
   with Global => null,
        Pre  => CE.Context_Ok (Cx)
                and then CVG.Same_Value (Sm (0), CVG.Zero_Value)
                and then
                (for all J in Sel_Index =>
                   CH.And_Ok (P (J), S (J), X (J), Pv (J), Cx)
                   and then CH.Xor_Ok (Sm (J), Pv (J), Sm (J + 1))),
        Post => Cell_Ok (Make_Cell (P, Pv, Sm), S, X, Cx)
                and then CVG.Same_Value
                           (Sm (8), Out_Of (Make_Cell (P, Pv, Sm)));

   --  Cell_Ok under selectors and sources of the same values.
   procedure Lemma_Cell_Cong
     (C : Cell; S, X, S2, X2 : Sel_Values; Cx : CE.Context)
   with Global => null,
        Pre  => CE.Context_Ok (Cx) and then Cell_Ok (C, S, X, Cx)
                and then (for all J in Sel_Index =>
                            CVG.Same_Value (S (J), S2 (J))
                            and then CVG.Same_Value (X (J), X2 (J))),
        Post => Cell_Ok (C, S2, X2, Cx);

   --  At V, with the selectors 1 at A alone and every source a bit: the
   --  output is the source at A.
   procedure Lemma_Cell_At
     (C : Cell; S, X : Sel_Values; A : Sel_Index; Cx : CE.Context;
      V : SA.Element_Array)
   with Global => null,
        Pre  => CE.Context_Ok (Cx) and then Cell_Ok (C, S, X, Cx)
                and then CH.Facts_At (Cx, V) and then CVG.Model_Fits
                and then
                (for all J in Sel_Index =>
                   CH.Is_B (CVG.EvalV (S (J), V))
                   and then CH.B_Of (CVG.EvalV (S (J), V)) = (J = A)
                   and then CH.Is_B (CVG.EvalV (X (J), V))),
        Post => CH.Is_B (CVG.EvalV (Out_Of (C), V))
                and then CH.B_Of (CVG.EvalV (Out_Of (C), V))
                         = CH.B_Of (CVG.EvalV (X (A), V));

private
   pragma Annotate (GNATprove, Hide_Info, "Private_Part");

   type Sel is record
      Cs : Bit3;
      Tb : CH.Eq_Table;
      R  : CVG.Value;
   end record;

   No_Sel : constant Sel :=
     (Cs => [others => CVG.Zero_Value],
      Tb => [others => [others => CH.No_Eq_Cell]],
      R  => CVG.Zero_Value);

   function Sel_Out (S : Sel) return CVG.Value is (S.R);

   function Sel_Ok
     (S : Sel; J : Sel_Index; Am : Bit3; Cx : CE.Context) return Boolean
   is ((for all I in 0 .. 2 =>
          CVG.Same_Value
            (S.Cs (I), CH.VBit_Of (Interfaces.Unsigned_64 (J), I)))
       and then CH.Eq_Ok (S.Tb, 0, 3, S.Cs, Am, Cx)
       and then CVG.Same_Value (S.Tb (3) (0).R, S.R));

   function Make_Sel (Cs : Bit3; Tb : CH.Eq_Table; R : CVG.Value) return Sel
   is ((Cs => Cs, Tb => Tb, R => R));

   type Cell is record
      P  : Prods;
      Pv : Sel_Values;
      Sm : Sums;
   end record;

   No_Cell : constant Cell :=
     (P  => [others => CE.No_Times],
      Pv => [others => CVG.Zero_Value],
      Sm => [others => CVG.Zero_Value]);

   function Out_Of (C : Cell) return CVG.Value is (C.Sm (8));

   function Cell_Ok
     (C : Cell; S, X : Sel_Values; Cx : CE.Context) return Boolean
   is (CVG.Same_Value (C.Sm (0), CVG.Zero_Value)
       and then
       (for all J in Sel_Index =>
          CH.And_Ok (C.P (J), S (J), X (J), C.Pv (J), Cx)
          and then CH.Xor_Ok (C.Sm (J), C.Pv (J), C.Sm (J + 1))));

   function Make_Cell (P : Prods; Pv : Sel_Values; Sm : Sums) return Cell
   is ((P => P, Pv => Pv, Sm => Sm));

end Catalogue_Shift_Cells;
