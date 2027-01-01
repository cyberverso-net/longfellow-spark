--  The templates of upstream's logic gadgets over the base field of
--  P-256 (lib/circuits/logic at 0d92f80c): the engine's operations;
--  lnot, land, lxor (lxor_aux for a prime field), lor_exclusive and
--  assert_eq_bit; assert1, assert_eq and assert_is_bit; lt_reduce and
--  vlt; parity; the plucker of two bits (bit_plucker.h, with
--  polynomial.h's eval). Each runs the gadget's operations over the engine in
--  the order of upstream's code and keeps the record of its last
--  instance, which the caller copies to its place in the layout.
--
--  A generic child of Catalogue_Sig, instantiated inside a run on that
--  run's engine, as Catalogue_Hash.Templates is.
--
--  Nothing here is trusted. The records and the contracts are ghost.
--
--  Proof status: proved in each instance (Gold on the records, Silver
--  on the engine's operations). Partition catalogue-sig.
--
--  Tested: tests/src/sig_templates_kat.adb runs each template on a
--  small circuit over P-256, its results checked at every input tried
--  (chapter 10 Section 5.5).
--
--  Constant time: NOT APPLICABLE. The templates run over public data,
--  the circuit and its certificate.

pragma SPARK_Mode (On);

with Catalogue_Sig.Lt_Cells;
with Catalogue_Sig.Par_Cells;
with Catalogue_Sig.Pluck_Cells;
with Catalogue_Sig.Compare;

generic
   --  The engine of the run that instantiates the templates.
   E : in out CE.Engine;
package Catalogue_Sig.Templates is

   use Catalogue_Sig.Compare;
   package LC renames Catalogue_Sig.Lt_Cells;
   package PC renames Catalogue_Sig.Par_Cells;
   package PK renames Catalogue_Sig.Pluck_Cells;

   subtype Value is CV.Value;

   --  The run's state, and the context.
   function Ok (Cx : CE.Context; K : CC.Certificate)
     return Boolean
   is (CE.Engine_Ok (E, K) and then CE.Context_Ok (Cx));

   --  The witness holds while the run is not refused (ADR 0095).
   function Wit (Cx : CE.Context; K : CC.Certificate)
     return Boolean
   is (CE.Run_Ok (CE.Run, E, Cx, K))
   with Ghost => Proof_Only, Pre => CE.Context_Ok (Cx);

   --  A refusal is kept: a status other than Running stays.
   function Kept (S0 : CE.Status) return Boolean is
     (E.St = S0 or else E.St /= CE.Running)
   with Ghost => Proof_Only;

   --  The records of the last subtraction, not, xor, and assertion of
   --  equal bits.
   Last_Ng  : Value := CV.Zero_Value with Ghost => Proof_Only;
   Last_Not : Not_Rec := No_Not with Ghost => Proof_Only;
   Last_Xor : Xor_Rec := No_Xor with Ghost => Proof_Only;
   Last_Eqb : Eqb_Rec := No_Eqb with Ghost => Proof_Only;
   Last_A1  : A1_Rec := No_A1 with Ghost => Proof_Only;
   Last_AEq : AEq_Rec := No_AEq with Ghost => Proof_Only;
   Last_Bit : Bit_Rec := No_Bit with Ghost => Proof_Only;

   --  The record of the last comparison, and the cell of the last leaf
   --  or node of lt_reduce.
   Last_Lt   : Lt_Table := [others => [others => LC.No_Lt_Cell]]
   with Ghost => Proof_Only;
   Last_Cell : LC.Lt_Cell := LC.No_Lt_Cell with Ghost => Proof_Only;

   --  The record of the last parity, and the cell of its last leaf or
   --  node.
   Last_Par      : Par_Table := [others => [others => PC.No_Par_Cell]]
   with Ghost => Proof_Only;
   Last_Par_Cell : PC.Par_Cell := PC.No_Par_Cell with Ghost => Proof_Only;

   --  The records of the last plucker: its powers, the values the rows
   --  read as x^2 and x^3, the rows of its two bits, and the last row.
   Last_Pow  : PK.Pow_Cell := PK.No_Pow_Cell with Ghost => Proof_Only;
   Last_Y2   : CV.Value := CV.Zero_Value with Ghost => Proof_Only;
   Last_Y3   : CV.Value := CV.Zero_Value with Ghost => Proof_Only;
   Last_Rows : PK.Row_Pair := [others => PK.No_Row_Cell]
   with Ghost => Proof_Only;
   Last_Row  : PK.Row_Cell := PK.No_Row_Cell with Ghost => Proof_Only;

   function Const (C : Element) return Value is (CV.Const (C))
   with Post => CV.Valid (Const'Result);

   --  The engine's operations.

   procedure Add
     (Cx : CE.Context; K : CC.Certificate;
      X, Y : Value; R : out Value)
   with Pre  =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then CV.Valid (X)
              and then CV.Valid (Y)),
        Post =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K)
              and then Kept (E.St'Old) and then CV.Valid (R)
              and then
              (if E.St = CE.Running then
                 CV.Model_Fits and then CV.Is_Sum (R, X, Y)));

   procedure Scale
     (Cx : CE.Context; K : CC.Certificate;
      C : Element; X : Value; R : out Value)
   with Pre  =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then CV.Valid (X)),
        Post =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K)
              and then Kept (E.St'Old) and then CV.Valid (R)
              and then
              (if E.St = CE.Running then
                 CV.Model_Fits and then CV.Is_Scaled (R, C, X)));

   --  X - Y, as upstream's sub writes it: X + (-1) Y.
   procedure Sub
     (Cx : CE.Context; K : CC.Certificate;
      X, Y : Value; R : out Value)
   with Pre  =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then CV.Valid (X)
              and then CV.Valid (Y)),
        Post =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K)
              and then Kept (E.St'Old) and then CV.Valid (R)
              and then
              (if E.St = CE.Running then
                 CV.Model_Fits
                 and then CV.Is_Scaled (Last_Ng, SA.Neg (SA.One), Y)
                 and then CV.Is_Sum (R, X, Last_Ng)));

   procedure Times
     (Cx : CE.Context; K : CC.Certificate;
      X, Y : Value; R : out Value;
      Pts  : CE.Point_Flags := CE.All_Points)
   with Pre  =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then CV.Valid (X)
              and then CV.Valid (Y)),
        Post =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K)
              and then Kept (E.St'Old) and then CV.Valid (R)
              and then
              (if E.St = CE.Running then
                 CE.Times_Ok (CE.Last_Times, Cx)
                 and then CV.Same_Value (CE.Last_Times.X, X)
                 and then CV.Same_Value (CE.Last_Times.Y, Y)
                 and then CV.Same_Value (CE.Last_Times.R, R)));

   procedure Assert0
     (Cx : CE.Context; K : CC.Certificate;
      X : Value)
   with Pre  =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then CV.Valid (X)),
        Post =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then Kept (E.St'Old)
              and then
              (if E.St = CE.Running then
                 CE.Done_Ok (CE.Last_Assert, X, Cx)));

   ----------------------------------------------------------------
   --  Logic, lib/circuits/logic/logic.h
   ----------------------------------------------------------------

   --  lnot, 236 to 242: 1 - x.
   procedure Lnot
     (Cx : CE.Context; K : CC.Certificate;
      X : Value; R : out Value)
   with Pre  =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then CV.Valid (X)),
        Post =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then Kept (E.St'Old)
              and then CV.Valid (R)
              and then
              (if E.St = CE.Running then Not_Ok (Last_Not, X, R)));

   --  land, 244 to 247: a b.
   procedure Land
     (Cx : CE.Context; K : CC.Certificate;
      A, B : Value; R : out Value)
   with Pre  =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then CV.Valid (A)
              and then CV.Valid (B)),
        Post =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then Kept (E.St'Old)
              and then CV.Valid (R)
              and then
              (if E.St = CE.Running then
                 And_Ok (CE.Last_Times, A, B, R, Cx)));

   --  lxor, 258 to 263, over a prime field (lxor_aux, 1071 to 1081).
   procedure Lxor
     (Cx : CE.Context; K : CC.Certificate;
      A, B : Value; R : out Value)
   with Pre  =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then CV.Valid (A)
              and then CV.Valid (B)),
        Post =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then Kept (E.St'Old)
              and then CV.Valid (R)
              and then
              (if E.St = CE.Running then
                 Xor_Ok (Last_Xor, A, B, R, Cx)));

   --  assert_eq_bit: the xor of A and B asserted zero.
   procedure Assert_Eq_Bit
     (Cx : CE.Context; K : CC.Certificate;
      A, B : Value)
   with Pre  =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then CV.Valid (A)
              and then CV.Valid (B)),
        Post =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then Kept (E.St'Old)
              and then
              (if E.St = CE.Running then Eqb_Ok (Last_Eqb, A, B, Cx)));

   --  A value of the engine as a narrow value: its terms, or a refusal
   --  (Claim_Too_Large) when it has more than the narrow capacity.
   procedure Narrow
     (Cx : CE.Context; K : CC.Certificate;
      X : Value; R : out CN.Value)
   with Pre  =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then CV.Valid (X)),
        Post =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then Kept (E.St'Old)
              and then CN.Valid (R)
              and then
              (if E.St = CE.Running then CV.Same_Value (X, Widen (R))));

   --  lor_exclusive, 278: a + b, for bits that are not both one.
   procedure Lor_Exclusive
     (Cx : CE.Context; K : CC.Certificate;
      A, B : Value; R : out Value)
   with Pre  =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then CV.Valid (A)
              and then CV.Valid (B)),
        Post =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then Kept (E.St'Old)
              and then CV.Valid (R)
              and then (if E.St = CE.Running then Orx_Ok (A, B, R)));

   --  assert1, 192 to 195.
   procedure Assert1
     (Cx : CE.Context; K : CC.Certificate;
      X : Value)
   with Pre  =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then CV.Valid (X)),
        Post =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then Kept (E.St'Old)
              and then
              (if E.St = CE.Running then A1_Ok (Last_A1, X, Cx)));

   --  assert_eq of two elements, 197 to 199.
   procedure Assert_Eq
     (Cx : CE.Context; K : CC.Certificate;
      A, B : Value)
   with Pre  =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then CV.Valid (A)
              and then CV.Valid (B)),
        Post =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then Kept (E.St'Old)
              and then
              (if E.St = CE.Running then AEq_Ok (Last_AEq, A, B, Cx)));

   --  assert_is_bit, 218 to 221: v - v v = 0.
   procedure Assert_Is_Bit
     (Cx : CE.Context; K : CC.Certificate;
      X : Value)
   with Pre  =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then CV.Valid (X)),
        Post =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then Kept (E.St'Old)
              and then
              (if E.St = CE.Running then Bit_Ok (Last_Bit, X, Cx)));

   --  A leaf of lt_reduce, 1192 to 1196, on the bits X and Y of the
   --  ports; its cell in Last_Cell.
   procedure Lt_Leaf
     (Cx : CE.Context; K : CC.Certificate;
      X, Y : CN.Value; Eq, Lt : out CN.Value)
   with Pre  =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then CN.Valid (X)
              and then CN.Valid (Y)),
        Post =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then Kept (E.St'Old)
              and then CN.Valid (Eq) and then CN.Valid (Lt)
              and then
              (if E.St = CE.Running then
                 Lt_Leaf_Ok (Last_Cell, X, Y, Cx)
                 and then CV.Same_Value (LC.Eq (Last_Cell), Widen (Eq))
                 and then CV.Same_Value (LC.Lt (Last_Cell), Widen (Lt))));

   --  A node of lt_reduce, 1184 to 1191, from the results of its low
   --  half (Eq0, Lt0) and its high half (Eq1, Lt1); its cell in
   --  Last_Cell.
   procedure Lt_Node
     (Cx : CE.Context; K : CC.Certificate;
      Eq0, Lt0, Eq1, Lt1 : CN.Value; Eq, Lt : out CN.Value)
   with Pre  =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then CN.Valid (Eq0)
              and then CN.Valid (Lt0) and then CN.Valid (Eq1)
              and then CN.Valid (Lt1)),
        Post =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then Kept (E.St'Old)
              and then CN.Valid (Eq) and then CN.Valid (Lt)
              and then
              (if E.St = CE.Running then
                 LC.Node_Ok (Last_Cell, Widen (Eq0), Widen (Lt0),
                             Widen (Eq1), Widen (Lt1), Cx)
                 and then CV.Same_Value (LC.Eq (Last_Cell), Widen (Eq))
                 and then CV.Same_Value (LC.Lt (Last_Cell), Widen (Lt))));

   --  lt_reduce, 1182 to 1197: Eq and Lt of A and B from I0 to I1 - 1.
   procedure Lt_Reduce
     (Cx : CE.Context; K : CC.Certificate;
      I0, I1 : Natural; A, B : Bit_Vector; Eq, Lt : out CN.Value)
   with Pre  =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then All_Valid (A)
              and then All_Valid (B)
              and then I0 < I1
              and then A'Last < Natural'Last
              and then B'Last < Natural'Last
              and then I0 >= A'First and then I0 >= B'First
              and then I1 <= A'Last + 1 and then I1 <= B'Last + 1
              and then I1 <= Red_Pos'Last),
        Post =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then Kept (E.St'Old)
              and then CN.Valid (Eq) and then CN.Valid (Lt)
              and then
              (if E.St = CE.Running then
                 Lt_Ok (Last_Lt, I0, I1, A, B, Cx)
                 and then CV.Same_Value (LC.Eq (Last_Lt (I1) (I0)), Widen (Eq))
                 and then CV.Same_Value (LC.Lt (Last_Lt (I1) (I0)), Widen (Lt)))),
        Subprogram_Variant => (Decreases => I1 - I0);

   --  vlt, 934 to 937, through lt, 698 to 707: A below B, on 1 to 256
   --  bits.
   procedure Vlt
     (Cx : CE.Context; K : CC.Certificate;
      A, B : Bit_Vector; R : out CN.Value)
   with Pre  =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then All_Valid (A)
              and then All_Valid (B)
              and then A'First = 0 and then B'First = 0
              and then A'Length = B'Length
              and then A'Length in 1 .. Red_Pos'Last),
        Post =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then Kept (E.St'Old)
              and then CN.Valid (R)
              and then
              (if E.St = CE.Running then
                 Lt_Ok (Last_Lt, 0, A'Length, A, B, Cx)
                 and then CV.Same_Value (LC.Lt (Last_Lt (A'Length) (0)),
                                         Widen (R))));

   --  A leaf of parity, 1203 to 1204: the bit itself, no gate; its cell
   --  in Last_Par_Cell.
   procedure Par_Leaf
     (Cx : CE.Context; K : CC.Certificate; X : CN.Value; R : out CN.Value)
   with Pre  =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then CN.Valid (X)),
        Post =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then Kept (E.St'Old)
              and then CN.Valid (R)
              and then
              (if E.St = CE.Running then
                 Par_Leaf_Ok (Last_Par_Cell, X)
                 and then CV.Same_Value (PC.R (Last_Par_Cell), Widen (R))));

   --  A node of parity, 1205 to 1209: the xor of the results of its low
   --  half (R0) and its high half (R1); its cell in Last_Par_Cell.
   procedure Par_Node
     (Cx : CE.Context; K : CC.Certificate;
      R0, R1 : CN.Value; R : out CN.Value)
   with Pre  =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then CN.Valid (R0)
              and then CN.Valid (R1)),
        Post =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then Kept (E.St'Old)
              and then CN.Valid (R)
              and then
              (if E.St = CE.Running then
                 PC.Node_Ok (Last_Par_Cell, Widen (R0), Widen (R1), Cx)
                 and then CV.Same_Value (PC.R (Last_Par_Cell), Widen (R))));

   --  parity, 1200 to 1211, on a range that is not empty: the parity of
   --  A from I0 to I1 - 1.
   procedure Par_Reduce
     (Cx : CE.Context; K : CC.Certificate;
      I0, I1 : Natural; A : Bit_Vector; R : out CN.Value)
   with Pre  =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then All_Valid (A)
              and then I0 < I1
              and then A'Last < Natural'Last
              and then I0 >= A'First
              and then I1 <= A'Last + 1
              and then I1 <= Red_Pos'Last),
        Post =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then Kept (E.St'Old)
              and then CN.Valid (R)
              and then
              (if E.St = CE.Running then
                 Par_Ok (Last_Par, I0, I1, A, Cx)
                 and then CV.Same_Value (PC.R (Last_Par (I1) (I0)),
                                         Widen (R)))),
        Subprogram_Variant => (Decreases => I1 - I0);

   --  parity of A, on 0 to 256 bits: bit (0), the constant 0, when there
   --  are none, 1201 to 1202.
   procedure Parity
     (Cx : CE.Context; K : CC.Certificate; A : Bit_Vector; R : out CN.Value)
   with Pre  =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then All_Valid (A)
              and then A'First = 0 and then A'Last < Red_Pos'Last),
        Post =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then Kept (E.St'Old)
              and then CN.Valid (R)
              and then
              (if A'Length = 0 then CN.Same_Value (R, CN.Zero_Value)
               elsif E.St = CE.Running then
                 Par_Ok (Last_Par, 0, A'Length, A, Cx)
                 and then CV.Same_Value (PC.R (Last_Par (A'Length) (0)),
                                         Widen (R))));

   --  powers_of_x for 4 powers, polynomial.h 36 to 50: x^2 = x x and
   --  x^3 = x^2 x. Only x and x^2 are binding points (block 5's
   --  BOUND_POWERS rule): x^3 is not a wire.
   procedure Pluck_Powers
     (Cx : CE.Context; K : CC.Certificate;
      X : Value; Y2, Y3 : out Value)
   with Pre  =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then CV.Valid (X)),
        Post =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then Kept (E.St'Old)
              and then CV.Valid (Y2) and then CV.Valid (Y3)
              and then
              (if E.St = CE.Running then
                 PK.Pow_Ok (Last_Pow, X, Cx)
                 and then CV.Same_Value (PK.X2 (Last_Pow), Y2)
                 and then CV.Same_Value (PK.X3 (Last_Pow), Y3)));

   --  One bit, bit_plucker.h 146 to 148: v = P.eval (Co, x), from zero
   --  adding Co (I) x^I (polynomial.h 54 to 67), then assert_is_bit (v);
   --  B is v, narrow.
   procedure Pluck_Row
     (Cx : CE.Context; K : CC.Certificate;
      Co : Pluck_Coefs; X, Y2, Y3 : Value; B : out CN.Value)
   with Pre  =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then CV.Valid (X)
              and then CV.Valid (Y2) and then CV.Valid (Y3)),
        Post =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then Kept (E.St'Old)
              and then CN.Valid (B)
              and then
              (if E.St = CE.Running then
                 PK.Row_Ok (Last_Row, Co, X, Y2, Y3, Cx)
                 and then CV.Same_Value (PK.R (Last_Row), Widen (B))));

   --  pluck, bit_plucker.h 140 to 152, of two bits: the bits B0 and B1
   --  of the packed element X, with the polynomials Co (0) and Co (1).
   procedure Pluck
     (Cx : CE.Context; K : CC.Certificate;
      Co : Pluck_Table; X : Value; B0, B1 : out CN.Value)
   with Pre  =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then CV.Valid (X)),
        Post =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then Kept (E.St'Old)
              and then CN.Valid (B0) and then CN.Valid (B1)
              and then
              (if E.St = CE.Running then
                 PK.Pow_Ok (Last_Pow, X, Cx)
                 and then CV.Same_Value (PK.X2 (Last_Pow), Last_Y2)
                 and then CV.Same_Value (PK.X3 (Last_Pow), Last_Y3)
                 and then PK.Row_Ok (Last_Rows (0), Co (0), X, Last_Y2,
                                     Last_Y3, Cx)
                 and then CV.Same_Value (PK.R (Last_Rows (0)), Widen (B0))
                 and then PK.Row_Ok (Last_Rows (1), Co (1), X, Last_Y2,
                                     Last_Y3, Cx)
                 and then CV.Same_Value (PK.R (Last_Rows (1)),
                                         Widen (B1))));

end Catalogue_Sig.Templates;
