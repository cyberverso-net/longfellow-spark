--  The cells of lt_reduce over P-256 (logic.h 1182 to 1197), in a unit
--  of their own so that their contents stay out of the proofs of the
--  tables that hold them: a cell holds the records of its operations,
--  which are large, and the provers ran out of memory on the tables'
--  lemmas when the cell's components were visible. Clients see the
--  cell as a private type; its private part is hidden from them, and
--  it is read through Leaf_Ok, Node_Ok and the lemmas of its meaning.
--
--  Nothing here is trusted. Ghost, proof only.
--
--  Proof status: Gold. Partition catalogue-sig.

pragma SPARK_Mode (On);

package Catalogue_Sig.Lt_Cells with Ghost => Proof_Only is

   --  A leaf: eq = lnot (lxor (a, b)), lt = land (lnot (a), b), on the
   --  ports' bits widened. A node: eq = land (eq1, eq0), lt =
   --  lor_exclusive (lt1, land (eq1, lt0)), with 0 the low half and 1
   --  the high half.
   type Lt_Cell is private;

   No_Lt_Cell : constant Lt_Cell;

   --  The results of the cell.
   function Eq (C : Lt_Cell) return CV.Value with Global => null;
   function Lt (C : Lt_Cell) return CV.Value with Global => null;

   --  A leaf on the bits X and Y.
   function Leaf_Ok
     (C : Lt_Cell; X, Y : CN.Value; Cx : CE.Context) return Boolean
   with Global => null, Pre => CE.Context_Ok (Cx);

   --  A node over halves whose results are LE, LL (low) and HE, HL
   --  (high).
   function Node_Ok
     (C : Lt_Cell; LE, LL, HE, HL : CV.Value; Cx : CE.Context)
      return Boolean
   with Global => null, Pre => CE.Context_Ok (Cx);

   --  The cells the templates make.
   function Make_Leaf
     (Xr : Xor_Rec; VX : CV.Value; NE, NA : Not_Rec; VNA : CV.Value;
      TL : CE.Times_Rec; QEq, QLt : CV.Value) return Lt_Cell
   with Global => null,
        Post => CV.Same_Value (Eq (Make_Leaf'Result), QEq)
                and then CV.Same_Value (Lt (Make_Leaf'Result), QLt);

   procedure Lemma_Make_Leaf
     (Xr : Xor_Rec; VX : CV.Value; NE, NA : Not_Rec; VNA : CV.Value;
      TL : CE.Times_Rec; QEq, QLt : CV.Value; X, Y : CN.Value;
      Cx : CE.Context)
   with Global => null,
        Pre  => CE.Context_Ok (Cx)
                and then Xor_Ok (Xr, Widen (X), Widen (Y), VX, Cx)
                and then Not_Ok (NE, VX, QEq)
                and then Not_Ok (NA, Widen (X), VNA)
                and then And_Ok (TL, VNA, Widen (Y), QLt, Cx),
        Post => Leaf_Ok (Make_Leaf (Xr, VX, NE, NA, VNA, TL, QEq, QLt),
                         X, Y, Cx);

   function Make_Node
     (TE, TL : CE.Times_Rec; E0, L0, E1, L1, VT, QEq, QLt : CV.Value)
      return Lt_Cell
   with Global => null,
        Post => CV.Same_Value (Eq (Make_Node'Result), QEq)
                and then CV.Same_Value (Lt (Make_Node'Result), QLt);

   procedure Lemma_Make_Node
     (TE, TL : CE.Times_Rec; E0, L0, E1, L1, VT, QEq, QLt : CV.Value;
      Cx : CE.Context)
   with Global => null,
        Pre  => CE.Context_Ok (Cx)
                and then And_Ok (TE, E1, E0, QEq, Cx)
                and then And_Ok (TL, E1, L0, VT, Cx)
                and then Orx_Ok (L1, VT, QLt),
        Post => Node_Ok
                  (Make_Node (TE, TL, E0, L0, E1, L1, VT, QEq, QLt),
                   E0, L0, E1, L1, Cx);

   --  Node_Ok under the same values of the halves.
   procedure Lemma_Node_Cong
     (C : Lt_Cell; LE, LL, HE, HL, LE2, LL2, HE2, HL2 : CV.Value;
      Cx : CE.Context)
   with Global => null,
        Pre  => CE.Context_Ok (Cx) and then Node_Ok (C, LE, LL, HE, HL, Cx)
                and then CV.Same_Value (LE2, LE)
                and then CV.Same_Value (LL2, LL)
                and then CV.Same_Value (HE2, HE)
                and then CV.Same_Value (HL2, HL),
        Post => Node_Ok (C, LE2, LL2, HE2, HL2, Cx);

   --  The meaning at V of a leaf, and of a node from its halves'.
   procedure Lemma_Leaf_At
     (C : Lt_Cell; X, Y : CN.Value; Cx : CE.Context;
      V : SA.Element_Array)
   with Global => null,
        Pre  => CE.Context_Ok (Cx) and then Leaf_Ok (C, X, Y, Cx)
                and then Facts_At (Cx, V)
                and then CN.Model_Fits
                and then Is_B (CN.EvalV (X, V))
                and then Is_B (CN.EvalV (Y, V)),
        Post => CV.Model_Fits
                and then Is_B (CV.EvalV (Eq (C), V))
                and then B_Of (CV.EvalV (Eq (C), V))
                         = (B_Of (CN.EvalV (X, V))
                            = B_Of (CN.EvalV (Y, V)))
                and then Is_B (CV.EvalV (Lt (C), V))
                and then B_Of (CV.EvalV (Lt (C), V))
                         = (not B_Of (CN.EvalV (X, V))
                            and then B_Of (CN.EvalV (Y, V)));

   procedure Lemma_Node_At
     (C : Lt_Cell; LE, LL, HE, HL : CV.Value; Cx : CE.Context;
      V : SA.Element_Array)
   with Global => null,
        Pre  => CE.Context_Ok (Cx)
                and then Node_Ok (C, LE, LL, HE, HL, Cx)
                and then Facts_At (Cx, V)
                and then CV.Model_Fits
                and then Is_B (CV.EvalV (LE, V))
                and then Is_B (CV.EvalV (LL, V))
                and then Is_B (CV.EvalV (HE, V))
                and then Is_B (CV.EvalV (HL, V))
                and then not (B_Of (CV.EvalV (HL, V))
                              and then B_Of (CV.EvalV (HE, V))),
        Post => Is_B (CV.EvalV (Eq (C), V))
                and then B_Of (CV.EvalV (Eq (C), V))
                         = (B_Of (CV.EvalV (HE, V))
                            and then B_Of (CV.EvalV (LE, V)))
                and then Is_B (CV.EvalV (Lt (C), V))
                and then B_Of (CV.EvalV (Lt (C), V))
                         = (B_Of (CV.EvalV (HL, V))
                            or else (B_Of (CV.EvalV (HE, V))
                                     and then B_Of (CV.EvalV (LL, V))));

private
   pragma Annotate (GNATprove, Hide_Info, "Private_Part");

   type Lt_Cell is record
      X                  : Xor_Rec;
      VX, VNA            : CV.Value;
      NE, NA             : Not_Rec;
      TE, TL             : CE.Times_Rec;
      E0, L0, E1, L1, VT : CV.Value;
      Eq, Lt             : CV.Value;
   end record;

   No_Lt_Cell : constant Lt_Cell :=
     (X => No_Xor, NE | NA => No_Not, TE | TL => CE.No_Times,
      others => CV.Zero_Value);

   function Eq (C : Lt_Cell) return CV.Value is (C.Eq);
   function Lt (C : Lt_Cell) return CV.Value is (C.Lt);

   function Leaf_Ok
     (C : Lt_Cell; X, Y : CN.Value; Cx : CE.Context) return Boolean
   is (Xor_Ok (C.X, Widen (X), Widen (Y), C.VX, Cx)
       and then Not_Ok (C.NE, C.VX, C.Eq)
       and then Not_Ok (C.NA, Widen (X), C.VNA)
       and then And_Ok (C.TL, C.VNA, Widen (Y), C.Lt, Cx));

   function Node_Ok
     (C : Lt_Cell; LE, LL, HE, HL : CV.Value; Cx : CE.Context)
      return Boolean
   is (CV.Same_Value (LE, C.E0)
       and then CV.Same_Value (LL, C.L0)
       and then CV.Same_Value (HE, C.E1)
       and then CV.Same_Value (HL, C.L1)
       and then And_Ok (C.TE, C.E1, C.E0, C.Eq, Cx)
       and then And_Ok (C.TL, C.E1, C.L0, C.VT, Cx)
       and then Orx_Ok (C.L1, C.VT, C.Lt));

   function Make_Leaf
     (Xr : Xor_Rec; VX : CV.Value; NE, NA : Not_Rec; VNA : CV.Value;
      TL : CE.Times_Rec; QEq, QLt : CV.Value) return Lt_Cell
   is ((X => Xr, VX => VX, VNA => VNA, NE => NE, NA => NA,
        TE => CE.No_Times, TL => TL, Eq => QEq, Lt => QLt,
        others => CV.Zero_Value));

   function Make_Node
     (TE, TL : CE.Times_Rec; E0, L0, E1, L1, VT, QEq, QLt : CV.Value)
      return Lt_Cell
   is ((X => No_Xor, NE | NA => No_Not, TE => TE, TL => TL,
        E0 => E0, L0 => L0, E1 => E1, L1 => L1, VT => VT,
        Eq => QEq, Lt => QLt, VX | VNA => CV.Zero_Value));

end Catalogue_Sig.Lt_Cells;
