--  The cells of parity over P-256 (logic.h 1200 to 1211), in a unit of
--  their own for the reason of Catalogue_Sig.Lt_Cells: a node's cell
--  holds the record of a prime-field xor, which is large, and clients
--  see the cell as a private type whose private part is hidden from
--  them. A cell is read through Leaf_Ok, Node_Ok and the lemmas of its
--  meaning.
--
--  Nothing here is trusted. Ghost, proof only.
--
--  Proof status: Gold. Partition catalogue-sig.

pragma SPARK_Mode (On);

package Catalogue_Sig.Par_Cells with Ghost => Proof_Only is

   --  A leaf: the port's bit widened, no gate. A node: the xor of the
   --  results of its halves, lxor (lp, rp) with lp the low half.
   type Par_Cell is private;

   No_Par_Cell : constant Par_Cell;

   --  The result of the cell.
   function R (C : Par_Cell) return CV.Value with Global => null;

   --  A leaf on the bit X.
   function Leaf_Ok (C : Par_Cell; X : CN.Value) return Boolean
   with Global => null;

   --  A node over halves whose results are LR (low) and HR (high).
   function Node_Ok
     (C : Par_Cell; LR, HR : CV.Value; Cx : CE.Context) return Boolean
   with Global => null, Pre => CE.Context_Ok (Cx);

   --  The cells the templates make.
   function Make_Leaf (Q : CV.Value) return Par_Cell
   with Global => null,
        Post => CV.Same_Value (R (Make_Leaf'Result), Q);

   procedure Lemma_Make_Leaf (Q : CV.Value; X : CN.Value)
   with Global => null,
        Pre  => CV.Same_Value (Q, Widen (X)),
        Post => Leaf_Ok (Make_Leaf (Q), X);

   function Make_Node (Xr : Xor_Rec; R0, R1, Q : CV.Value) return Par_Cell
   with Global => null,
        Post => CV.Same_Value (R (Make_Node'Result), Q);

   procedure Lemma_Make_Node
     (Xr : Xor_Rec; R0, R1, Q : CV.Value; Cx : CE.Context)
   with Global => null,
        Pre  => CE.Context_Ok (Cx) and then Xor_Ok (Xr, R0, R1, Q, Cx),
        Post => Node_Ok (Make_Node (Xr, R0, R1, Q), R0, R1, Cx);

   --  Node_Ok under the same values of the halves.
   procedure Lemma_Node_Cong
     (C : Par_Cell; LR, HR, LR2, HR2 : CV.Value; Cx : CE.Context)
   with Global => null,
        Pre  => CE.Context_Ok (Cx) and then Node_Ok (C, LR, HR, Cx)
                and then CV.Same_Value (LR2, LR)
                and then CV.Same_Value (HR2, HR),
        Post => Node_Ok (C, LR2, HR2, Cx);

   --  The meaning at V of a leaf, and of a node from its halves'.
   procedure Lemma_Leaf_At (C : Par_Cell; X : CN.Value; V : SA.Element_Array)
   with Global => null,
        Pre  => Leaf_Ok (C, X) and then CN.Model_Fits
                and then Is_B (CN.EvalV (X, V)),
        Post => CV.Model_Fits
                and then Is_B (CV.EvalV (R (C), V))
                and then B_Of (CV.EvalV (R (C), V))
                         = B_Of (CN.EvalV (X, V));

   procedure Lemma_Node_At
     (C : Par_Cell; LR, HR : CV.Value; Cx : CE.Context;
      V : SA.Element_Array)
   with Global => null,
        Pre  => CE.Context_Ok (Cx) and then Node_Ok (C, LR, HR, Cx)
                and then Facts_At (Cx, V)
                and then CV.Model_Fits
                and then Is_B (CV.EvalV (LR, V))
                and then Is_B (CV.EvalV (HR, V)),
        Post => Is_B (CV.EvalV (R (C), V))
                and then B_Of (CV.EvalV (R (C), V))
                         = (B_Of (CV.EvalV (LR, V))
                            xor B_Of (CV.EvalV (HR, V)));

private
   pragma Annotate (GNATprove, Hide_Info, "Private_Part");

   type Par_Cell is record
      X          : Xor_Rec;
      R0, R1, R  : CV.Value;
   end record;

   No_Par_Cell : constant Par_Cell :=
     (X => No_Xor, others => CV.Zero_Value);

   function R (C : Par_Cell) return CV.Value is (C.R);

   function Leaf_Ok (C : Par_Cell; X : CN.Value) return Boolean
   is (CV.Same_Value (C.R, Widen (X)));

   function Node_Ok
     (C : Par_Cell; LR, HR : CV.Value; Cx : CE.Context) return Boolean
   is (CV.Same_Value (LR, C.R0)
       and then CV.Same_Value (HR, C.R1)
       and then Xor_Ok (C.X, C.R0, C.R1, C.R, Cx));

   function Make_Leaf (Q : CV.Value) return Par_Cell
   is ((X => No_Xor, R => Q, others => CV.Zero_Value));

   function Make_Node (Xr : Xor_Rec; R0, R1, Q : CV.Value) return Par_Cell
   is ((X => Xr, R0 => R0, R1 => R1, R => Q));

end Catalogue_Sig.Par_Cells;
