--  lt_reduce over P-256 (logic.h 1182 to 1197): the record of a
--  comparison as a table of cells, its predicate Lt_Ok, the lemmas that
--  build it as the templates run, and its meaning at values V where the
--  circuit's facts hold: the bits of A below those of B.
--
--  Nothing here is trusted. Ghost, proof only.
--
--  Proof status: Gold. Partition catalogue-sig.

pragma SPARK_Mode (On);

with Catalogue_Sig.Lt_Cells;
with Catalogue_Sig.Par_Cells;

package Catalogue_Sig.Compare with Ghost => Proof_Only is

   package LC renames Catalogue_Sig.Lt_Cells;
   package PC renames Catalogue_Sig.Par_Cells;

   ----------------------------------------------------------------
   --  lt_reduce, logic.h 1182 to 1197
   ----------------------------------------------------------------

   --  A comparison of the bits I0 .. I1 - 1 of A and B, by halves. The
   --  comparisons of the signature circuit are on 256 bits (r, s and the
   --  messages of the MAC against n), so a range is within 0 .. 256.
   --  The record of a call is a table with a cell for each range of its
   --  recursion, the cell of (I0, I1) at row I1, column I0; its
   --  predicate reads the cells of the ranges below it.
   subtype Red_Pos is Natural range 0 .. 256;

   function Mid (I0, I1 : Red_Pos) return Red_Pos is (I0 + (I1 - I0) / 2)
   with Global => null, Pre => I0 <= I1;

   --  A range of bits of both ports, not empty.
   function Ports_Ok (A, B : Bit_Vector; I0, I1 : Red_Pos) return Boolean
   is (I0 < I1 and then I0 >= A'First and then I0 >= B'First
       and then I1 - 1 <= A'Last and then I1 - 1 <= B'Last)
   with Global => null;

   --  The record of a call: the cell of (I0, I1) at row I1, column I0.
   type Lt_Row is array (Red_Pos) of LC.Lt_Cell;
   type Lt_Table is array (Red_Pos) of Lt_Row;

   function Lt_Set
     (R : Lt_Row; I : Red_Pos; C : LC.Lt_Cell) return Lt_Row
   is ([for J in Red_Pos => (if J = I then C else R (J))])
   with Global => null;

   --  The leaf and node conditions of the cell of (I0, I1) in a table.
   function Lt_Leaf_Ok
     (C : LC.Lt_Cell; X, Y : CN.Value; Cx : CE.Context) return Boolean
   is (LC.Leaf_Ok (C, X, Y, Cx))
   with Global => null, Pre => CE.Context_Ok (Cx);

   function Lt_Node_Ok
     (C, Lo, Hi : LC.Lt_Cell; Cx : CE.Context) return Boolean
   is (LC.Node_Ok (C, LC.Eq (Lo), LC.Lt (Lo), LC.Eq (Hi), LC.Lt (Hi), Cx))
   with Global => null, Pre => CE.Context_Ok (Cx);

   function Lt_Ok
     (Tb : Lt_Table; I0, I1 : Red_Pos; A, B : Bit_Vector; Cx : CE.Context)
      return Boolean
   is (if I1 = I0 + 1 then
         Lt_Leaf_Ok (Tb (I1) (I0), A (I0), B (I0), Cx)
       else
         Lt_Ok (Tb, I0, Mid (I0, I1), A, B, Cx)
         and then Lt_Ok (Tb, Mid (I0, I1), I1, A, B, Cx)
         and then Lt_Node_Ok (Tb (I1) (I0), Tb (Mid (I0, I1)) (I0),
                              Tb (I1) (Mid (I0, I1)), Cx))
   with Global => null,
        Pre => CE.Context_Ok (Cx) and then Ports_Ok (A, B, I0, I1),
        Subprogram_Variant => (Decreases => I1 - I0);

   --  One step of Lt_Ok.
   procedure Lemma_Lt_Step
     (Tb : Lt_Table; I0, I1 : Red_Pos; A, B : Bit_Vector; Cx : CE.Context)
   with Global => null,
        Pre  => CE.Context_Ok (Cx) and then Ports_Ok (A, B, I0, I1),
        Post =>
          Lt_Ok (Tb, I0, I1, A, B, Cx)
          = (if I1 = I0 + 1 then
               Lt_Leaf_Ok (Tb (I1) (I0), A (I0), B (I0), Cx)
             else
               Lt_Ok (Tb, I0, Mid (I0, I1), A, B, Cx)
               and then Lt_Ok (Tb, Mid (I0, I1), I1, A, B, Cx)
               and then Lt_Node_Ok (Tb (I1) (I0), Tb (Mid (I0, I1)) (I0),
                                    Tb (I1) (Mid (I0, I1)), Cx));

   function Lt_Merge
     (Lo, Hi : Lt_Table; I0, Im, I1 : Red_Pos; C : LC.Lt_Cell) return Lt_Table
   is ([for J in Red_Pos =>
          (if J <= Im then Lo (J)
           elsif J = I1 then Lt_Set (Hi (J), I0, C)
           else Hi (J))])
   with Global => null;

   procedure Lemma_Lt_Lo
     (Lo, Hi : Lt_Table; I0, Im, I1 : Red_Pos; C : LC.Lt_Cell;
      J0, J1 : Red_Pos; A, B : Bit_Vector; Cx : CE.Context)
   with Global => null,
        Pre  => CE.Context_Ok (Cx) and then Ports_Ok (A, B, J0, J1)
                and then J1 <= Im and then Im < I1,
        Post => (if Lt_Ok (Lo, J0, J1, A, B, Cx) then
                   Lt_Ok (Lt_Merge (Lo, Hi, I0, Im, I1, C), J0, J1, A, B,
                          Cx)),
        Subprogram_Variant => (Decreases => J1 - J0);

   procedure Lemma_Lt_Hi
     (Lo, Hi : Lt_Table; I0, Im, I1 : Red_Pos; C : LC.Lt_Cell;
      J0, J1 : Red_Pos; A, B : Bit_Vector; Cx : CE.Context)
   with Global => null,
        Pre  => CE.Context_Ok (Cx) and then Ports_Ok (A, B, J0, J1)
                and then I0 < Im and then Im <= J0 and then J1 <= I1,
        Post => (if Lt_Ok (Hi, J0, J1, A, B, Cx) then
                   Lt_Ok (Lt_Merge (Lo, Hi, I0, Im, I1, C), J0, J1, A, B,
                          Cx)),
        Subprogram_Variant => (Decreases => J1 - J0);

   --  The cells of the merged table that the proofs read, one lemma
   --  each, in a context without the recursion: in the second half's
   --  ranges the cells are those of Hi (row I1 changes only at column
   --  I0, below them); at the node, its cell is C and its halves' cells
   --  are those of Lo and Hi.
   procedure Lemma_Lt_Hi_Cells
     (Lo, Hi : Lt_Table; I0, Im, I1 : Red_Pos; C : LC.Lt_Cell;
      J0, J1 : Red_Pos; A, B : Bit_Vector; Cx : CE.Context)
   with Global => null,
        Pre  => CE.Context_Ok (Cx) and then Ports_Ok (A, B, J0, J1)
                and then I0 < Im and then Im <= J0 and then J1 <= I1,
        Post =>
          (if J1 = J0 + 1 then
             Lt_Leaf_Ok (Lt_Merge (Lo, Hi, I0, Im, I1, C) (J1) (J0),
                         A (J0), B (J0), Cx)
             = Lt_Leaf_Ok (Hi (J1) (J0), A (J0), B (J0), Cx)
           else
             Lt_Node_Ok
               (Lt_Merge (Lo, Hi, I0, Im, I1, C) (J1) (J0),
                Lt_Merge (Lo, Hi, I0, Im, I1, C) (Mid (J0, J1)) (J0),
                Lt_Merge (Lo, Hi, I0, Im, I1, C) (J1) (Mid (J0, J1)), Cx)
             = Lt_Node_Ok (Hi (J1) (J0), Hi (Mid (J0, J1)) (J0),
                           Hi (J1) (Mid (J0, J1)), Cx));

   procedure Lemma_Lt_Node_Cells
     (Lo, Hi : Lt_Table; I0, Im, I1 : Red_Pos; C : LC.Lt_Cell;
      Cx : CE.Context)
   with Global => null,
        Pre  => CE.Context_Ok (Cx) and then I0 < Im and then Im < I1,
        Post =>
          Lt_Node_Ok
            (Lt_Merge (Lo, Hi, I0, Im, I1, C) (I1) (I0),
             Lt_Merge (Lo, Hi, I0, Im, I1, C) (Im) (I0),
             Lt_Merge (Lo, Hi, I0, Im, I1, C) (I1) (Im), Cx)
          = Lt_Node_Ok (C, Lo (Im) (I0), Hi (I1) (Im), Cx)
          and then CV.Same_Value
                     (LC.Eq (Lt_Merge (Lo, Hi, I0, Im, I1, C) (I1) (I0)),
                      LC.Eq (C))
          and then CV.Same_Value
                     (LC.Lt (Lt_Merge (Lo, Hi, I0, Im, I1, C) (I1) (I0)),
                      LC.Lt (C));

   --  The table of a leaf: Tb with the cell C at (I0, I1).
   function Lt_Put
     (Tb : Lt_Table; I0, I1 : Red_Pos; C : LC.Lt_Cell) return Lt_Table
   is ([for J in Red_Pos =>
          (if J = I1 then Lt_Set (Tb (J), I0, C) else Tb (J))])
   with Global => null;

   --  The templates' last steps, out of the context of the run: a
   --  leaf, and a node from its halves.
   procedure Lemma_Lt_Leaf
     (Tb : Lt_Table; I0 : Red_Pos; C : LC.Lt_Cell; A, B : Bit_Vector;
      Cx : CE.Context)
   with Global => null,
        Pre  => CE.Context_Ok (Cx) and then I0 < Red_Pos'Last
                and then Ports_Ok (A, B, I0, I0 + 1),
        Post => (if Lt_Leaf_Ok (C, A (I0), B (I0), Cx) then
                   Lt_Ok (Lt_Put (Tb, I0, I0 + 1, C), I0, I0 + 1, A, B,
                          Cx))
                and then CV.Same_Value
                           (LC.Eq (Lt_Put (Tb, I0, I0 + 1, C) (I0 + 1) (I0)),
                            LC.Eq (C))
                and then CV.Same_Value
                           (LC.Lt (Lt_Put (Tb, I0, I0 + 1, C) (I0 + 1) (I0)),
                            LC.Lt (C));

   procedure Lemma_Lt_Node
     (Lo, Hi : Lt_Table; I0, Im, I1 : Red_Pos; C : LC.Lt_Cell;
      A, B : Bit_Vector; Cx : CE.Context)
   with Global => null,
        Pre  => CE.Context_Ok (Cx) and then Ports_Ok (A, B, I0, I1)
                and then I1 > I0 + 1 and then Im = Mid (I0, I1),
        Post => (if Lt_Ok (Lo, I0, Im, A, B, Cx)
                   and then Lt_Ok (Hi, Im, I1, A, B, Cx)
                   and then Lt_Node_Ok (C, Lo (Im) (I0), Hi (I1) (Im), Cx)
                 then
                   Lt_Ok (Lt_Merge (Lo, Hi, I0, Im, I1, C), I0, I1, A, B,
                          Cx))
                and then CV.Same_Value
                           (LC.Eq (Lt_Merge (Lo, Hi, I0, Im, I1, C) (I1) (I0)),
                            LC.Eq (C))
                and then CV.Same_Value
                           (LC.Lt (Lt_Merge (Lo, Hi, I0, Im, I1, C) (I1) (I0)),
                            LC.Lt (C));

   --  The meaning at V. Bits_At: the bits I0 .. I1 - 1 of A are bits.
   --  Eq_Of: A and B agree there. Lt_Of: A is below B there, read with
   --  bit I1 - 1 the most significant: at some K, a is 0 and b is 1, and
   --  above K they agree.
   function Bits_At
     (A : Bit_Vector; I0, I1 : Red_Pos; V : SA.Element_Array)
      return Boolean
   is (for all I in I0 .. I1 - 1 => Is_B (CN.EvalV (A (I), V)))
   with Global => null,
        Pre => CN.Model_Fits and then I0 >= A'First
               and then (if I0 < I1 then I1 - 1 <= A'Last);

   function Eq_Of
     (A, B : Bit_Vector; I0, I1 : Red_Pos; V : SA.Element_Array)
      return Boolean
   is (for all I in I0 .. I1 - 1 =>
         B_Of (CN.EvalV (A (I), V)) = B_Of (CN.EvalV (B (I), V)))
   with Global => null,
        Pre => CN.Model_Fits and then I0 >= A'First and then I0 >= B'First
               and then (if I0 < I1 then
                           I1 - 1 <= A'Last and then I1 - 1 <= B'Last);

   function Lt_At
     (A, B : Bit_Vector; K, I1 : Red_Pos; V : SA.Element_Array)
      return Boolean
   is (not B_Of (CN.EvalV (A (K), V)) and then B_Of (CN.EvalV (B (K), V))
       and then Eq_Of (A, B, K + 1, I1, V))
   with Global => null,
        Pre => CN.Model_Fits and then K < I1
               and then K >= A'First and then K >= B'First
               and then K <= A'Last and then K <= B'Last
               and then I1 - 1 <= A'Last and then I1 - 1 <= B'Last;

   function Lt_Of
     (A, B : Bit_Vector; I0, I1 : Red_Pos; V : SA.Element_Array)
      return Boolean
   is (for some K in I0 .. I1 - 1 => Lt_At (A, B, K, I1, V))
   with Global => null,
        Pre => CN.Model_Fits and then I0 >= A'First and then I0 >= B'First
               and then (if I0 < I1 then
                           I1 - 1 <= A'Last and then I1 - 1 <= B'Last);

   --  The step of a node of lt_reduce, on the meaning alone.
   procedure Lemma_Lt_Split
     (A, B : Bit_Vector; I0, Im, I1 : Red_Pos; V : SA.Element_Array)
   with Global => null,
        Pre  => CN.Model_Fits and then I0 < Im and then Im < I1
                and then Ports_Ok (A, B, I0, I1),
        Post => Lt_Of (A, B, I0, I1, V)
                = (Lt_Of (A, B, Im, I1, V)
                   or else (Eq_Of (A, B, Im, I1, V)
                            and then Lt_Of (A, B, I0, Im, V)))
                and then not (Lt_Of (A, B, Im, I1, V)
                              and then Eq_Of (A, B, Im, I1, V))
                and then Eq_Of (A, B, I0, I1, V)
                         = (Eq_Of (A, B, I0, Im, V)
                            and then Eq_Of (A, B, Im, I1, V));

   procedure Lemma_Lt_At
     (Tb : Lt_Table; I0, I1 : Red_Pos; A, B : Bit_Vector; Cx : CE.Context;
      V : SA.Element_Array)
   with Global => null,
        Pre  => CE.Context_Ok (Cx) and then Ports_Ok (A, B, I0, I1)
                and then Lt_Ok (Tb, I0, I1, A, B, Cx)
                and then Facts_At (Cx, V) and then CN.Model_Fits
                and then Bits_At (A, I0, I1, V)
                and then Bits_At (B, I0, I1, V),
        Post => CV.Model_Fits
                and then Is_B (CV.EvalV (LC.Eq (Tb (I1) (I0)), V))
                and then B_Of (CV.EvalV (LC.Eq (Tb (I1) (I0)), V))
                         = Eq_Of (A, B, I0, I1, V)
                and then Is_B (CV.EvalV (LC.Lt (Tb (I1) (I0)), V))
                and then B_Of (CV.EvalV (LC.Lt (Tb (I1) (I0)), V))
                         = Lt_Of (A, B, I0, I1, V),
        Subprogram_Variant => (Decreases => I1 - I0);

   ----------------------------------------------------------------
   --  parity, logic.h 1200 to 1211
   ----------------------------------------------------------------

   --  The parity of the bits I0 .. I1 - 1 of A, by halves, its record a
   --  table of cells as for lt_reduce. The empty range is the
   --  template's, not the table's.

   --  A range of bits of a port, not empty.
   function Port_Ok (A : Bit_Vector; I0, I1 : Red_Pos) return Boolean
   is (I0 < I1 and then I0 >= A'First and then I1 - 1 <= A'Last)
   with Global => null;

   --  The record of a call: the cell of (I0, I1) at row I1, column I0.
   type Par_Row is array (Red_Pos) of PC.Par_Cell;
   type Par_Table is array (Red_Pos) of Par_Row;

   function Par_Set
     (R : Par_Row; I : Red_Pos; C : PC.Par_Cell) return Par_Row
   is ([for J in Red_Pos => (if J = I then C else R (J))])
   with Global => null;

   --  The leaf and node conditions of the cell of (I0, I1) in a table.
   function Par_Leaf_Ok (C : PC.Par_Cell; X : CN.Value) return Boolean
   is (PC.Leaf_Ok (C, X))
   with Global => null;

   function Par_Node_Ok
     (C, Lo, Hi : PC.Par_Cell; Cx : CE.Context) return Boolean
   is (PC.Node_Ok (C, PC.R (Lo), PC.R (Hi), Cx))
   with Global => null, Pre => CE.Context_Ok (Cx);

   function Par_Ok
     (Tb : Par_Table; I0, I1 : Red_Pos; A : Bit_Vector; Cx : CE.Context)
      return Boolean
   is (if I1 = I0 + 1 then
         Par_Leaf_Ok (Tb (I1) (I0), A (I0))
       else
         Par_Ok (Tb, I0, Mid (I0, I1), A, Cx)
         and then Par_Ok (Tb, Mid (I0, I1), I1, A, Cx)
         and then Par_Node_Ok (Tb (I1) (I0), Tb (Mid (I0, I1)) (I0),
                              Tb (I1) (Mid (I0, I1)), Cx))
   with Global => null,
        Pre => CE.Context_Ok (Cx) and then Port_Ok (A, I0, I1),
        Subprogram_Variant => (Decreases => I1 - I0);

   --  One step of Par_Ok.
   procedure Lemma_Par_Step
     (Tb : Par_Table; I0, I1 : Red_Pos; A : Bit_Vector; Cx : CE.Context)
   with Global => null,
        Pre  => CE.Context_Ok (Cx) and then Port_Ok (A, I0, I1),
        Post =>
          Par_Ok (Tb, I0, I1, A, Cx)
          = (if I1 = I0 + 1 then
               Par_Leaf_Ok (Tb (I1) (I0), A (I0))
             else
               Par_Ok (Tb, I0, Mid (I0, I1), A, Cx)
               and then Par_Ok (Tb, Mid (I0, I1), I1, A, Cx)
               and then Par_Node_Ok (Tb (I1) (I0), Tb (Mid (I0, I1)) (I0),
                                    Tb (I1) (Mid (I0, I1)), Cx));

   function Par_Merge
     (Lo, Hi : Par_Table; I0, Im, I1 : Red_Pos; C : PC.Par_Cell)
      return Par_Table
   is ([for J in Red_Pos =>
          (if J <= Im then Lo (J)
           elsif J = I1 then Par_Set (Hi (J), I0, C)
           else Hi (J))])
   with Global => null;

   procedure Lemma_Par_Lo
     (Lo, Hi : Par_Table; I0, Im, I1 : Red_Pos; C : PC.Par_Cell;
      J0, J1 : Red_Pos; A : Bit_Vector; Cx : CE.Context)
   with Global => null,
        Pre  => CE.Context_Ok (Cx) and then Port_Ok (A, J0, J1)
                and then J1 <= Im and then Im < I1,
        Post => (if Par_Ok (Lo, J0, J1, A, Cx) then
                   Par_Ok (Par_Merge (Lo, Hi, I0, Im, I1, C), J0, J1, A,
                          Cx)),
        Subprogram_Variant => (Decreases => J1 - J0);

   procedure Lemma_Par_Hi
     (Lo, Hi : Par_Table; I0, Im, I1 : Red_Pos; C : PC.Par_Cell;
      J0, J1 : Red_Pos; A : Bit_Vector; Cx : CE.Context)
   with Global => null,
        Pre  => CE.Context_Ok (Cx) and then Port_Ok (A, J0, J1)
                and then I0 < Im and then Im <= J0 and then J1 <= I1,
        Post => (if Par_Ok (Hi, J0, J1, A, Cx) then
                   Par_Ok (Par_Merge (Lo, Hi, I0, Im, I1, C), J0, J1, A,
                          Cx)),
        Subprogram_Variant => (Decreases => J1 - J0);

   --  The cells of the merged table that the proofs read, one lemma
   --  each, in a context without the recursion: in the second half's
   --  ranges the cells are those of Hi (row I1 changes only at column
   --  I0, below them); at the node, its cell is C and its halves' cells
   --  are those of Lo and Hi.
   procedure Lemma_Par_Hi_Cells
     (Lo, Hi : Par_Table; I0, Im, I1 : Red_Pos; C : PC.Par_Cell;
      J0, J1 : Red_Pos; A : Bit_Vector; Cx : CE.Context)
   with Global => null,
        Pre  => CE.Context_Ok (Cx) and then Port_Ok (A, J0, J1)
                and then I0 < Im and then Im <= J0 and then J1 <= I1,
        Post =>
          (if J1 = J0 + 1 then
             Par_Leaf_Ok (Par_Merge (Lo, Hi, I0, Im, I1, C) (J1) (J0),
                         A (J0))
             = Par_Leaf_Ok (Hi (J1) (J0), A (J0))
           else
             Par_Node_Ok
               (Par_Merge (Lo, Hi, I0, Im, I1, C) (J1) (J0),
                Par_Merge (Lo, Hi, I0, Im, I1, C) (Mid (J0, J1)) (J0),
                Par_Merge (Lo, Hi, I0, Im, I1, C) (J1) (Mid (J0, J1)), Cx)
             = Par_Node_Ok (Hi (J1) (J0), Hi (Mid (J0, J1)) (J0),
                           Hi (J1) (Mid (J0, J1)), Cx));

   procedure Lemma_Par_Node_Cells
     (Lo, Hi : Par_Table; I0, Im, I1 : Red_Pos; C : PC.Par_Cell;
      Cx : CE.Context)
   with Global => null,
        Pre  => CE.Context_Ok (Cx) and then I0 < Im and then Im < I1,
        Post =>
          Par_Node_Ok
            (Par_Merge (Lo, Hi, I0, Im, I1, C) (I1) (I0),
             Par_Merge (Lo, Hi, I0, Im, I1, C) (Im) (I0),
             Par_Merge (Lo, Hi, I0, Im, I1, C) (I1) (Im), Cx)
          = Par_Node_Ok (C, Lo (Im) (I0), Hi (I1) (Im), Cx)
          and then CV.Same_Value
                     (PC.R (Par_Merge (Lo, Hi, I0, Im, I1, C) (I1) (I0)),
                      PC.R (C));

   --  The table of a leaf: Tb with the cell C at (I0, I1).
   function Par_Put
     (Tb : Par_Table; I0, I1 : Red_Pos; C : PC.Par_Cell) return Par_Table
   is ([for J in Red_Pos =>
          (if J = I1 then Par_Set (Tb (J), I0, C) else Tb (J))])
   with Global => null;

   --  The templates' last steps, out of the context of the run: a
   --  leaf, and a node from its halves.
   procedure Lemma_Par_Leaf
     (Tb : Par_Table; I0 : Red_Pos; C : PC.Par_Cell; A : Bit_Vector;
      Cx : CE.Context)
   with Global => null,
        Pre  => CE.Context_Ok (Cx) and then I0 < Red_Pos'Last
                and then Port_Ok (A, I0, I0 + 1),
        Post => (if Par_Leaf_Ok (C, A (I0)) then
                   Par_Ok (Par_Put (Tb, I0, I0 + 1, C), I0, I0 + 1, A,
                          Cx))
                and then CV.Same_Value
                           (PC.R (Par_Put (Tb, I0, I0 + 1, C) (I0 + 1) (I0)),
                            PC.R (C));

   procedure Lemma_Par_Node
     (Lo, Hi : Par_Table; I0, Im, I1 : Red_Pos; C : PC.Par_Cell;
      A : Bit_Vector; Cx : CE.Context)
   with Global => null,
        Pre  => CE.Context_Ok (Cx) and then Port_Ok (A, I0, I1)
                and then I1 > I0 + 1 and then Im = Mid (I0, I1),
        Post => (if Par_Ok (Lo, I0, Im, A, Cx)
                   and then Par_Ok (Hi, Im, I1, A, Cx)
                   and then Par_Node_Ok (C, Lo (Im) (I0), Hi (I1) (Im), Cx)
                 then
                   Par_Ok (Par_Merge (Lo, Hi, I0, Im, I1, C), I0, I1, A,
                          Cx))
                and then CV.Same_Value
                           (PC.R (Par_Merge (Lo, Hi, I0, Im, I1, C) (I1) (I0)),
                            PC.R (C));

   --  The meaning at V: the xor of the bits I0 .. I1 - 1 of A, False
   --  when there are none.
   function Par_Of
     (A : Bit_Vector; I0, I1 : Red_Pos; V : SA.Element_Array)
      return Boolean
   is (if I1 <= I0 then False
       else Par_Of (A, I0, I1 - 1, V) xor B_Of (CN.EvalV (A (I1 - 1), V)))
   with Global => null,
        Pre => CN.Model_Fits and then I0 >= A'First
               and then (if I0 < I1 then I1 - 1 <= A'Last),
        Subprogram_Variant => (Decreases => I1);

   --  The parity of a range is the xor of its parts'.
   procedure Lemma_Par_Split
     (A : Bit_Vector; I0, Im, I1 : Red_Pos; V : SA.Element_Array)
   with Global => null,
        Pre  => CN.Model_Fits and then I0 <= Im and then Im <= I1
                and then I0 >= A'First
                and then (if I0 < I1 then I1 - 1 <= A'Last),
        Post => Par_Of (A, I0, I1, V)
                = (Par_Of (A, I0, Im, V) xor Par_Of (A, Im, I1, V)),
        Subprogram_Variant => (Decreases => I1 - Im);

   procedure Lemma_Par_At
     (Tb : Par_Table; I0, I1 : Red_Pos; A : Bit_Vector; Cx : CE.Context;
      V : SA.Element_Array)
   with Global => null,
        Pre  => CE.Context_Ok (Cx) and then Port_Ok (A, I0, I1)
                and then Par_Ok (Tb, I0, I1, A, Cx)
                and then Facts_At (Cx, V) and then CN.Model_Fits
                and then Bits_At (A, I0, I1, V),
        Post => CV.Model_Fits
                and then Is_B (CV.EvalV (PC.R (Tb (I1) (I0)), V))
                and then B_Of (CV.EvalV (PC.R (Tb (I1) (I0)), V))
                         = Par_Of (A, I0, I1, V),
        Subprogram_Variant => (Decreases => I1 - I0);

end Catalogue_Sig.Compare;
