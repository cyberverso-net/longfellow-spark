--  The catalogue's check of the rest of the registered hash circuit
--  (ADR 0099): the gadgets of assert_valid_hash_mdoc after the hash
--  (lib/circuits/mdoc/mdoc_hash.h 202 to 276) and the MAC
--  (lib/circuits/mac/mac_circuit.h), as a second run on the engine of
--  Catalogue_Hash, after its run.
--
--  The second run checks five check_index, the two dates, the device
--  key, the value digests, the item's fields and the MAC, in upstream's
--  order at 0d92f80c, the order in which scripts/bindings.py writes the
--  rest of the certificate's section (required_mso). It takes the bits
--  of the length that the first run hands out (Lb), and reads
--  Catalogue_Hash.Shape without writing it.
--
--  Nothing here is trusted. A template that misstated upstream's code
--  would make the check refuse the registered circuit; it could not
--  make a false statement about the circuit (ADR 0099, point 6).
--
--  Proof status: free of run-time errors (Silver), and Check's
--  postcondition, the first run's witness on acceptance. The records of
--  the second run and its theorem are added by the rest of block 5.
--  Partition catalogue.

pragma SPARK_Mode (On);

with Bytes;
with Circuit_Certificates;
with Circuit_Check_GF2_128;
with Circuit_Checker_GF2_128;
with Catalogue_Engine_GF2_128;
with Catalogue_Hash;
with Packed_Circuits_GF2_128;
with Sumcheck_Algebra_GF2_128;
with Proof_Levels;

package Catalogue_Mso is

   package CC renames Circuit_Certificates;
   package CK renames Circuit_Checker_GF2_128;
   package CE renames Catalogue_Engine_GF2_128;
   package CH renames Catalogue_Hash;
   package PC renames Packed_Circuits_GF2_128;
   package SA renames Sumcheck_Algebra_GF2_128;
   use type CE.Status;
   use type CH.Status;

   --  The layout of the inputs the second run reads: the positions of
   --  Mdoc_Relation.Hash, which is ghost, copied for the run. Public
   --  inputs from 0, private ones from CH.Public_Count.
   X_Value         : constant := 257;
   X_Id_Len        : constant := 769;
   X_Value_Len     : constant := 777;
   X_Now           : constant := 785;
   X_Av            : constant := 951;
   W_Dpk_X         : constant := 256;
   W_Dpk_Y         : constant := 512;
   W_Valid_Until   : constant := 80_004;
   W_Device_Key    : constant := 80_016;
   W_Value_Digests : constant := 80_028;
   W_Slots         : constant := 84_068;
   W_Slot_Lengths  : constant := 84_104;
   W_Perm          : constant := 84_152;

   --  The subfield boundary of the registered circuit: the public
   --  inputs and the private ones before the MAC's pads (ADR 0099,
   --  point 10).
   Subfield_Boundary : constant := CH.Public_Count + CH.W_Pads;

   -------------------------------------------------------------------
   --  The records of the second run (ghost, at the level Proof_Only:
   --  never compiled), and what they mean at the values V of an
   --  evaluation.
   -------------------------------------------------------------------

   package CVG renames CH.CVG;
   use type CVG.Value;
   package CPG renames CH.CPG;

   --  A place (ADR 0099, point 6) at V: where the point was made and
   --  closes, the variable has the value of the expression; otherwise
   --  the value is unchanged. The engine's own lemma, restated.
   procedure Lemma_Place_At
     (Pl : CE.Place_Rec; Cx : CE.Context; V : SA.Element_Array)
   with Ghost => Proof_Only, Global => null,
        Pre  => CE.Context_Ok (Cx) and then CVG.Model_Fits
                and then CE.Place_Ok (Pl, Cx)
                and then CH.Facts_At (Cx, V),
        Post => SA.Same (CVG.EvalV (Pl.After, V), CVG.EvalV (Pl.Before, V));

   --  Equal values have the same terms.
   procedure Lemma_Same_Value_Eq (A, B : CVG.Value)
   with Ghost => Proof_Only, Global => null,
        Pre  => A = B,
        Post => CVG.Same_Value (A, B);

   --  A value has its own terms.
   procedure Lemma_Same_Value_Refl (A : CVG.Value)
   with Ghost => Proof_Only, Global => null,
        Post => CVG.Same_Value (A, A);

   --  A place not made is right when it keeps its value.
   procedure Lemma_Place_None (Pl : CE.Place_Rec; Cx : CE.Context)
   with Ghost => Proof_Only, Global => null,
        Pre  => CE.Context_Ok (Cx)
                and then (if not Pl.Made then Pl.After = Pl.Before),
        Post => (if not Pl.Made then CE.Place_Ok (Pl, Cx));

   --  Bits equal to the input variables from Pos have their terms.
   procedure Lemma_Same_Vars (Ix : CH.Bit_Vector; Pos : Natural)
   with Ghost => Proof_Only, Global => null,
        Pre  => Ix'First = 0 and then Ix'Last = 11
                and then Pos <= Natural'Last - CH.Public_Count - 12
                and then
                (for all J in 0 .. 11 =>
                   Ix (J) = CVG.Var (CH.Public_Count + Pos + J)),
        Post => (for all J in 0 .. 11 =>
                   CVG.Same_Value
                     (Ix (J), CVG.Var (CH.Public_Count + Pos + J)));

   --  lt_reduce over up to 160 bits (check_index's 12, Memcmp::leq's
   --  160), as Catalogue_Hash's Lt_Table over 8, with the leaf's place:
   --  a leaf is a + b, placed, then eq = lnot of it and lt = land (lnot
   --  (a), b); a node eq = land (eq1, eq0), lt = lor_exclusive (lt1,
   --  land (eq1, lt0)). The table is indexed by the range's ends, I1
   --  then I0.
   subtype Wide_Pos is Natural range 0 .. 160;

   function Wmid (I0, I1 : Wide_Pos) return Wide_Pos is (I0 + (I1 - I0) / 2)
   with Ghost => Proof_Only, Global => null, Pre => I0 <= I1;

   --  A range of bits of both ports, not empty.
   function Wports_Ok (A, B : CH.Bit_Vector; I0, I1 : Wide_Pos)
     return Boolean
   is (I0 < I1 and then I0 >= A'First and then I0 >= B'First
       and then I1 - 1 <= A'Last and then I1 - 1 <= B'Last)
   with Ghost => Proof_Only, Global => null;

   type Wlt_Cell is record
      VX, VNA            : CVG.Value;
      PL                 : CE.Place_Rec;
      NE, NA             : CH.Not_Rec;
      TE, TL             : CE.Times_Rec;
      E0, L0, E1, L1, VT : CVG.Value;
      Eq, Lt             : CVG.Value;
   end record;

   type Wlt_Row is array (Wide_Pos) of Wlt_Cell;
   type Wlt_Table is array (Wide_Pos) of Wlt_Row;

   function Wlt_Set (R : Wlt_Row; I : Wide_Pos; C : Wlt_Cell) return Wlt_Row
   is ([for J in Wide_Pos => (if J = I then C else R (J))])
   with Ghost => Proof_Only, Global => null;

   function Wlt_Leaf_Ok
     (C : Wlt_Cell; X, Y : CVG.Value; Cx : CE.Context) return Boolean
   is (CH.Xor_Ok (X, Y, C.VX)
       and then CVG.Same_Value (C.PL.Before, C.VX)
       and then CE.Place_Ok (C.PL, Cx)
       and then CH.Not_Ok (C.NE, C.PL.After, C.Eq)
       and then CH.Not_Ok (C.NA, X, C.VNA)
       and then CH.And_Ok (C.TL, C.VNA, Y, C.Lt, Cx))
   with Ghost => Proof_Only, Global => null, Pre => CE.Context_Ok (Cx);

   function Wlt_Node_Ok
     (C, Lo, Hi : Wlt_Cell; Cx : CE.Context) return Boolean
   is (CVG.Same_Value (Lo.Eq, C.E0)
       and then CVG.Same_Value (Lo.Lt, C.L0)
       and then CVG.Same_Value (Hi.Eq, C.E1)
       and then CVG.Same_Value (Hi.Lt, C.L1)
       and then CH.And_Ok (C.TE, C.E1, C.E0, C.Eq, Cx)
       and then CH.And_Ok (C.TL, C.E1, C.L0, C.VT, Cx)
       and then CH.Xor_Ok (C.L1, C.VT, C.Lt))
   with Ghost => Proof_Only, Global => null, Pre => CE.Context_Ok (Cx);

   function Wlt_Ok
     (Tb : Wlt_Table; I0, I1 : Wide_Pos; A, B : CH.Bit_Vector;
      Cx : CE.Context) return Boolean
   is (if I1 = I0 + 1 then
         Wlt_Leaf_Ok (Tb (I1) (I0), A (I0), B (I0), Cx)
       else
         Wlt_Ok (Tb, I0, Wmid (I0, I1), A, B, Cx)
         and then Wlt_Ok (Tb, Wmid (I0, I1), I1, A, B, Cx)
         and then Wlt_Node_Ok (Tb (I1) (I0), Tb (Wmid (I0, I1)) (I0),
                               Tb (I1) (Wmid (I0, I1)), Cx))
   with Ghost => Proof_Only, Global => null,
        Pre => CE.Context_Ok (Cx) and then Wports_Ok (A, B, I0, I1),
        Subprogram_Variant => (Decreases => I1 - I0);

   --  One step of Wlt_Ok.
   procedure Lemma_Wlt_Step
     (Tb : Wlt_Table; I0, I1 : Wide_Pos; A, B : CH.Bit_Vector;
      Cx : CE.Context)
   with Ghost => Proof_Only, Global => null,
        Pre  => CE.Context_Ok (Cx) and then Wports_Ok (A, B, I0, I1),
        Post =>
          Wlt_Ok (Tb, I0, I1, A, B, Cx)
          = (if I1 = I0 + 1 then
               Wlt_Leaf_Ok (Tb (I1) (I0), A (I0), B (I0), Cx)
             else
               Wlt_Ok (Tb, I0, Wmid (I0, I1), A, B, Cx)
               and then Wlt_Ok (Tb, Wmid (I0, I1), I1, A, B, Cx)
               and then Wlt_Node_Ok (Tb (I1) (I0), Tb (Wmid (I0, I1)) (I0),
                                     Tb (I1) (Wmid (I0, I1)), Cx));

   --  The table after a node: the low half's rows from Lo, the high
   --  half's from Hi, the node's cell C.
   function Wlt_Merge
     (Lo, Hi : Wlt_Table; I0, Im, I1 : Wide_Pos; C : Wlt_Cell)
      return Wlt_Table
   is ([for J in Wide_Pos =>
          (if J <= Im then Lo (J)
           elsif J = I1 then Wlt_Set (Hi (J), I0, C)
           else Hi (J))])
   with Ghost => Proof_Only, Global => null;

   procedure Lemma_Wlt_Lo
     (Lo, Hi : Wlt_Table; I0, Im, I1 : Wide_Pos; C : Wlt_Cell;
      J0, J1 : Wide_Pos; A, B : CH.Bit_Vector; Cx : CE.Context)
   with Ghost => Proof_Only, Global => null,
        Pre  => CE.Context_Ok (Cx) and then Wports_Ok (A, B, J0, J1)
                and then J1 <= Im and then Im < I1,
        Post => (if Wlt_Ok (Lo, J0, J1, A, B, Cx) then
                   Wlt_Ok (Wlt_Merge (Lo, Hi, I0, Im, I1, C), J0, J1, A, B,
                           Cx)),
        Subprogram_Variant => (Decreases => J1 - J0);

   procedure Lemma_Wlt_Hi
     (Lo, Hi : Wlt_Table; I0, Im, I1 : Wide_Pos; C : Wlt_Cell;
      J0, J1 : Wide_Pos; A, B : CH.Bit_Vector; Cx : CE.Context)
   with Ghost => Proof_Only, Global => null,
        Pre  => CE.Context_Ok (Cx) and then Wports_Ok (A, B, J0, J1)
                and then I0 < Im and then Im <= J0 and then J1 <= I1,
        Post => (if Wlt_Ok (Hi, J0, J1, A, B, Cx) then
                   Wlt_Ok (Wlt_Merge (Lo, Hi, I0, Im, I1, C), J0, J1, A, B,
                           Cx)),
        Subprogram_Variant => (Decreases => J1 - J0);

   --  The cells of the merged table that the proofs read, one lemma
   --  for a leaf and one for a node, below the middle and above it.
   procedure Lemma_Wlt_Lo_Leaf
     (Lo, Hi : Wlt_Table; I0, Im, I1 : Wide_Pos; C : Wlt_Cell;
      J0, J1 : Wide_Pos; A, B : CH.Bit_Vector; Cx : CE.Context)
   with Ghost => Proof_Only, Global => null,
        Pre  => CE.Context_Ok (Cx) and then Wports_Ok (A, B, J0, J1)
                and then J1 <= Im and then Im < I1 and then J1 = J0 + 1,
        Post =>
          Wlt_Leaf_Ok (Wlt_Merge (Lo, Hi, I0, Im, I1, C) (J1) (J0), A (J0), B (J0), Cx)
          = Wlt_Leaf_Ok (Lo (J1) (J0), A (J0), B (J0), Cx);

   procedure Lemma_Wlt_Lo_Node
     (Lo, Hi : Wlt_Table; I0, Im, I1 : Wide_Pos; C : Wlt_Cell;
      J0, J1 : Wide_Pos; A, B : CH.Bit_Vector; Cx : CE.Context)
   with Ghost => Proof_Only, Global => null,
        Pre  => CE.Context_Ok (Cx) and then Wports_Ok (A, B, J0, J1)
                and then J1 <= Im and then Im < I1 and then J1 > J0 + 1,
        Post =>
          Wlt_Node_Ok
            (Wlt_Merge (Lo, Hi, I0, Im, I1, C) (J1) (J0),
             Wlt_Merge (Lo, Hi, I0, Im, I1, C) (Wmid (J0, J1)) (J0),
             Wlt_Merge (Lo, Hi, I0, Im, I1, C) (J1) (Wmid (J0, J1)), Cx)
          = Wlt_Node_Ok (Lo (J1) (J0), Lo (Wmid (J0, J1)) (J0),
                         Lo (J1) (Wmid (J0, J1)), Cx);

   procedure Lemma_Wlt_Hi_Leaf
     (Lo, Hi : Wlt_Table; I0, Im, I1 : Wide_Pos; C : Wlt_Cell;
      J0, J1 : Wide_Pos; A, B : CH.Bit_Vector; Cx : CE.Context)
   with Ghost => Proof_Only, Global => null,
        Pre  => CE.Context_Ok (Cx) and then Wports_Ok (A, B, J0, J1)
                and then I0 < Im and then Im <= J0 and then J1 <= I1
                and then J1 = J0 + 1,
        Post =>
          Wlt_Leaf_Ok (Wlt_Merge (Lo, Hi, I0, Im, I1, C) (J1) (J0), A (J0), B (J0), Cx)
          = Wlt_Leaf_Ok (Hi (J1) (J0), A (J0), B (J0), Cx);

   procedure Lemma_Wlt_Hi_Node
     (Lo, Hi : Wlt_Table; I0, Im, I1 : Wide_Pos; C : Wlt_Cell;
      J0, J1 : Wide_Pos; A, B : CH.Bit_Vector; Cx : CE.Context)
   with Ghost => Proof_Only, Global => null,
        Pre  => CE.Context_Ok (Cx) and then Wports_Ok (A, B, J0, J1)
                and then I0 < Im and then Im <= J0 and then J1 <= I1
                and then J1 > J0 + 1,
        Post =>
          Wlt_Node_Ok
            (Wlt_Merge (Lo, Hi, I0, Im, I1, C) (J1) (J0),
             Wlt_Merge (Lo, Hi, I0, Im, I1, C) (Wmid (J0, J1)) (J0),
             Wlt_Merge (Lo, Hi, I0, Im, I1, C) (J1) (Wmid (J0, J1)), Cx)
          = Wlt_Node_Ok (Hi (J1) (J0), Hi (Wmid (J0, J1)) (J0),
                         Hi (J1) (Wmid (J0, J1)), Cx);

   procedure Lemma_Wlt_Node_Cells
     (Lo, Hi : Wlt_Table; I0, Im, I1 : Wide_Pos; C : Wlt_Cell;
      Cx : CE.Context)
   with Ghost => Proof_Only, Global => null,
        Pre  => CE.Context_Ok (Cx) and then I0 < Im and then Im < I1,
        Post =>
          Wlt_Node_Ok
            (Wlt_Merge (Lo, Hi, I0, Im, I1, C) (I1) (I0),
             Wlt_Merge (Lo, Hi, I0, Im, I1, C) (Im) (I0),
             Wlt_Merge (Lo, Hi, I0, Im, I1, C) (I1) (Im), Cx)
          = Wlt_Node_Ok (C, Lo (Im) (I0), Hi (I1) (Im), Cx)
          and then CVG.Same_Value
                     (Wlt_Merge (Lo, Hi, I0, Im, I1, C) (I1) (I0).Eq, C.Eq)
          and then CVG.Same_Value
                     (Wlt_Merge (Lo, Hi, I0, Im, I1, C) (I1) (I0).Lt, C.Lt);

   --  The table of a leaf: Tb with the cell C at (I0, I1).
   function Wlt_Put
     (Tb : Wlt_Table; I0, I1 : Wide_Pos; C : Wlt_Cell) return Wlt_Table
   is ([for J in Wide_Pos =>
          (if J = I1 then Wlt_Set (Tb (J), I0, C) else Tb (J))])
   with Ghost => Proof_Only, Global => null;

   --  The template's last steps: a leaf, and a node from its halves.
   procedure Lemma_Wlt_Leaf
     (Tb : Wlt_Table; I0 : Wide_Pos; C : Wlt_Cell; A, B : CH.Bit_Vector;
      Cx : CE.Context)
   with Ghost => Proof_Only, Global => null,
        Pre  => CE.Context_Ok (Cx) and then I0 < Wide_Pos'Last
                and then Wports_Ok (A, B, I0, I0 + 1),
        Post => (if Wlt_Leaf_Ok (C, A (I0), B (I0), Cx) then
                   Wlt_Ok (Wlt_Put (Tb, I0, I0 + 1, C), I0, I0 + 1, A, B,
                           Cx))
                and then CVG.Same_Value
                           (Wlt_Put (Tb, I0, I0 + 1, C) (I0 + 1) (I0).Eq,
                            C.Eq)
                and then CVG.Same_Value
                           (Wlt_Put (Tb, I0, I0 + 1, C) (I0 + 1) (I0).Lt,
                            C.Lt);

   procedure Lemma_Wlt_Node
     (Lo, Hi : Wlt_Table; I0, Im, I1 : Wide_Pos; C : Wlt_Cell;
      A, B : CH.Bit_Vector; Cx : CE.Context)
   with Ghost => Proof_Only, Global => null,
        Pre  => CE.Context_Ok (Cx) and then Wports_Ok (A, B, I0, I1)
                and then I1 > I0 + 1 and then Im = Wmid (I0, I1),
        Post => (if Wlt_Ok (Lo, I0, Im, A, B, Cx)
                   and then Wlt_Ok (Hi, Im, I1, A, B, Cx)
                   and then Wlt_Node_Ok (C, Lo (Im) (I0), Hi (I1) (Im), Cx)
                 then
                   Wlt_Ok (Wlt_Merge (Lo, Hi, I0, Im, I1, C), I0, I1, A, B,
                           Cx))
                and then CVG.Same_Value
                           (Wlt_Merge (Lo, Hi, I0, Im, I1, C) (I1) (I0).Eq,
                            C.Eq)
                and then CVG.Same_Value
                           (Wlt_Merge (Lo, Hi, I0, Im, I1, C) (I1) (I0).Lt,
                            C.Lt);

   --  The meaning at V, as Catalogue_Hash's: Wbits_At, the bits I0 ..
   --  I1 - 1 of A are bits; Weq_Of, A and B agree there; Wlt_Of, A is
   --  below B there, bit I1 - 1 the most significant.
   function Wbits_At
     (A : CH.Bit_Vector; I0, I1 : Wide_Pos; V : SA.Element_Array)
      return Boolean
   is (for all I in I0 .. I1 - 1 => CH.Is_B (CVG.EvalV (A (I), V)))
   with Ghost => Proof_Only, Global => null,
        Pre => CVG.Model_Fits and then I0 >= A'First
               and then (if I0 < I1 then I1 - 1 <= A'Last);

   function Weq_Of
     (A, B : CH.Bit_Vector; I0, I1 : Wide_Pos; V : SA.Element_Array)
      return Boolean
   is (for all I in I0 .. I1 - 1 =>
         CH.B_Of (CVG.EvalV (A (I), V)) = CH.B_Of (CVG.EvalV (B (I), V)))
   with Ghost => Proof_Only, Global => null,
        Pre => CVG.Model_Fits and then I0 >= A'First and then I0 >= B'First
               and then (if I0 < I1 then
                           I1 - 1 <= A'Last and then I1 - 1 <= B'Last);

   function Wlt_At
     (A, B : CH.Bit_Vector; K, I1 : Wide_Pos; V : SA.Element_Array)
      return Boolean
   is (not CH.B_Of (CVG.EvalV (A (K), V))
       and then CH.B_Of (CVG.EvalV (B (K), V))
       and then Weq_Of (A, B, K + 1, I1, V))
   with Ghost => Proof_Only, Global => null,
        Pre => CVG.Model_Fits and then K < I1
               and then K >= A'First and then K >= B'First
               and then K <= A'Last and then K <= B'Last
               and then I1 - 1 <= A'Last and then I1 - 1 <= B'Last;

   function Wlt_Of
     (A, B : CH.Bit_Vector; I0, I1 : Wide_Pos; V : SA.Element_Array)
      return Boolean
   is (for some K in I0 .. I1 - 1 => Wlt_At (A, B, K, I1, V))
   with Ghost => Proof_Only, Global => null,
        Pre => CVG.Model_Fits and then I0 >= A'First and then I0 >= B'First
               and then (if I0 < I1 then
                           I1 - 1 <= A'Last and then I1 - 1 <= B'Last);

   --  The step of a node, on the meaning alone.
   procedure Lemma_Wlt_Split
     (A, B : CH.Bit_Vector; I0, Im, I1 : Wide_Pos; V : SA.Element_Array)
   with Ghost => Proof_Only, Global => null,
        Pre  => CVG.Model_Fits and then I0 < Im and then Im < I1
                and then Wports_Ok (A, B, I0, I1),
        Post => Wlt_Of (A, B, I0, I1, V)
                = (Wlt_Of (A, B, Im, I1, V)
                   or else (Weq_Of (A, B, Im, I1, V)
                            and then Wlt_Of (A, B, I0, Im, V)))
                and then not (Wlt_Of (A, B, Im, I1, V)
                              and then Weq_Of (A, B, Im, I1, V))
                and then Weq_Of (A, B, I0, I1, V)
                         = (Weq_Of (A, B, I0, Im, V)
                            and then Weq_Of (A, B, Im, I1, V));

   procedure Lemma_Wlt_At
     (Tb : Wlt_Table; I0, I1 : Wide_Pos; A, B : CH.Bit_Vector;
      Cx : CE.Context; V : SA.Element_Array)
   with Ghost => Proof_Only, Global => null,
        Pre  => CE.Context_Ok (Cx) and then Wports_Ok (A, B, I0, I1)
                and then Wlt_Ok (Tb, I0, I1, A, B, Cx)
                and then CH.Facts_At (Cx, V) and then CVG.Model_Fits
                and then Wbits_At (A, I0, I1, V)
                and then Wbits_At (B, I0, I1, V),
        Post => CH.Is_B (CVG.EvalV (Tb (I1) (I0).Eq, V))
                and then CH.B_Of (CVG.EvalV (Tb (I1) (I0).Eq, V))
                         = Weq_Of (A, B, I0, I1, V)
                and then CH.Is_B (CVG.EvalV (Tb (I1) (I0).Lt, V))
                and then CH.B_Of (CVG.EvalV (Tb (I1) (I0).Lt, V))
                         = Wlt_Of (A, B, I0, I1, V),
        Subprogram_Variant => (Decreases => I1 - I0);

   No_Wlt_Cell : constant Wlt_Cell :=
     (VX | VNA | E0 | L0 | E1 | L1 | VT | Eq | Lt => CVG.Zero_Value,
      PL => (Made => False, Pt => CE.No_Point,
             Before | After => CVG.Zero_Value),
      NE | NA => CH.No_Not,
      TE | TL => CE.No_Times)
   with Ghost => Proof_Only;

   --  check_index (mdoc_hash.h 316 to 320), at the five indices in the
   --  order of the run: validFrom, validUntil, deviceKeyInfo,
   --  valueDigests, the item's digest. The twelve bits of the index
   --  (Ix) asserted bits (Bt); the length's bits 3 to 14 after the
   --  first run's last block, each placed (Pl) to give Mid; Ix below
   --  Mid (Tb, the result R), asserted (A1).
   subtype Index_Site is Natural range 0 .. 4;
   subtype Ix_Bit is Natural range 0 .. 11;

   Index_Pos : constant array (Index_Site) of Natural :=
     [CH.W_Valid_From, W_Valid_Until, W_Device_Key, W_Value_Digests,
      CH.W_Digest_Index];

   type Ix_Bit_Recs is array (Ix_Bit) of CH.Is_Bit_Rec;
   type Ix_Places is array (Ix_Bit) of CE.Place_Rec;

   type Index_Rec is record
      Ix, Mid : CH.Bit_Vector (Ix_Bit);
      Bt      : Ix_Bit_Recs;
      Pl      : Ix_Places;
      Tb      : Wlt_Table;
      R       : CVG.Value;
      A1      : CH.A1_Rec;
   end record;

   function Index_Ok
     (R : Index_Rec; Pos : Natural; Hs : CH.Shape_State; Cx : CE.Context)
      return Boolean
   is ((for all J in Ix_Bit =>
          CVG.Same_Value (R.Ix (J), CVG.Var (CH.Public_Count + Pos + J))
          and then CVG.Same_Value (R.Bt (J).V, R.Ix (J))
          and then CH.Is_Bit_Ok (R.Bt (J), Cx))
       and then
       (for all J in Ix_Bit =>
          CVG.Same_Value
            (R.Pl (J).Before, Hs.Lg.Ln (CH.Max_Blocks - 1, J + 3).S)
          and then CE.Place_Ok (R.Pl (J), Cx)
          and then CVG.Same_Value (R.Pl (J).After, R.Mid (J)))
       and then Wlt_Ok (R.Tb, 0, 12, R.Ix, R.Mid, Cx)
       and then CVG.Same_Value (R.Tb (12) (0).Lt, R.R)
       and then CH.A1_Ok (R.A1, R.R, Cx))
   with Ghost => Proof_Only, Global => null,
        Pre => CE.Context_Ok (Cx) and then Pos <= CH.W_Pads;

   type Index_Recs is array (Index_Site) of Index_Rec;

   --  The records of the second run.
   type Shape_State is record
      Ix : Index_Recs;
   end record;

   No_Index_Rec : constant Index_Rec :=
     (Ix | Mid => [others => CVG.Zero_Value],
      Bt       => [others => CH.No_Bit],
      Pl       => [others =>
                     (Made => False, Pt => CE.No_Point,
                      Before | After => CVG.Zero_Value)],
      Tb       => [others => [others => No_Wlt_Cell]],
      R        => CVG.Zero_Value,
      A1       => CH.No_A1)
   with Ghost => Proof_Only;

   Shape : Shape_State := (Ix => [others => No_Index_Rec])
   with Ghost => Proof_Only;

   function Shape_Index
     (Sm : Shape_State; Hs : CH.Shape_State; Cx : CE.Context)
      return Boolean
   is (for all S in Index_Site =>
         Index_Ok (Sm.Ix (S), Index_Pos (S), Hs, Cx))
   with Ghost => Proof_Only, Global => null,
        Pre => CE.Context_Ok (Cx);

   --  The records of a second run that is not refused.
   function Run_Shape
     (Sm : Shape_State; Hs : CH.Shape_State; Cx : CE.Context)
      return Boolean
   is (Shape_Index (Sm, Hs, Cx))
   with Ghost => Proof_Only, Global => null,
        Pre => CE.Context_Ok (Cx);

   --  The second run, after Catalogue_Hash.Run on the same engine and
   --  certificate, with the length's bits that run handed out. A
   --  refusal of the first run is kept. When the run is not refused,
   --  the records of its instances are those of Run_Shape. It reads
   --  the first run's records and does not write them.
   procedure Run
     (Cx : CE.Context;
      K  : CC.Certificate;
      E  : in out CE.Engine;
      Lb : CH.Len_Values)
   with
     Global => (Input  => CH.Shape,
                In_Out => (CE.Run, CE.Last_Times, CE.Last_Assert, Shape)),
     Pre    =>
       (Proof_Only =>
          CE.Engine_Ok (E, K) and then CE.Context_Ok (Cx)
          and then CE.Run_Ok (CE.Run, E, Cx, K)
          and then (for all J in Lb'Range => CH.CVG.Valid (Lb (J)))
          and then
          (if E.St = CE.Running then CH.Lengths_Are (Lb, CH.Shape))),
     Post   =>
       (Proof_Only =>
          CE.Engine_Ok (E, K) and then CE.Run_Ok (CE.Run, E, Cx, K)
          and then (E.St = E.St'Old or else E.St /= CE.Running)
          and then
          (if E.St = CE.Running then Run_Shape (Shape, CH.Shape, Cx)));

   --  The check of a circuit the walk accepts: both runs, then the
   --  whole section read.
   procedure Check
     (P  : PC.Packed_Circuit;
      K  : CC.Certificate;
      Cx : CE.Context;
      St : out CH.Status)
   with
     Global =>
       (In_Out => (CE.Run, CE.Last_Times, CE.Last_Assert, CH.Shape,
                   Shape)),
     Pre    =>
       (Runtime    =>
          PC.Indices_Ok (P) and then PC.Layers_Ok (P)
          and then CC.Spans_Ok (K) and then K.NL = P.Last_Layer + 1
          and then P.Ninput in 1 .. 2 ** 22,
        Proof_Only =>
          PC.Valid (P) and then SA.Well_Formed (PC.Expand (P))
          and then CK.Accepts (P, K)
          and then K.NB <= CC.Max_Bindings and then K.NA <= CC.Max_Required
          and then CE.Context_Ok (Cx) and then CH.Forms_Of (P, K, Cx)),
     Post   =>
       (Proof_Only =>
          (if St = CH.Accepted then
             CH.Witness_Valid (P, K, Cx, CE.Run, CH.Shape)));

   --  The two checks on two files, as longfellow_check_circuit runs
   --  them: the walk, then, when it accepts and the circuit's header
   --  declares the relation's layout of the inputs and its subfield
   --  boundary, the catalogue's check. Boundary_Ok says whether the
   --  boundary is Subfield_Boundary; Catalogue_Run, whether the
   --  catalogue's check ran.
   type File_Result is record
      Walk          : Circuit_Check_GF2_128.Result;
      Boundary_Ok   : Boolean;
      Catalogue_Run : Boolean;
      Catalogue     : CH.Status;
   end record;

   procedure Check_Files
     (Circuit_File     : Bytes.Byte_Array;
      Certificate_File : Bytes.Byte_Array;
      R                : out File_Result)
   with
     Global =>
       (In_Out => (CE.Run, CE.Last_Times, CE.Last_Assert, CH.Shape,
                   Shape)),
     Pre    => Circuit_File'First = 0 and then Certificate_File'First = 0;

end Catalogue_Mso;
