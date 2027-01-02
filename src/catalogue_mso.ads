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
with Interfaces;
with Circuit_Certificates;
with Circuit_Check_GF2_128;
with Circuit_Checker_GF2_128;
with Catalogue_Engine_GF2_128;
with Catalogue_Hash;
with Catalogue_Shift_Cells;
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

   --  The MSO's bytes after its 7-byte prefix, as the shifts read
   --  them (mdoc_hash.h 198 to 200): kMaxMsoLen bytes from in_ + 7.
   Mso_First : constant := CH.Public_Count + CH.W_Message + 8 * 7;
   Mso_Count : constant := 64 * CH.Max_Blocks - 9 - CH.Prefix_Length;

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
   use type Interfaces.Unsigned_64;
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
          Wlt_Leaf_Ok
            (Wlt_Merge (Lo, Hi, I0, Im, I1, C) (J1) (J0), A (J0), B (J0), Cx)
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
          Wlt_Leaf_Ok
            (Wlt_Merge (Lo, Hi, I0, Im, I1, C) (J1) (J0), A (J0), B (J0), Cx)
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

   --  Index_Ok's first facts: the index's bits are its witness's.
   procedure Lemma_Index_Vars
     (R : Index_Rec; Pos : Natural; Hs : CH.Shape_State; Cx : CE.Context)
   with Ghost => Proof_Only, Global => null,
        Pre  => CE.Context_Ok (Cx) and then Pos <= CH.W_Pads
                and then Index_Ok (R, Pos, Hs, Cx),
        Post => (for all J in Ix_Bit =>
                   CVG.Same_Value
                     (R.Ix (J), CVG.Var (CH.Public_Count + Pos + J)));

   type Index_Recs is array (Index_Site) of Index_Rec;

   --  Routing::shift (routing.h 217 to 257), unroll 3, of a twelve bit
   --  amount: four rounds, from the amount's top three bits. Round R
   --  reads the amount's bits Lo .. Lo + 2, Lo = 12 - 3 R, as J and
   --  moves the byte at I + J Sh to I, Sh = 2 ** Lo, for I below the
   --  round's reach. The table before round R is Sn (R - 1), after it
   --  Sn (R); a row past the table reads the input, or the zero byte
   --  past the end of the input.
   package SC renames Catalogue_Shift_Cells;

   subtype Sh_Row is Natural range 0 .. 1535;
   subtype Sh_Round is Positive range 1 .. 4;
   subtype Sh_Stage is Natural range 0 .. 4;
   subtype Byte_Bit is Natural range 0 .. 7;

   function Sh_Of (R : Sh_Stage) return Positive is
     (case R is
        when 0 => 4096, when 1 => 512, when 2 => 64, when 3 => 8,
        when 4 => 1)
   with Ghost => Proof_Only, Global => null;

   function Sh_Lo (R : Sh_Round) return Natural is (12 - 3 * R)
   with Ghost => Proof_Only, Global => null;

   --  The rows the routing writes, and those round R writes.
   function Sh_Rows (Count, N : Natural) return Natural is
     (Natural'Max (Count, Natural'Min (N, Count + 512)))
   with Global => null, Pre => Count <= 1024;

   function Sh_Lim (R : Sh_Round; Count, N : Natural) return Natural is
     (Natural'Min (N, Count + Sh_Of (R)))
   with Ghost => Proof_Only, Global => null, Pre => Count <= 1024;

   type Sh_Table is array (Sh_Row) of CH.Bit_Vector (0 .. 7)
   with Ghost => Proof_Only;
   type Sh_Tables is array (Sh_Stage) of Sh_Table
   with Ghost => Proof_Only;
   type Sh_Sel_Row is array (SC.Sel_Index) of SC.Sel
   with Ghost => Proof_Only;
   type Sh_Cell_Table is array (Sh_Row, Byte_Bit) of SC.Cell
   with Ghost => Proof_Only;

   --  A round: the amount's three bits, the selectors, the cells.
   type Sh_Round_Rec is record
      Am    : SC.Bit3;
      Sel   : Sh_Sel_Row;
      Cells : Sh_Cell_Table;
   end record
   with Ghost => Proof_Only;

   type Sh_Round_Recs is array (Sh_Round) of Sh_Round_Rec
   with Ghost => Proof_Only;

   type Shift_Rec is record
      Rd : Sh_Round_Recs;
      Sn : Sh_Tables;
   end record
   with Ghost => Proof_Only;

   No_Sh_Round_Rec : constant Sh_Round_Rec :=
     (Am    => [others => CVG.Zero_Value],
      Sel   => [others => SC.No_Sel],
      Cells => [others => [others => SC.No_Cell]])
   with Ghost => Proof_Only;

   No_Shift_Rec : constant Shift_Rec :=
     (Rd => [others => No_Sh_Round_Rec],
      Sn => [others => [others => [others => CVG.Zero_Value]]])
   with Ghost => Proof_Only;

   --  Bit W of input byte I, or of the zero byte past the N bytes.
   function Sh_Init (N, First, I : Natural; W : Byte_Bit) return CVG.Value
   is (if I < N then CVG.Var (First + 8 * I + W) else CVG.Zero_Value)
   with Global => null,
        Pre => N <= 4096 and then First <= Natural'Last - 8 * 4096;

   --  Every value of the first Rows rows of Tb has its own terms.
   procedure Lemma_Sh_Refl (Tb : Sh_Table; Rows : Natural)
   with Ghost => Proof_Only, Global => null,
        Pre  => Rows <= 1536,
        Post => (for all I in 0 .. Rows - 1 =>
                   (for all W in Byte_Bit =>
                      CVG.Same_Value (Tb (I) (W), Tb (I) (W))));

   --  Bit W of row X before a round whose table is Tb.
   function Sh_Src
     (Tb : Sh_Table; Rows, N, First, X : Natural; W : Byte_Bit)
      return CVG.Value
   is (if X < Rows then Tb (X) (W)
       elsif X < N then CVG.Var (First + 8 * X + W)
       else CVG.Zero_Value)
   with Ghost => Proof_Only, Global => null,
        Pre => Rows <= 1536 and then N <= 4096
               and then First <= Natural'Last - 8 * 4096;

   --  The eight sources of output I, bit W, of a round of step Sh.
   function Sh_Srcs
     (Tb : Sh_Table; Rows, N, First, Sh, I : Natural; W : Byte_Bit)
      return SC.Sel_Values
   is ([for J in SC.Sel_Index => Sh_Src (Tb, Rows, N, First, I + J * Sh, W)])
   with Ghost => Proof_Only, Global => null,
        Pre => Rows <= 1536 and then N <= 4096
               and then First <= Natural'Last - 8 * 4096
               and then Sh <= 4096 and then I <= 4096;

   function Sh_Sel_Values (Sl : Sh_Sel_Row) return SC.Sel_Values
   is ([for J in SC.Sel_Index => SC.Sel_Out (Sl (J))])
   with Ghost => Proof_Only, Global => null;

   --  Cell I, bit W of a round: the sum of the products of the
   --  selectors Sl and the sources in Tb, a shift Sh apart.
   function Cell_At
     (C : SC.Cell; Sl : Sh_Sel_Row; Tb : Sh_Table;
      Rows, N, First, Sh, I : Natural; W : Byte_Bit; Cx : CE.Context)
      return Boolean
   is (SC.Cell_Ok
         (C, Sh_Sel_Values (Sl), Sh_Srcs (Tb, Rows, N, First, Sh, I, W), Cx))
   with Ghost => Proof_Only, Global => null,
        Pre => CE.Context_Ok (Cx) and then Rows <= 1536
               and then N <= 4096 and then First <= Natural'Last - 8 * 4096
               and then Sh <= 4096 and then I <= 4096;

   --  The sources and the selectors as rows, for the template that
   --  keeps Sh_Srcs and Sh_Sel_Values opaque.
   procedure Lemma_Srcs_Same
     (Xs : SC.Sel_Values; Tb : Sh_Table; Rows, N, First, Sh, I : Natural;
      W : Byte_Bit)
   with Ghost => Proof_Only, Global => null,
        Pre  => Rows <= 1536 and then N <= 4096
                and then First <= Natural'Last - 8 * 4096
                and then Sh <= 4096 and then I <= 4096
                and then
                (for all J in SC.Sel_Index =>
                   CVG.Same_Value
                     (Xs (J), Sh_Src (Tb, Rows, N, First, I + J * Sh, W))),
        Post => (for all J in SC.Sel_Index =>
                   CVG.Same_Value
                     (Xs (J), Sh_Srcs (Tb, Rows, N, First, Sh, I, W) (J)));

   procedure Lemma_Sels_Same (S : SC.Sel_Values; Sl : Sh_Sel_Row)
   with Ghost => Proof_Only, Global => null,
        Pre  => (for all J in SC.Sel_Index =>
                   CVG.Same_Value (S (J), SC.Sel_Out (Sl (J)))),
        Post => (for all J in SC.Sel_Index =>
                   CVG.Same_Value (S (J), Sh_Sel_Values (Sl) (J)));

   --  And_Ok from the facts of a product, for the templates that keep
   --  it opaque.
   procedure Lemma_And_Intro
     (T : CE.Times_Rec; X, Y, R : CVG.Value; Cx : CE.Context)
   with Ghost => Proof_Only, Global => null,
        Pre  => CE.Context_Ok (Cx) and then CE.Times_Ok (T, Cx)
                and then CVG.Same_Value (T.X, X)
                and then CVG.Same_Value (T.Y, Y)
                and then CVG.Same_Value (T.R, R),
        Post => CH.And_Ok (T, X, Y, R, Cx);

   --  Round R from the table Prev to the table Next: the selectors, the
   --  rows it writes, the rows it keeps.
   function Round_Ok
     (Rd : Sh_Round_Rec; R : Sh_Round; Prev, Next : Sh_Table;
      Count, N, First : Natural; Cx : CE.Context) return Boolean
   is ((for all J in SC.Sel_Index => SC.Sel_Ok (Rd.Sel (J), J, Rd.Am, Cx))
       and then
       (for all I in 0 .. Sh_Lim (R, Count, N) - 1 =>
          (for all W in Byte_Bit =>
             SC.Cell_Ok
               (Rd.Cells (I, W), Sh_Sel_Values (Rd.Sel),
                Sh_Srcs (Prev, Sh_Rows (Count, N), N, First, Sh_Of (R),
                         I, W),
                Cx)
             and then CVG.Same_Value
                        (Next (I) (W), SC.Out_Of (Rd.Cells (I, W)))))
       and then
       (for all I in Sh_Lim (R, Count, N) .. Sh_Rows (Count, N) - 1 =>
          (for all W in Byte_Bit =>
             CVG.Same_Value (Next (I) (W), Prev (I) (W)))))
   with Ghost => Proof_Only, Global => null,
        Pre => CE.Context_Ok (Cx) and then Count in 1 .. 1024
               and then N <= 4096
               and then First <= Natural'Last - 8 * 4096;

   --  Round_Ok from its facts, for the template that keeps it opaque.
   procedure Lemma_Round_Intro
     (Rd : Sh_Round_Rec; R : Sh_Round; Prev, Next : Sh_Table;
      Count, N, First : Natural; Cx : CE.Context)
   with Ghost => Proof_Only, Global => null,
        Pre  => CE.Context_Ok (Cx) and then Count in 1 .. 1024
                and then N <= 4096
                and then First <= Natural'Last - 8 * 4096
                and then
                (for all J in SC.Sel_Index =>
                   SC.Sel_Ok (Rd.Sel (J), J, Rd.Am, Cx))
                and then
                (for all I in 0 .. Sh_Lim (R, Count, N) - 1 =>
                   (for all W in Byte_Bit =>
                      Cell_At
                        (Rd.Cells (I, W), Rd.Sel, Prev, Sh_Rows (Count, N),
                         N, First, Sh_Of (R), I, W, Cx)
                      and then CVG.Same_Value
                                 (Next (I) (W), SC.Out_Of (Rd.Cells (I, W)))))
                and then
                (for all I in
                   Sh_Lim (R, Count, N) .. Sh_Rows (Count, N) - 1 =>
                     (for all W in Byte_Bit =>
                        CVG.Same_Value (Next (I) (W), Prev (I) (W)))),
        Post => Round_Ok (Rd, R, Prev, Next, Count, N, First, Cx);

   --  Round_Ok at one row and bit, for the lemmas that keep it opaque.
   procedure Lemma_Round_Elim
     (Rd : Sh_Round_Rec; R : Sh_Round; Prev, Next : Sh_Table;
      Count, N, First : Natural; Cx : CE.Context; I : Natural;
      W : Byte_Bit)
   with Ghost => Proof_Only, Global => null,
        Pre  => CE.Context_Ok (Cx) and then Count in 1 .. 1024
                and then N <= 4096
                and then First <= Natural'Last - 8 * 4096
                and then Round_Ok (Rd, R, Prev, Next, Count, N, First, Cx)
                and then I < Sh_Rows (Count, N),
        Post => (if I < Sh_Lim (R, Count, N) then
                   SC.Cell_Ok
                     (Rd.Cells (I, W), Sh_Sel_Values (Rd.Sel),
                      Sh_Srcs (Prev, Sh_Rows (Count, N), N, First,
                               Sh_Of (R), I, W),
                      Cx)
                   and then CVG.Same_Value
                              (Next (I) (W), SC.Out_Of (Rd.Cells (I, W)))
                 else CVG.Same_Value (Next (I) (W), Prev (I) (W)));

   --  Round_Ok's selectors.
   procedure Lemma_Round_Sels
     (Rd : Sh_Round_Rec; R : Sh_Round; Prev, Next : Sh_Table;
      Count, N, First : Natural; Cx : CE.Context)
   with Ghost => Proof_Only, Global => null,
        Pre  => CE.Context_Ok (Cx) and then Count in 1 .. 1024
                and then N <= 4096
                and then First <= Natural'Last - 8 * 4096
                and then Round_Ok (Rd, R, Prev, Next, Count, N, First, Cx),
        Post => (for all J in SC.Sel_Index =>
                   SC.Sel_Ok (Rd.Sel (J), J, Rd.Am, Cx));

   --  The shift of N input bytes from First by Amount, Count rows.
   function Shift_Ok
     (Sr : Shift_Rec; Amount : CH.Bit_Vector; Count, N, First : Natural;
      Cx : CE.Context) return Boolean
   is ((for all R in Sh_Round =>
          (for all I in 0 .. 2 =>
             CVG.Same_Value (Sr.Rd (R).Am (I), Amount (Sh_Lo (R) + I))))
       and then
       (for all I in 0 .. Sh_Rows (Count, N) - 1 =>
          (for all W in Byte_Bit =>
             CVG.Same_Value (Sr.Sn (0) (I) (W), Sh_Init (N, First, I, W))))
       and then
       (for all R in Sh_Round =>
          Round_Ok (Sr.Rd (R), R, Sr.Sn (R - 1), Sr.Sn (R), Count, N, First,
                    Cx)))
   with Ghost => Proof_Only, Global => null,
        Pre => CE.Context_Ok (Cx) and then Count in 1 .. 1024
               and then N <= 4096
               and then First <= Natural'Last - 8 * 4096
               and then Amount'First = 0 and then Amount'Last = 11;

   --  Memcmp::leq (memcmp.h 48 to 64) of twenty bytes, A from row Fa
   --  of Ta and B from row Fb of Tb, then assert1: arrange puts the
   --  last byte first, bit J of byte I at 8 (19 - I) + J (Ra, Rb);
   --  lt_reduce gives B below A (Tb, R); its lnot (Ng, N) is asserted
   --  (A1).
   subtype Leq_Bit is Natural range 0 .. 159;

   type Leq_Rec is record
      Ra, Rb : CH.Bit_Vector (Leq_Bit);
      Tb     : Wlt_Table;
      R, N   : CVG.Value;
      Ng     : CH.Not_Rec;
      A1     : CH.A1_Rec;
   end record
   with Ghost => Proof_Only;

   No_Leq_Rec : constant Leq_Rec :=
     (Ra | Rb => [others => CVG.Zero_Value],
      Tb      => [others => [others => No_Wlt_Cell]],
      R | N   => CVG.Zero_Value,
      Ng      => CH.No_Not,
      A1      => CH.No_A1)
   with Ghost => Proof_Only;

   function Leq_Ok
     (Lr : Leq_Rec; Ta : Sh_Table; Fa : Natural; Tb : Sh_Table;
      Fb : Natural; Cx : CE.Context) return Boolean
   is ((for all I in 0 .. 19 =>
          (for all J in Byte_Bit =>
             CVG.Same_Value (Lr.Ra (8 * (19 - I) + J), Ta (Fa + I) (J))
             and then
             CVG.Same_Value (Lr.Rb (8 * (19 - I) + J), Tb (Fb + I) (J))))
       and then Wlt_Ok (Lr.Tb, 0, 160, Lr.Rb, Lr.Ra, Cx)
       and then CVG.Same_Value (Lr.Tb (160) (0).Lt, Lr.R)
       and then CH.Not_Ok (Lr.Ng, Lr.R, Lr.N)
       and then CH.A1_Ok (Lr.A1, Lr.N, Cx))
   with Ghost => Proof_Only, Global => null,
        Pre => CE.Context_Ok (Cx) and then Fa <= Sh_Row'Last - 19
               and then Fb <= Sh_Row'Last - 19;

   --  assert_bytes_at (mdoc_hash.h 322 to 328): each bit of the rows
   --  From on equals the pattern's bit, a constant.
   type Byte_List is array (Natural range <>) of Interfaces.Unsigned_8;

   function Pat_Bit (B : Interfaces.Unsigned_8; T : Byte_Bit) return CVG.Value
   is (CVG.Const
         (if (Interfaces.Shift_Right (Interfaces.Unsigned_64 (B), T) and 1)
             = 1
          then SA.One else SA.Zero))
   with Global => null;

   type Ab_Recs is array (0 .. 63, Byte_Bit) of CH.AEq_Rec
   with Ghost => Proof_Only;

   No_Ab_Recs : constant Ab_Recs :=
     [others => [others => (VT => CVG.Zero_Value, A => CE.No_Done)]]
   with Ghost => Proof_Only;

   function Bytes_Ok
     (Ar : Ab_Recs; Tb : Sh_Table; From : Natural; Want : Byte_List;
      Cx : CE.Context) return Boolean
   is (for all I in 0 .. Want'Last =>
         (for all T in Byte_Bit =>
            CH.AEq_Ok (Ar (I, T), Tb (From + I) (T), Pat_Bit (Want (I), T),
                       Cx)))
   with Ghost => Proof_Only, Global => null,
        Pre => CE.Context_Ok (Cx) and then Want'First = 0
               and then Want'Last in 0 .. 63
               and then From <= Sh_Row'Last - Want'Last;

   --  The patterns of validFrom and validUntil (mdoc_hash.h 508 to
   --  540): 69 "validFrom" C0 74 and 6A "validUntil" C0 74.
   Valid_From_Key : constant Byte_List :=
     [16#69#, 16#76#, 16#61#, 16#6C#, 16#69#, 16#64#, 16#46#, 16#72#,
      16#6F#, 16#6D#, 16#C0#, 16#74#];
   Valid_Until_Key : constant Byte_List :=
     [16#6A#, 16#76#, 16#61#, 16#6C#, 16#69#, 16#64#, 16#55#, 16#6E#,
      16#74#, 16#69#, 16#6C#, 16#C0#, 16#74#];

   --  The two dates (mdoc_hash.h 202 to 216), validFrom then
   --  validUntil: the index's bits (Am), the shift of the MSO by it
   --  (Sh) and its rows (Cb), the key's bytes (Ab), the comparison
   --  with now (Lq).
   subtype Date_Site is Natural range 0 .. 1;

   function Date_Count (S : Date_Site) return Positive is
     (if S = 0 then 12 + 20 else 13 + 20)
   with Ghost => Proof_Only, Global => null;

   function Date_Key (S : Date_Site) return Byte_List is
     (if S = 0 then Valid_From_Key else Valid_Until_Key)
   with Ghost => Proof_Only, Global => null;

   type Date_Rec is record
      Am : CH.Bit_Vector (Ix_Bit);
      Sh : Shift_Rec;
      Cb : Sh_Table;
      Ab : Ab_Recs;
      Lq : Leq_Rec;
   end record
   with Ghost => Proof_Only;

   type Date_Recs is array (Date_Site) of Date_Rec
   with Ghost => Proof_Only;

   No_Date_Rec : constant Date_Rec :=
     (Am => [others => CVG.Zero_Value],
      Sh => No_Shift_Rec,
      Cb => [others => [others => CVG.Zero_Value]],
      Ab => No_Ab_Recs,
      Lq => No_Leq_Rec)
   with Ghost => Proof_Only;

   --  Date S, with now's bits in Nw.
   function Date_Ok
     (D : Date_Rec; S : Date_Site; Nw : Sh_Table; Cx : CE.Context)
      return Boolean
   is ((for all J in Ix_Bit =>
          CVG.Same_Value
            (D.Am (J), CVG.Var (CH.Public_Count + Index_Pos (S) + J)))
       and then Shift_Ok (D.Sh, D.Am, Date_Count (S), Mso_Count, Mso_First,
                          Cx)
       and then
       (for all I in 0 .. Date_Count (S) - 1 =>
          (for all W in Byte_Bit =>
             CVG.Same_Value (D.Cb (I) (W), D.Sh.Sn (4) (I) (W))))
       and then Bytes_Ok (D.Ab, D.Cb, 0, Date_Key (S), Cx)
       and then
       (if S = 0 then Leq_Ok (D.Lq, D.Cb, 12, Nw, 0, Cx)
        else Leq_Ok (D.Lq, Nw, 0, D.Cb, 13, Cx)))
   with Ghost => Proof_Only, Global => null,
        Pre => CE.Context_Ok (Cx);

   --  The facts of a date site as they are made, packaged for Run,
   --  which keeps them opaque: the amount's variables, the shift and
   --  its rows, the Now bits.
   function Am_Ok (Am : CH.Bit_Vector; S : Date_Site) return Boolean
   is (for all J in Ix_Bit =>
         CVG.Same_Value
           (Am (J), CVG.Var (CH.Public_Count + Index_Pos (S) + J)))
   with Ghost => Proof_Only, Global => null,
        Pre => Am'First = 0 and then Am'Last = 11;

   function Rows_Ok
     (Am : CH.Bit_Vector; Sh : Shift_Rec; Cb : Sh_Table; S : Date_Site;
      Cx : CE.Context) return Boolean
   is (Shift_Ok (Sh, Am, Date_Count (S), Mso_Count, Mso_First, Cx)
       and then
       (for all I in 0 .. Date_Count (S) - 1 =>
          (for all W in Byte_Bit =>
             CVG.Same_Value (Cb (I) (W), Sh.Sn (4) (I) (W)))))
   with Ghost => Proof_Only, Global => null,
        Pre => CE.Context_Ok (Cx) and then Am'First = 0
               and then Am'Last = 11;

   function Now_Ok (Nw : Sh_Table) return Boolean
   is (for all I in 0 .. 19 =>
         (for all W in Byte_Bit =>
            CVG.Same_Value (Nw (I) (W), CVG.Var (X_Now + 8 * I + W))))
   with Ghost => Proof_Only, Global => null;

   procedure Lemma_Am_Intro (Am : CH.Bit_Vector; S : Date_Site)
   with Ghost => Proof_Only, Global => null,
        Pre  => Am'First = 0 and then Am'Last = 11
                and then
                (for all J in 0 .. 11 =>
                   CVG.Same_Value
                     (Am (J), CVG.Var (CH.Public_Count + Index_Pos (S) + J))),
        Post => Am_Ok (Am, S);

   procedure Lemma_Rows_Intro
     (Am : CH.Bit_Vector; Sh : Shift_Rec; Cb : Sh_Table; S : Date_Site;
      Cx : CE.Context)
   with Ghost => Proof_Only, Global => null,
        Pre  => CE.Context_Ok (Cx) and then Am'First = 0
                and then Am'Last = 11
                and then Shift_Ok (Sh, Am, Date_Count (S), Mso_Count,
                                   Mso_First, Cx)
                and then
                (for all I in 0 .. Date_Count (S) - 1 =>
                   (for all W in Byte_Bit =>
                      CVG.Same_Value (Cb (I) (W), Sh.Sn (4) (I) (W)))),
        Post => Rows_Ok (Am, Sh, Cb, S, Cx);

   procedure Lemma_Now_Intro (Nw : Sh_Table)
   with Ghost => Proof_Only, Global => null,
        Pre  => (for all I in 0 .. 19 =>
                   (for all W in Byte_Bit =>
                      CVG.Same_Value
                        (Nw (I) (W), CVG.Var (X_Now + 8 * I + W)))),
        Post => Now_Ok (Nw);

   --  Date_Ok from its facts, for Run, which keeps it opaque.
   procedure Lemma_Date_Intro
     (D : Date_Rec; S : Date_Site; Nw : Sh_Table; Cx : CE.Context)
   with Ghost => Proof_Only, Global => null,
        Pre  => CE.Context_Ok (Cx)
                and then Am_Ok (D.Am, S)
                and then Rows_Ok (D.Am, D.Sh, D.Cb, S, Cx)
                and then Bytes_Ok (D.Ab, D.Cb, 0, Date_Key (S), Cx)
                and then
                (if S = 0 then Leq_Ok (D.Lq, D.Cb, 12, Nw, 0, Cx)
                 else Leq_Ok (D.Lq, Nw, 0, D.Cb, 13, Cx)),
        Post => Date_Ok (D, S, Nw, Cx);

   --  The records of the second run: check_index, the dates, now.
   type Shape_State is record
      Ix : Index_Recs;
      Dt : Date_Recs;
      Nw : Sh_Table;
   end record
   with Ghost => Proof_Only;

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

   Shape : Shape_State :=
     (Ix => [others => No_Index_Rec],
      Dt => [others => No_Date_Rec],
      Nw => [others => [others => CVG.Zero_Value]])
   with Ghost => Proof_Only;

   function Shape_Index
     (Sm : Shape_State; Hs : CH.Shape_State; Cx : CE.Context)
      return Boolean
   is (for all S in Index_Site =>
         Index_Ok (Sm.Ix (S), Index_Pos (S), Hs, Cx))
   with Ghost => Proof_Only, Global => null,
        Pre => CE.Context_Ok (Cx);

   --  Now's bits (X_Now) and the two dates.
   function Shape_Dates (Sm : Shape_State; Cx : CE.Context) return Boolean
   is ((for all I in 0 .. 19 =>
          (for all W in Byte_Bit =>
             CVG.Same_Value (Sm.Nw (I) (W), CVG.Var (X_Now + 8 * I + W))))
       and then (for all S in Date_Site => Date_Ok (Sm.Dt (S), S, Sm.Nw, Cx)))
   with Ghost => Proof_Only, Global => null,
        Pre => CE.Context_Ok (Cx);

   --  Shape_Dates from its facts, for Run, which keeps it opaque.
   procedure Lemma_Dates_Intro
     (Sm : Shape_State; Cx : CE.Context; On : Boolean)
   with Ghost => Proof_Only, Global => null,
        Pre  => CE.Context_Ok (Cx)
                and then
                (if On then
                   Now_Ok (Sm.Nw)
                   and then Date_Ok (Sm.Dt (0), 0, Sm.Nw, Cx)
                   and then Date_Ok (Sm.Dt (1), 1, Sm.Nw, Cx)),
        Post => (if On then Shape_Dates (Sm, Cx));

   --  The records of a second run that is not refused.
   function Run_Shape
     (Sm : Shape_State; Hs : CH.Shape_State; Cx : CE.Context)
      return Boolean
   is (Shape_Index (Sm, Hs, Cx) and then Shape_Dates (Sm, Cx))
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
