--  The chain of the 40 blocks of the signed message, from the records of
--  the run of the registered hash circuit (ADR 0095, the clause Chain):
--  at an evaluation of the circuit whose facts hold, block b reads the
--  bytes of block b of the preimage and the state after the b blocks
--  before it, so that the state after block b is State_After of the
--  relation.
--
--  The lemmas go in layers:
--  - the message: the bits block b reads at the evaluation are the bits
--    of the words of block b of the preimage that Decode_Private reads
--    from the witness (the prefix's constants, then the message's
--    inputs);
--  - the state: block 0 reads SHA-256's initial state, and block b + 1
--    reads the elements block b's final words are asserted at;
--  - the induction over the blocks.
--
--  A child unit of Catalogue_Hash: it reads the records and their
--  predicates, and its proof is generated and run apart from the unit
--  that runs the templates.
--
--  Nothing here is trusted and nothing executes: every subprogram is a
--  ghost lemma.
--
--  Proof status: every lemma proved, Gold over Lean lemmas: through
--  the plucker's and the block's lemmas (G1 and G3, register rows L3
--  and L4). Partition catalogue-clauses; docs/guide/
--  10-certified-circuits.md, Section 3.9.

pragma SPARK_Mode (On);

with Bytes;
with Sha256.Trace.Netlist.Gadget;
with Catalogue_Hash.Blocks;

package Catalogue_Hash.Chain
  with Ghost => Proof_Only
is

   package N renames Sha256.Trace.Netlist;
   package G renames Sha256.Trace.Netlist.Gadget;
   package MH renames Mdoc_Relation.Hash;
   package B renames Catalogue_Hash.Blocks;

   use type Gadgets.Word_Bits;
   use type GF2_128.Element;
   use type Interfaces.Unsigned_8;
   use type Interfaces.Unsigned_32;
   use type Sha256.State;

   -------------------------------------------------------------------
   --  The message
   -------------------------------------------------------------------

   --  Eight bits, each 0 or 1, lay out the byte they encode: the
   --  converse of Mdoc_Relation.Hash.Lemma_Byte_At.
   procedure Lemma_Byte_Bits (A : SA.Element_Array; Pos : Natural)
   with Global => null,
        Pre  => Pos >= A'First and then A'Last >= 7
                and then Pos <= A'Last - 7
                and then (for all K in 0 .. 7 => MH.Is_Bit (A (Pos + K))),
        Post => MH.Byte_Layout (A, Pos, MH.Byte_At (A, Pos));

   --  Bit J of word I of a block, big-endian, is bit J mod 8 of byte
   --  4 I + 3 - J / 8 (Sha256.Trace.Netlist.Message_Word).
   procedure Lemma_Word_Bit
     (Blk : Bytes.Bytes_64; I : Natural; J : Gadgets.Bit_Index)
   with Global => null,
        Pre  => I <= 15,
        Post => ((Interfaces.Shift_Right (N.Message_Word (Blk, I), J)
                  and 1) = 1)
                = ((Interfaces.Shift_Right (Blk (4 * I + 3 - J / 8), J mod 8)
                    and 1) = 1);

   --  The witness's private inputs at V: the variable of private input
   --  I holds W (I).
   function W_At_V (W, V : SA.Element_Array) return Boolean
   is (for all I in MH.W_Message .. MH.W_Message + 8 * MH.Message_Bytes - 1
         => SA.Same (CPG.V_At (V, Public_Count + I), W (I)))
   with Global => null,
        Pre => W'First = 0 and then W'Last = MH.Private_Count - 1;

   --  All the private inputs at V.
   function W_Is_V (W, V : SA.Element_Array) return Boolean
   is (for all I in W'Range =>
         SA.Same (CPG.V_At (V, Public_Count + I), W (I)))
   with Global => null,
        Pre => W'First = 0 and then W'Last = MH.Private_Count - 1;

   --  All the public inputs at V.
   function X_Is_V (X, V : SA.Element_Array) return Boolean
   is (for all I in X'Range => SA.Same (CPG.V_At (V, I), X (I)))
   with Global => null,
        Pre => X'First = 0 and then X'Last = Public_Count - 1;

   --  The message words block Bk reads at V are the words of block Bk of
   --  the preimage.
   procedure Lemma_Block_M
     (Bk : Block_Index; V, W : SA.Element_Array)
   with Global => null,
        Pre  => CVG.Model_Fits
                and then W'First = 0 and then W'Last = MH.Private_Count - 1
                and then W_At_V (W, V)
                and then MH.Bits_In (W, MH.W_Message, 8 * MH.Message_Bytes),
        Post => (for all I in 0 .. 15 =>
                   B.Block_M (Bk, V) (I)
                   = Gadgets.Bits_Of
                       (N.Message_Word
                          (MH.Block (MH.Decode_Private (W), Bk), I)));

   -------------------------------------------------------------------
   --  The state
   -------------------------------------------------------------------

   --  Block 0, and the item's first block, read SHA-256's initial
   --  state, as constants.
   procedure Lemma_H0_Initial
     (Hw : H0_Recs; Bk : Hash_Block; V : SA.Element_Array)
   with Global => null,
        Pre  => CVG.Model_Fits and then Starts (Bk),
        Post => (for all J in Sha256.Word_Index =>
                   B.Block_H0 (Hw, Bk, V) (J)
                   = Gadgets.Bits_Of (Sha256.Initial_State (J)));

   --  Two unpacks of the same eight elements give the same word at V.
   --  The body goes from Same to "=" bit by bit: a proved fact in SPARK
   --  that rests on T6 (Same is the equality of the field's elements).
   procedure Lemma_Same_Unpack
     (R1, R2 : Word_Rec; El : Word_Start; Sh : Shape_State;
      Cx : CE.Context; V : SA.Element_Array)
   with Global => null,
        Pre  => CE.Context_Ok (Cx) and then Shape_G1 (Sh, Cx)
                and then Word_Rec_Ok (R1, El, Sh.G1, Cx)
                and then Word_Rec_Ok (R2, El, Sh.G1, Cx)
                and then Facts_At (Cx, V),
        Post => CVG.Model_Fits
                and then Word_At (R1.W, V) = Word_At (R2.W, V);

   --  Block Bk + 1 reads the elements block Bk's final words are asserted
   --  at (H1_El): the same words at V.
   procedure Lemma_H0_Next
     (Sh : Shape_State; Cx : CE.Context; Bk : Hash_Block;
      V  : SA.Element_Array)
   with Global => null,
        Pre  => Bk < All_Blocks - 1 and then not Starts (Bk + 1)
                and then CE.Context_Ok (Cx) and then Shape_G1 (Sh, Cx)
                and then Shape_Words (Sh, Cx) and then Facts_At (Cx, V),
        Post => CVG.Model_Fits
                and then
                (for all J in Sha256.Word_Index =>
                   B.Block_H0 (Sh.Hw, Bk + 1, V) (J)
                   = B.Block_X (Sh.Tw, Bk, V).H1 (J));

   --  The state after a block, as bits, is its witness's words H1.
   procedure Lemma_Output_Bits
     (M : G.Message_Bits; H0 : G.State_Bits; X : G.Block_Witness)
   with Global => null,
        Pre  => G.Witness_Bits (X),
        Post => (for all J in Sha256.Word_Index =>
                   Gadgets.Bits_Of (N.Output (G.Decoded (M, H0, X)) (J))
                   = X.H1 (J));

   -------------------------------------------------------------------
   --  The chain
   -------------------------------------------------------------------

   --  At V, the state after block Bk is the state after Bk + 1 blocks of
   --  the preimage, for every block.
   procedure Lemma_Chain_Blocks
     (Sh : Shape_State; Cx : CE.Context; V, W : SA.Element_Array)
   with Global => null,
        Pre  => CE.Context_Ok (Cx) and then B.Shape_Block_Ok (Sh, Cx)
                and then Facts_At (Cx, V)
                and then W'First = 0 and then W'Last = MH.Private_Count - 1
                and then W_At_V (W, V)
                and then MH.Bits_In (W, MH.W_Message, 8 * MH.Message_Bytes),
        Post => CVG.Model_Fits
                and then
                (for all Bk in Block_Index =>
                   (for all J in Sha256.Word_Index =>
                      B.Block_X (Sh.Tw, Bk, V).H1 (J)
                      = Gadgets.Bits_Of
                          (MH.State_After (MH.Decode_Private (W), Bk + 1)
                             (J))));

   -------------------------------------------------------------------
   --  nb and the bytes of the preimage at V
   -------------------------------------------------------------------

   --  Two bytes with the same 8 bits are equal.
   procedure Lemma_Bits_Eq (C, N : Interfaces.Unsigned_64)
   with Global => null,
        Pre  => C < 256 and then N < 256,
        Post => (for all I in 0 .. 7 => Bit_Set (C, I) = Bit_Set (N, I))
                = (C = N);

   --  N is below C exactly when, at the highest bit where they differ, C
   --  has 1: the comparison of lt_reduce.
   procedure Lemma_Bits_Above (C, N : Interfaces.Unsigned_64)
   with Global => null,
        Pre  => C < 256 and then N < 256,
        Post => (for some K in 0 .. 7 =>
                   Bit_Set (C, K) and then not Bit_Set (N, K)
                   and then
                   (for all J in K + 1 .. 7 =>
                      Bit_Set (C, J) = Bit_Set (N, J)))
                = (N < C);

   --  The bits of nb at V are bits, those of the count Decode_Private
   --  reads.
   procedure Lemma_Nb_At (Nb : Bit8; V, W : SA.Element_Array)
   with Global => null,
        Pre  => Nb_Ok (Nb)
                and then W'First = 0 and then W'Last = MH.Private_Count - 1
                and then W_Is_V (W, V)
                and then MH.Bits_In (W, MH.W_E, MH.W_Blocks - MH.W_E),
        Post => CVG.Model_Fits and then Bits_At (Nb, 0, 8, V)
                and then
                (for all T in 0 .. 7 =>
                   B_Of (CVG.EvalV (Nb (T), V))
                   = Bit_Set
                       (Interfaces.Unsigned_64
                          (MH.Decode_Private (W).Count), T));

   --  Bit T of byte P of the preimage at V is a bit, set as in the byte
   --  Decode_Private reads (the prefix's constants, then the message).
   procedure Lemma_Byte_Val_At
     (P, T : Natural; V, W : SA.Element_Array)
   with Global => null,
        Pre  => P < 64 * Max_Blocks and then T < 8
                and then W'First = 0 and then W'Last = MH.Private_Count - 1
                and then W_At_V (W, V)
                and then MH.Bits_In (W, MH.W_Message, 8 * MH.Message_Bytes),
        Post => CVG.Model_Fits
                and then Is_B (CVG.EvalV (Byte_Val (P, T), V))
                and then
                B_Of (CVG.EvalV (Byte_Val (P, T), V))
                = Bit_Set
                    (Interfaces.Unsigned_64
                       (MH.Preimage_Byte (MH.Decode_Private (W), P)), T);

   -------------------------------------------------------------------
   --  The selected state
   -------------------------------------------------------------------

   --  assert_hash: the selection by veq over the 40 blocks makes e the
   --  state after block nb, and nb is in 1 to 40. Outside 1 to 40 the
   --  selected elements are 0, whose plucked bits are the plucking
   --  polynomials' constant terms, not bits (Plucker_Ok); they would
   --  equal e's bits, which are bits.
   procedure Lemma_Assert_Hash
     (Sh : Shape_State; Cx : CE.Context; V, W : SA.Element_Array)
   with Global => null,
        Pre  => CE.Context_Ok (Cx) and then B.Shape_Block_Ok (Sh, Cx)
                and then Shape_Chain (Sh, Cx)
                and then Plucker_Ok (Gadgets.Bits.Interpolate)
                and then Facts_At (Cx, V)
                and then W'First = 0 and then W'Last = MH.Private_Count - 1
                and then W_Is_V (W, V)
                and then MH.Bits_In (W, MH.W_E, MH.W_Blocks - MH.W_E),
        Post => MH.Decode_Private (W).Count in 1 .. Max_Blocks
                and then MH.Chain (MH.Decode_Private (W));

end Catalogue_Hash.Chain;
