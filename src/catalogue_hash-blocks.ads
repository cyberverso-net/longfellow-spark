--  The compression of one block, from the records of the run of the
--  registered hash circuit (ADR 0095, the clause Chain): at an
--  evaluation of the circuit whose facts hold, the records of block Bk
--  give the premises of Sha256.Trace.Netlist.Gadget.Lemma_Block, whose
--  conclusion is that the block's outputs are SHA-256's compression of
--  the state before it.
--
--  The lemmas go in three steps:
--  - each record at the evaluation: its instances, as Catalogue_Hash
--    records them, give the model's assertion of the same gadget, zero
--    (the schedule word, the e and the a of a round, the state after the
--    block);
--  - the records' ports at the evaluation are the model's words (the
--    message, the state before the block, the witness's words);
--  - together, the witness's bits and every assertion of the block.
--
--  A child unit of Catalogue_Hash: it reads the records and their
--  predicates, and its proof is generated and run apart from the unit
--  that runs the templates.
--
--  Nothing here is trusted and nothing executes: every subprogram is a
--  ghost lemma.
--
--  Proof status: every lemma proved, Gold over Lean lemmas: through
--  Lemma_Unpack_At (Gadgets.Bits.Lemma_Unpack, G1, register row L3)
--  and Sha256.Trace.Netlist.Gadget.Lemma_Block (G3, row L4). Partition
--  catalogue-clauses; docs/guide/10-certified-circuits.md, Section 3.9.

pragma SPARK_Mode (On);

with Sha256.Trace.Netlist.Gadget;

package Catalogue_Hash.Blocks
  with Ghost => Proof_Only
is

   package G renames Sha256.Trace.Netlist.Gadget;
   package N renames Sha256.Trace.Netlist;

   use type Gadgets.Word_Bits;
   use type Gadgets.Words.Word_List;
   use type GF2_128.Element;
   use type Sha256.State;

   --  The three-way XOR of a word with its rotations (and a shift) at V:
   --  bit I of W is the model's Xor3 of the bits of X that the record
   --  reads (Sigma_0, Sigma_1, sigma_0 and sigma_1 of the model, as
   --  Xor3_Rot computes them).
   function Xor3_Third
     (X : Gadgets.Word_Bits; R : Natural; Shr : Boolean;
      I : Gadgets.Bit_Index) return Gadgets.Element
   is (if Shr then G.Shr (X, R, I) else G.Rotr (X, R, I))
   with Global => null, Pre => R < 32;

   procedure Lemma_Xor3_At
     (Q  : Xor3_Rec; X : Word; R1, R2, R3 : Natural; Shr : Boolean;
      W  : Word; V : SA.Element_Array)
   with Global => null,
        Pre  => CVG.Model_Fits
                and then R1 < 32 and then R2 < 32 and then R3 < 32
                and then Xor3_Ok (Q, X, R1, R2, R3, Shr, W),
        Post => (for all I in Gadgets.Bit_Index =>
                   SA.Same
                     (Word_At (W, V) (I),
                      G.Xor3 (G.Rotr (Word_At (X, V), R1, I),
                              G.Rotr (Word_At (X, V), R2, I),
                              Xor3_Third (Word_At (X, V), R3, Shr, I))));

   --  A schedule record at V: its add and its assert_eqmod give the
   --  model's assertion on the four words it adds, zero; its first and
   --  third words are sigma_1 and sigma_0 of the words it reads.
   procedure Lemma_Sched_At
     (R : Sched_Rec; Cx : CE.Context; V : SA.Element_Array)
   with Global => null,
        Pre  => CE.Context_Ok (Cx) and then Sched_Inst (R, Cx)
                and then Facts_At (Cx, V),
        Post => CVG.Model_Fits
                and then
                SA.Same (Gadgets.Words.Assertion
                           (List_At (R.L, V), 4, Word_At (R.Outw, V)),
                         GF2_128.Zero)
                and then
                (for all I in Gadgets.Bit_Index =>
                   SA.Same (Word_At (R.L (0), V) (I),
                            G.Small_1_Form (Word_At (R.In2, V)) (I))
                   and then
                   SA.Same (Word_At (R.L (2), V) (I),
                            G.Small_0_Form (Word_At (R.In15, V)) (I)));

   --  Ch and Maj of bits, as Catalogue_Hash's lemmas give them (Booleans
   --  of bits), are the model's field forms on the same bits.
   procedure Lemma_Ch_Model (A, B, C, R : SA.Element)
   with Global => null,
        Pre  => Is_B (A) and then Is_B (B) and then Is_B (C)
                and then Is_B (R)
                and then B_Of (R) = (if B_Of (A) then B_Of (B)
                                     else B_Of (C)),
        Post => SA.Same (R, G.Ch_Bit (A, B, C));

   procedure Lemma_Maj_Model (A, B, C, R : SA.Element)
   with Global => null,
        Pre  => Is_B (A) and then Is_B (B) and then Is_B (C)
                and then Is_B (R)
                and then B_Of (R) = ((B_Of (A) and B_Of (B))
                                     or (B_Of (A) and B_Of (C))
                                     or (B_Of (B) and B_Of (C))),
        Post => SA.Same (R, G.Maj_Bit (A, B, C));

   --  Two rows of factors that agree on I0 .. I1 - 1 have the same
   --  product.
   procedure Lemma_Row_Agree (F1, F2 : Factor_Array; I0, I1 : Fac_Pos)
   with Global => null,
        Pre  => (for all I in Fac_Pos =>
                   (if I0 <= I and then I < I1 then SA.Same (F1 (I), F2 (I)))),
        Post => SA.Same (Row_Prod (F1, I0, I1), Row_Prod (F2, I0, I1)),
        Subprogram_Variant => (Decreases => I1);

   --  The words a round asserts e and a against: t1's five words and d
   --  (E_Words of the model), and t1's five words, Sigma_0 (a) and
   --  Maj (a, b, c) (A_Words).
   function E_Terms (R : Round_Rec) return Word_Array
   is ([R.L (0), R.L (1), R.L (2), R.L (3), R.L (4), R.Sv (3)])
   with Global => null,
        Post => E_Terms'Result'First = 0 and then E_Terms'Result'Last = 5;

   function A_Terms (R : Round_Rec) return Word_Array
   is ([R.L (0), R.L (1), R.L (2), R.L (3), R.L (4), R.S0, R.Mj])
   with Global => null,
        Post => A_Terms'Result'First = 0 and then A_Terms'Result'Last = 6;

   --  The bits of the state a round reads, at V.
   function State_Bits_At (R : Round_Rec; V : SA.Element_Array)
     return Boolean
   is (for all P in State_Word =>
         (for all I in Gadgets.Bit_Index =>
            Is_B (CVG.EvalV (R.Sv (P) (I), V))))
   with Global => null, Pre => CVG.Model_Fits;

   --  A round record at V: Sigma_1 (e), Ch (e, f, g), Sigma_0 (a) and
   --  Maj (a, b, c) are the model's, and the assertions of the new e
   --  and the new a are the model's, zero.
   procedure Lemma_Round_At
     (R : Round_Rec; Cx : CE.Context; V : SA.Element_Array)
   with Global => null,
        Pre  => CE.Context_Ok (Cx) and then Round_Inst (R, Cx)
                and then Facts_At (Cx, V)
                and then State_Bits_At (R, V),
        Post => CVG.Model_Fits
                and then
                (for all I in Gadgets.Bit_Index =>
                   SA.Same (Word_At (R.L (1), V) (I),
                            G.Sigma_1_Form (Word_At (R.Sv (4), V)) (I))
                   and then
                   SA.Same (Word_At (R.L (2), V) (I),
                            G.Ch_Form (Word_At (R.Sv (4), V),
                                       Word_At (R.Sv (5), V),
                                       Word_At (R.Sv (6), V)) (I))
                   and then
                   SA.Same (Word_At (R.S0, V) (I),
                            G.Sigma_0_Form (Word_At (R.Sv (0), V)) (I))
                   and then
                   SA.Same (Word_At (R.Mj, V) (I),
                            G.Maj_Form (Word_At (R.Sv (0), V),
                                        Word_At (R.Sv (1), V),
                                        Word_At (R.Sv (2), V)) (I)))
                and then
                SA.Same (Gadgets.Words.Assertion
                           (List_At (E_Terms (R), V), 6,
                            Word_At (R.Oe, V)),
                         GF2_128.Zero)
                and then
                SA.Same (Gadgets.Words.Assertion
                           (List_At (A_Terms (R), V), 7,
                            Word_At (R.Oa, V)),
                         GF2_128.Zero);

   --  The words a word of the new state is asserted against: the state
   --  before the block and the last round's variable (H_Words).
   function F_Terms (R : Final_Rec) return Word_Array
   is ([R.Hi, R.Si])
   with Global => null,
        Post => F_Terms'Result'First = 0 and then F_Terms'Result'Last = 1;

   --  A record of the new state at V: the assertion of the word of h1
   --  is the model's, zero.
   procedure Lemma_Final_At
     (R : Final_Rec; Cx : CE.Context; V : SA.Element_Array)
   with Global => null,
        Pre  => CE.Context_Ok (Cx) and then Final_Inst (R, Cx)
                and then Facts_At (Cx, V),
        Post => CVG.Model_Fits
                and then
                SA.Same (Gadgets.Words.Assertion
                           (List_At (F_Terms (R), V), 2,
                            Word_At (R.Outw, V)),
                         GF2_128.Zero);

   -------------------------------------------------------------------
   --  Layer 2: the ports at V are the model's words. Block Bk's words
   --  at V, read at their ports, as Lemma_Block takes them: the message,
   --  the state before the block, and the witness (the schedule words
   --  16 to 63, the e and the a of each round, the state after).
   -------------------------------------------------------------------

   function Block_M (Bk : Block_Index; V : SA.Element_Array)
     return G.Message_Bits
   is ([for I in 0 .. 15 => Word_At (Msg_Port (Bk, I), V)])
   with Global => null, Pre => CVG.Model_Fits;

   function Block_H0 (Hw : H0_Recs; Bk : Block_Index; V : SA.Element_Array)
     return G.State_Bits
   is ([for J in Sha256.Word_Index =>
          Word_At (H0_Port (Hw, Bk, Natural (J)), V)])
   with Global => null, Pre => CVG.Model_Fits;

   function Block_X (Tw : Trace_Recs; Bk : Block_Index; V : SA.Element_Array)
     return G.Block_Witness
   is (G.Block_Witness'
         (W  => [for I in N.Schedule_Step => Word_At (Tw (Bk, I - 16).W, V)],
          E  => [for T in N.Round => Word_At (Tw (Bk, 48 + 2 * T).W, V)],
          A  => [for T in N.Round => Word_At (Tw (Bk, 49 + 2 * T).W, V)],
          H1 => [for J in Sha256.Word_Index =>
                   Word_At (Tw (Bk, 176 + Natural (J)).W, V)]))
   with Global => null, Pre => CVG.Model_Fits;

   --  Two words of bits with the same bits, as terms. Equality of the
   --  arrays (=) does not reach the provers' equality of terms; Same
   --  does (Logical_Equal), bit by bit.
   function Same_Bits (A, B : Gadgets.Word_Bits) return Boolean
   is (for all I in Gadgets.Bit_Index => SA.Same (A (I), B (I)))
   with Global => null;

   --  E_Words and A_Words as Lemma_E_Words and Lemma_A_Words give them.
   function E_Model
     (M : G.Message_Bits; H0 : G.State_Bits; X : G.Block_Witness;
      T : N.Round) return Gadgets.Words.Word_List
   is (Gadgets.Words.Word_List'
         [0 => G.Var_Bits (H0, X, T, 7),
          1 => G.Sigma_1_Form (G.Var_Bits (H0, X, T, 4)),
          2 => G.Ch_Form (G.Var_Bits (H0, X, T, 4), G.Var_Bits (H0, X, T, 5),
                          G.Var_Bits (H0, X, T, 6)),
          3 => Gadgets.Bits_Of (Sha256.Round_Constant (T)),
          4 => G.W_Bits (M, X, T),
          5 => G.Var_Bits (H0, X, T, 3),
          others => [others => GF2_128.Zero]])
   with Global => null;

   function A_Model
     (M : G.Message_Bits; H0 : G.State_Bits; X : G.Block_Witness;
      T : N.Round) return Gadgets.Words.Word_List
   is (Gadgets.Words.Word_List'
         [0 => G.Var_Bits (H0, X, T, 7),
          1 => G.Sigma_1_Form (G.Var_Bits (H0, X, T, 4)),
          2 => G.Ch_Form (G.Var_Bits (H0, X, T, 4), G.Var_Bits (H0, X, T, 5),
                          G.Var_Bits (H0, X, T, 6)),
          3 => Gadgets.Bits_Of (Sha256.Round_Constant (T)),
          4 => G.W_Bits (M, X, T),
          5 => G.Sigma_0_Form (G.Var_Bits (H0, X, T, 0)),
          6 => G.Maj_Form (G.Var_Bits (H0, X, T, 0), G.Var_Bits (H0, X, T, 1),
                           G.Var_Bits (H0, X, T, 2))])
   with Global => null;

   --  Two words given by the same values have the same bits at V.
   procedure Lemma_Same_Word_At (A, B : Word; V : SA.Element_Array)
   with Global => null,
        Pre  => CVG.Model_Fits and then Same_Word (A, B),
        Post => Same_Bits (Word_At (A, V), Word_At (B, V));

   --  The ports at V.
   procedure Lemma_W_Port_At
     (Tw : Trace_Recs; Bk : Block_Index; I : Natural; V : SA.Element_Array)
   with Global => null,
        Pre  => CVG.Model_Fits and then I < 64,
        Post => Same_Bits (Word_At (W_Port (Tw, Bk, I), V),
                           G.W_Bits (Block_M (Bk, V), Block_X (Tw, Bk, V),
                                     I));

   procedure Lemma_S_Port_At
     (Tw : Trace_Recs; Hw : H0_Recs; Bk : Block_Index; T : Natural;
      P  : State_Word; V : SA.Element_Array)
   with Global => null,
        Pre  => CVG.Model_Fits and then T <= 64,
        Post => Same_Bits (Word_At (S_Port (Tw, Hw, Bk, T, P), V),
                           G.Var_Bits (Block_H0 (Hw, Bk, V),
                                       Block_X (Tw, Bk, V), T,
                                       Sha256.Word_Index (P)));

   procedure Lemma_K_Port_At (T : Round_Index; V : SA.Element_Array)
   with Global => null,
        Pre  => CVG.Model_Fits,
        Post => Same_Bits (Word_At (K_Port (T), V),
                           Gadgets.Bits_Of (Sha256.Round_Constant (T)));

   --  Equal lists of words have the same bits.
   procedure Lemma_List_Same (L1, L2 : Gadgets.Words.Word_List)
   with Global => null,
        Pre  => L1 = L2,
        Post => (for all J in Gadgets.Words.Term_Index =>
                   Same_Bits (L1 (J), L2 (J)));

   --  The first K words of two lists have the same bits, as K explicit
   --  cases (the provers do not combine cases into a quantifier).
   function Same_Upto
     (L1, L2 : Gadgets.Words.Word_List; K : Gadgets.Words.Term_Upto)
      return Boolean
   is (if K = 0 then True
       else Same_Upto (L1, L2, K - 1)
            and then Same_Bits (L1 (K - 1), L2 (K - 1)))
   with Global => null, Subprogram_Variant => (Decreases => K);

   --  An assertion reads only its first K words and its output word.
   procedure Lemma_Assertion_Agree
     (L1, L2 : Gadgets.Words.Word_List; K : Gadgets.Words.Term_Count;
      A1, A2 : Gadgets.Word_Bits)
   with Global => null,
        Pre  => Same_Upto (L1, L2, K) and then Same_Bits (A1, A2),
        Post => SA.Same (Gadgets.Words.Assertion (L1, K, A1),
                         Gadgets.Words.Assertion (L2, K, A2));

   --  A schedule record at V: the model's assertion of word I holds.
   procedure Lemma_Sched_Words
     (R  : Sched_Rec; Tw : Trace_Recs; Bk : Block_Index; I : Sched_Index;
      Cx : CE.Context; V : SA.Element_Array)
   with Global => null,
        Pre  => CE.Context_Ok (Cx) and then Sched_Inst (R, Cx)
                and then Sched_Ports (R, Tw, Bk, I)
                and then Facts_At (Cx, V),
        Post => CVG.Model_Fits
                and then
                Gadgets.Words.Assertion
                  (G.Schedule_Words (Block_M (Bk, V), Block_X (Tw, Bk, V), I),
                   4, Block_X (Tw, Bk, V).W (I))
                = GF2_128.Zero;

   --  The two assertions of a round at V, one by one.
   procedure Lemma_Round_E
     (R  : Round_Rec; Tw : Trace_Recs; Hw : H0_Recs; Bk : Block_Index;
      T  : Round_Index; Cx : CE.Context; V : SA.Element_Array)
   with Global => null,
        Pre  => CE.Context_Ok (Cx) and then Round_Inst (R, Cx)
                and then Round_Ports (R, Tw, Hw, Bk, T)
                and then Facts_At (Cx, V)
                and then State_Bits_At (R, V),
        Post => CVG.Model_Fits
                and then
                Gadgets.Words.Assertion
                  (G.E_Words (Block_M (Bk, V), Block_H0 (Hw, Bk, V),
                              Block_X (Tw, Bk, V), T),
                   6, Block_X (Tw, Bk, V).E (T))
                = GF2_128.Zero;

   procedure Lemma_Round_A
     (R  : Round_Rec; Tw : Trace_Recs; Hw : H0_Recs; Bk : Block_Index;
      T  : Round_Index; Cx : CE.Context; V : SA.Element_Array)
   with Global => null,
        Pre  => CE.Context_Ok (Cx) and then Round_Inst (R, Cx)
                and then Round_Ports (R, Tw, Hw, Bk, T)
                and then Facts_At (Cx, V)
                and then State_Bits_At (R, V),
        Post => CVG.Model_Fits
                and then
                Gadgets.Words.Assertion
                  (G.A_Words (Block_M (Bk, V), Block_H0 (Hw, Bk, V),
                              Block_X (Tw, Bk, V), T),
                   7, Block_X (Tw, Bk, V).A (T))
                = GF2_128.Zero;

   --  A round record at V: the model's assertions of the new e and the
   --  new a of round T hold.
   procedure Lemma_Round_Words
     (R  : Round_Rec; Tw : Trace_Recs; Hw : H0_Recs; Bk : Block_Index;
      T  : Round_Index; Cx : CE.Context; V : SA.Element_Array)
   with Global => null,
        Pre  => CE.Context_Ok (Cx) and then Round_Inst (R, Cx)
                and then Round_Ports (R, Tw, Hw, Bk, T)
                and then Facts_At (Cx, V)
                and then State_Bits_At (R, V),
        Post => CVG.Model_Fits
                and then
                Gadgets.Words.Assertion
                  (G.E_Words (Block_M (Bk, V), Block_H0 (Hw, Bk, V),
                              Block_X (Tw, Bk, V), T),
                   6, Block_X (Tw, Bk, V).E (T))
                = GF2_128.Zero
                and then
                Gadgets.Words.Assertion
                  (G.A_Words (Block_M (Bk, V), Block_H0 (Hw, Bk, V),
                              Block_X (Tw, Bk, V), T),
                   7, Block_X (Tw, Bk, V).A (T))
                = GF2_128.Zero;

   --  A record of the new state at V: the model's assertion of word J
   --  of h1 holds.
   procedure Lemma_Final_Words
     (R  : Final_Rec; Tw : Trace_Recs; Hw : H0_Recs; Bk : Block_Index;
      J  : State_Word; Cx : CE.Context; V : SA.Element_Array)
   with Global => null,
        Pre  => CE.Context_Ok (Cx) and then Final_Inst (R, Cx)
                and then Final_Ports (R, Tw, Hw, Bk, J)
                and then Facts_At (Cx, V),
        Post => CVG.Model_Fits
                and then
                Gadgets.Words.Assertion
                  (G.H_Words (Block_H0 (Hw, Bk, V), Block_X (Tw, Bk, V),
                              Sha256.Word_Index (J)),
                   2, Block_X (Tw, Bk, V).H1 (Sha256.Word_Index (J)))
                = GF2_128.Zero;

   -------------------------------------------------------------------
   --  Layer 3: block Bk of the shape at V is the model's block, and
   --  Lemma_Block gives its compression.
   -------------------------------------------------------------------

   --  The shape's records of block Bk, complete: G1, the words, the
   --  schedule, the rounds and the new state (Shape_Ok's parts).
   function Shape_Block_Ok (Sh : Shape_State; Cx : CE.Context)
     return Boolean
   is (Shape_G1 (Sh, Cx) and then Shape_Words (Sh, Cx)
       and then Shape_Sched (Sh, Cx) and then Shape_Rounds (Sh, Cx)
       and then Shape_Final (Sh, Cx))
   with Global => null, Pre => CE.Context_Ok (Cx);

   --  A word unpacked from the elements of the traces has bits at V.
   procedure Lemma_Word_Bits_At
     (R  : Word_Rec; El : Word_Start; Sh : Shape_State; Cx : CE.Context;
      V  : SA.Element_Array)
   with Global => null,
        Pre  => CE.Context_Ok (Cx) and then Shape_G1 (Sh, Cx)
                and then Word_Rec_Ok (R, El, Sh.G1, Cx)
                and then Facts_At (Cx, V),
        Post => CVG.Model_Fits and then Gadgets.All_Bits (Word_At (R.W, V));

   --  The state before block Bk and the block's witness have bits at V.
   procedure Lemma_H0_Bits_At
     (Sh : Shape_State; Cx : CE.Context; Bk : Block_Index;
      V  : SA.Element_Array)
   with Global => null,
        Pre  => CE.Context_Ok (Cx) and then Shape_G1 (Sh, Cx)
                and then Shape_Words (Sh, Cx) and then Facts_At (Cx, V),
        Post => CVG.Model_Fits
                and then
                (for all J in Sha256.Word_Index =>
                   Gadgets.All_Bits (Block_H0 (Sh.Hw, Bk, V) (J)));

   procedure Lemma_X_Bits_At
     (Sh : Shape_State; Cx : CE.Context; Bk : Block_Index;
      V  : SA.Element_Array)
   with Global => null,
        Pre  => CE.Context_Ok (Cx) and then Shape_G1 (Sh, Cx)
                and then Shape_Words (Sh, Cx) and then Facts_At (Cx, V),
        Post => CVG.Model_Fits
                and then G.Witness_Bits (Block_X (Sh.Tw, Bk, V));

   --  The state a round reads has bits at V.
   procedure Lemma_State_Bits
     (R  : Round_Rec; Sh : Shape_State; Bk : Block_Index; T : Round_Index;
      V  : SA.Element_Array)
   with Global => null,
        Pre  => CVG.Model_Fits
                and then Round_Ports (R, Sh.Tw, Sh.Hw, Bk, T)
                and then G.Witness_Bits (Block_X (Sh.Tw, Bk, V))
                and then
                (for all J in Sha256.Word_Index =>
                   Gadgets.All_Bits (Block_H0 (Sh.Hw, Bk, V) (J))),
        Post => State_Bits_At (R, V);

   --  Every assertion of block Bk holds at V, on words of bits.
   procedure Lemma_Block_Assertions
     (Sh : Shape_State; Cx : CE.Context; Bk : Block_Index;
      V  : SA.Element_Array)
   with Global => null,
        Pre  => CE.Context_Ok (Cx) and then Shape_Block_Ok (Sh, Cx)
                and then Facts_At (Cx, V),
        Post => CVG.Model_Fits
                and then G.Witness_Bits (Block_X (Sh.Tw, Bk, V))
                and then
                (for all J in Sha256.Word_Index =>
                   Gadgets.All_Bits (Block_H0 (Sh.Hw, Bk, V) (J)))
                and then
                G.Assertions_Hold (Block_M (Bk, V), Block_H0 (Sh.Hw, Bk, V),
                                   Block_X (Sh.Tw, Bk, V));

   --  Block Bk at V: with the state before it the bits of S and its
   --  message the bits of Block, the values the witness decodes to
   --  satisfy the netlist, and the state after it is FIPS 180-4's
   --  compression (Lemma_Block, G4).
   procedure Lemma_Transform_Block
     (Sh : Shape_State; Cx : CE.Context; Bk : Block_Index;
      V  : SA.Element_Array; S : Sha256.State; Block : Bytes.Bytes_64)
   with Global => null,
        Pre  => CE.Context_Ok (Cx) and then Shape_Block_Ok (Sh, Cx)
                and then Facts_At (Cx, V)
                and then
                (for all J in Sha256.Word_Index =>
                   Block_H0 (Sh.Hw, Bk, V) (J) = Gadgets.Bits_Of (S (J)))
                and then
                (for all I in 0 .. 15 =>
                   Block_M (Bk, V) (I)
                   = Gadgets.Bits_Of (N.Message_Word (Block, I))),
        Post => CVG.Model_Fits
                and then
                N.Holds (G.Decoded (Block_M (Bk, V), Block_H0 (Sh.Hw, Bk, V),
                                    Block_X (Sh.Tw, Bk, V)),
                         S, Block)
                and then
                N.Output (G.Decoded (Block_M (Bk, V),
                                     Block_H0 (Sh.Hw, Bk, V),
                                     Block_X (Sh.Tw, Bk, V)))
                = Sha256.Trace.Compress_Spec (S, Block);

end Catalogue_Hash.Blocks;
