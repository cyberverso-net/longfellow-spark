--  The clauses Zero_Tail and Length of the relation, from the records of
--  the run of the registered hash circuit (ADR 0095): at an evaluation
--  of the circuit whose facts hold,
--  - assert_zero_padding makes every byte from block nb on zero;
--  - find_len gives the 64 bits of the length in the last eight bytes
--    of block nb, and extract_vind's zero bits make it whole bytes below
--    4,096 bytes.
--
--  A child unit of Catalogue_Hash: it reads the records and their
--  predicates, and its proof is generated and run apart from the unit
--  that runs the templates.
--
--  Nothing here is trusted and nothing executes: every subprogram is a
--  ghost lemma.
--
--  Proof status: every lemma proved (Gold). Partition
--  catalogue-clauses; docs/guide/10-certified-circuits.md, Section 3.9.

pragma SPARK_Mode (On);

with Catalogue_Hash.Chain;

package Catalogue_Hash.Tail
  with Ghost => Proof_Only
is

   package MH renames Mdoc_Relation.Hash;
   package C renames Catalogue_Hash.Chain;

   use type Interfaces.Unsigned_64;

   --  assert_zero_padding: every byte from block nb on is zero.
   procedure Lemma_Zero_Padding
     (Sh : Shape_State; Cx : CE.Context; V, W : SA.Element_Array)
   with Global => null,
        Pre  => CE.Context_Ok (Cx) and then Shape_Zero (Sh, Cx)
                and then Facts_At (Cx, V)
                and then W'First = 0 and then W'Last = MH.Private_Count - 1
                and then C.W_Is_V (W, V)
                and then MH.Bits_In (W, MH.W_E, MH.W_Blocks - MH.W_E),
        Post => MH.Zero_Tail (MH.Decode_Private (W));

   --  find_len: bit J of the length at V is bit J of the signed length.
   procedure Lemma_Find_Len
     (Sh : Shape_State; Cx : CE.Context; V, W : SA.Element_Array)
   with Global => null,
        Pre  => CE.Context_Ok (Cx) and then Shape_Length (Sh, Cx)
                and then Facts_At (Cx, V)
                and then W'First = 0 and then W'Last = MH.Private_Count - 1
                and then C.W_Is_V (W, V)
                and then MH.Bits_In (W, MH.W_E, MH.W_Blocks - MH.W_E),
        Post => CVG.Model_Fits
                and then
                (for all J in Len_Bit =>
                   Is_B (CVG.EvalV (Sh.Lg.Ln (Max_Blocks - 1, J).S, V))
                   and then
                   B_Of (CVG.EvalV (Sh.Lg.Ln (Max_Blocks - 1, J).S, V))
                   = ((Interfaces.Shift_Right
                         (MH.Signed_Length (MH.Decode_Private (W)), J)
                       and 1) = 1));

   --  extract_vind: the zero bits make the signed length whole bytes
   --  below 4,096 bytes.
   procedure Lemma_Extract_Vind
     (Sh : Shape_State; Cx : CE.Context; V, W : SA.Element_Array)
   with Global => null,
        Pre  => CE.Context_Ok (Cx) and then Shape_Length (Sh, Cx)
                and then Facts_At (Cx, V)
                and then W'First = 0 and then W'Last = MH.Private_Count - 1
                and then C.W_Is_V (W, V)
                and then MH.Bits_In (W, MH.W_E, MH.W_Blocks - MH.W_E),
        Post => MH.Length (MH.Decode_Private (W));

end Catalogue_Hash.Tail;
