--  The clauses of the second run, from its records (ADR 0099): at an
--  evaluation of the circuit whose facts hold,
--  - check_index makes an index of the witness below the signed length
--    in bytes (the clause Index_Bound of Mdoc_Relation.Hash).
--
--  A child unit of Catalogue_Mso: it reads the records and their
--  predicates, and its proof is generated and run apart from the unit
--  that runs the templates.
--
--  Nothing here is trusted and nothing executes: every subprogram is a
--  ghost lemma.
--
--  Proof status: every lemma proved (Gold). Partition catalogue-mso.

pragma SPARK_Mode (On);

with Interfaces;
with GF2_128;
with Mdoc_Relation.Hash;
with Catalogue_Hash.Chain;

package Catalogue_Mso.Clauses
  with Ghost => Proof_Only
is

   package MH renames Mdoc_Relation.Hash;
   package C renames Catalogue_Hash.Chain;

   use type Interfaces.Unsigned_64;
   use type GF2_128.Element;

   --  N is below C exactly when, at the highest bit where they differ, C
   --  has 1: the comparison of lt_reduce over 12 bits.
   procedure Lemma_Bits_Above_12 (C, N : Interfaces.Unsigned_64)
   with Global => null,
        Pre  => C < 4_096 and then N < 4_096,
        Post => (for some K in 0 .. 11 =>
                   CH.Bit_Set (C, K) and then not CH.Bit_Set (N, K)
                   and then
                   (for all J in K + 1 .. 11 =>
                      CH.Bit_Set (C, J) = CH.Bit_Set (N, J)))
                = (N < C);

   --  Twelve elements that are bits lay out the index they encode.
   procedure Lemma_Index_Layout (A : SA.Element_Array; Pos : Natural)
   with Global => null,
        Pre  => Pos >= A'First and then A'Last >= 11
                and then Pos <= A'Last - 11
                and then (for all K in 0 .. 11 => MH.Is_Bit (A (Pos + K))),
        Post => (for all J in 0 .. 11 =>
                   CH.Bit_Set
                     (Interfaces.Unsigned_64 (MH.Index_At (A, Pos)), J)
                   = (A (Pos + J) = GF2_128.One));

   --  The length in bytes is the length's bits 3 to 14.
   procedure Lemma_Byte_Length_Bits (L : Interfaces.Unsigned_64)
   with Global => null,
        Pre  => MH.Length_Ok (L),
        Post => Interfaces.Unsigned_64 (MH.Byte_Length (L)) < 4_096
                and then
                (for all J in 0 .. 11 =>
                   CH.Bit_Set
                     (Interfaces.Unsigned_64 (MH.Byte_Length (L)), J)
                   = ((Interfaces.Shift_Right (L, J + 3) and 1) = 1));

   --  check_index at V: the bits of the index are the witness's.
   procedure Lemma_Index_Bits
     (R : Index_Rec; Pos : Natural; Hs : CH.Shape_State; Cx : CE.Context;
      V, W : SA.Element_Array)
   with Global => null,
        Pre  => CE.Context_Ok (Cx) and then Pos <= CH.W_Pads - 12
                and then Index_Ok (R, Pos, Hs, Cx)
                and then CH.Facts_At (Cx, V)
                and then W'First = 0 and then W'Last = MH.Private_Count - 1
                and then C.W_Is_V (W, V),
        Post => CVG.Model_Fits
                and then Wbits_At (R.Ix, 0, 12, V)
                and then
                (for all J in Ix_Bit =>
                   CH.B_Of (CVG.EvalV (R.Ix (J), V))
                   = CH.Bit_Set
                       (Interfaces.Unsigned_64 (MH.Index_At (W, Pos)), J));

   --  check_index at V: the placed bits are the length's in bytes.
   procedure Lemma_Mid_Bits
     (R : Index_Rec; Pos : Natural; Hs : CH.Shape_State; Cx : CE.Context;
      V, W : SA.Element_Array)
   with Global => null,
        Pre  => CE.Context_Ok (Cx) and then Pos <= CH.W_Pads
                and then Index_Ok (R, Pos, Hs, Cx)
                and then CH.Shape_Length (Hs, Cx)
                and then CH.Facts_At (Cx, V)
                and then W'First = 0 and then W'Last = MH.Private_Count - 1
                and then C.W_Is_V (W, V)
                and then MH.Bits_In (W, MH.W_E, MH.W_Blocks - MH.W_E),
        Post => CVG.Model_Fits
                and then MH.Length (MH.Decode_Private (W))
                and then Wbits_At (R.Mid, 0, 12, V)
                and then
                (for all J in Ix_Bit =>
                   CH.B_Of (CVG.EvalV (R.Mid (J), V))
                   = CH.Bit_Set
                       (Interfaces.Unsigned_64
                          (MH.Byte_Length
                             (MH.Signed_Length (MH.Decode_Private (W)))),
                        J));

   --  check_index: the index at Pos is below the signed length in
   --  bytes, which is whole bytes below 4,096.
   procedure Lemma_Index_Bound
     (R : Index_Rec; Pos : Natural; Hs : CH.Shape_State; Cx : CE.Context;
      V, W : SA.Element_Array)
   with Global => null,
        Pre  => CE.Context_Ok (Cx) and then Pos <= CH.W_Pads - 12
                and then Index_Ok (R, Pos, Hs, Cx)
                and then CH.Shape_Length (Hs, Cx)
                and then CH.Facts_At (Cx, V)
                and then W'First = 0 and then W'Last = MH.Private_Count - 1
                and then C.W_Is_V (W, V)
                and then MH.Bits_In (W, MH.W_E, MH.W_Blocks - MH.W_E),
        Post => MH.Index_Bound
                  (MH.Decode_Private (W), MH.Index_At (W, Pos));

end Catalogue_Mso.Clauses;
