--  The theorem of the catalogue for the registered hash circuit
--  (ADR 0095): when the walk accepts the circuit and the catalogue's
--  check returns Accepted, every evaluation of the circuit that is OK
--  satisfies four clauses of the relation of block 1 on its inputs:
--  Bits, Chain, Zero_Tail and Length (Mdoc_Relation.Hash).
--
--  A child unit of Catalogue_Hash: it puts together the lemmas of the
--  clauses (Lemma_Hash_Bits, Chain.Lemma_Assert_Hash,
--  Tail.Lemma_Zero_Padding, Tail.Lemma_Extract_Vind), and its proof is
--  generated and run apart from the unit that runs the templates.
--
--  Nothing here is trusted and nothing executes: the lemma is ghost.
--
--  Proof status: proved, Gold over Lean lemmas (G1 and G3, register
--  rows L3 and L4), for every circuit, certificate, witness and
--  evaluation that meet the precondition. Its one premise that nothing
--  in this project proves is Evaluated_Ok, an evaluation that is OK
--  (row S1); that Check accepted the registered pair is row T9.
--  Partition catalogue-clauses; docs/guide/10-certified-circuits.md,
--  Sections 3.9 and 3.10.

pragma SPARK_Mode (On);

with Catalogue_Hash.Chain;
with Mdoc_Relation.Hash;

package Catalogue_Hash.Theorem
  with Ghost => Proof_Only
is

   package MH renames Mdoc_Relation.Hash;

   --  The valuation of the walk's lemma (Circuit_Checker.Lemma_Accepts)
   --  for an evaluation that is OK: the facts of the walk hold at V (the
   --  constant one included), and the variables of the inputs hold the
   --  public inputs X and the private inputs W. One call gives the V on
   --  which the lemmas of every clause are applied.
   procedure Lemma_Facts
     (P  : PC.Packed_Circuit; K : CC.Certificate; Cx : CE.Context;
      X, W : SA.Element_Array; Wr : SA.Seg_Array;
      V  : out SA.Element_Array)
   with
     Global => null,
     Pre    =>
       PC.Valid (P) and then SA.Well_Formed (PC.Expand (P))
       and then CK.Accepts (P, K)
       and then CE.Context_Ok (Cx)
       and then Forms_Of (P, K, Cx)
       and then Evaluated_Ok (P, X, W, Wr)
       and then V'First = 0 and then V'Length = Max_Vars,
     Post   =>
       Facts_At (Cx, V)
       and then Catalogue_Hash.Chain.X_Is_V (X, V)
       and then W'First = 0 and then W'Last = MH.Private_Count - 1
       and then Catalogue_Hash.Chain.W_Is_V (W, V);

   --  Lemma_Hash_Circuit at a given V, one where the facts of
   --  Lemma_Facts hold.
   procedure Lemma_Hash_Circuit_At
     (P  : PC.Packed_Circuit; K : CC.Certificate; Cx : CE.Context;
      Wt : CE.Witness; Sh : Shape_State;
      X, W : SA.Element_Array; Wr : SA.Seg_Array;
      V  : SA.Element_Array)
   with
     Global => null,
     Pre    =>
       PC.Valid (P) and then SA.Well_Formed (PC.Expand (P))
       and then CK.Accepts (P, K)
       and then CE.Context_Ok (Cx)
       and then Witness_Valid (P, K, Cx, Wt, Sh)
       and then Evaluated_Ok (P, X, W, Wr)
       and then V'First = 0 and then V'Length = Max_Vars
       and then Facts_At (Cx, V)
       and then W'First = 0 and then W'Last = MH.Private_Count - 1
       and then Catalogue_Hash.Chain.W_Is_V (W, V),
     Post   =>
       MH.Shape_Ok (X, W)
       and then MH.Bits (X, W)
       and then MH.Chain (MH.Decode_Private (W))
       and then MH.Zero_Tail (MH.Decode_Private (W))
       and then MH.Length (MH.Decode_Private (W));

   --  The registered hash circuit, with a valid witness, implies four
   --  clauses of the relation on every evaluation that is OK. V is the
   --  valuation of the circuit's variables that the walk's lemma
   --  (Circuit_Checker.Lemma_Accepts) gives for the evaluation.
   procedure Lemma_Hash_Circuit
     (P  : PC.Packed_Circuit; K : CC.Certificate; Cx : CE.Context;
      Wt : CE.Witness; Sh : Shape_State;
      X, W : SA.Element_Array; Wr : SA.Seg_Array;
      V  : out SA.Element_Array)
   with
     Global => null,
     Pre    =>
       PC.Valid (P) and then SA.Well_Formed (PC.Expand (P))
       and then CK.Accepts (P, K)
       and then CE.Context_Ok (Cx)
       and then Witness_Valid (P, K, Cx, Wt, Sh)
       and then Evaluated_Ok (P, X, W, Wr)
       and then V'First = 0 and then V'Length = Max_Vars,
     Post   =>
       MH.Shape_Ok (X, W)
       and then MH.Bits (X, W)
       and then MH.Chain (MH.Decode_Private (W))
       and then MH.Zero_Tail (MH.Decode_Private (W))
       and then MH.Length (MH.Decode_Private (W));

end Catalogue_Hash.Theorem;
