--  Field_GF2_128.Laws: the predefined equality of two elements gives Same
--  (ADR 0066), and their difference gives not Same (ADR 0095: the
--  catalogue's comparison of the plucker's constant terms). In a unit of
--  its own: in the body of Field_GF2_128, which implements Same, the
--  provers do not establish it.
--
--  Documentation: docs/guide/03-sumcheck.md, Section 3.1. Proof status:
--  the lemmas are proved. Their bodies are in SPARK, null, and GNATprove
--  proves each postcondition from its precondition (partition
--  primitives). The proof uses only the annotation Logical_Equal of Same,
--  by which the provers read Same as the equality of the element type;
--  that Same's body, outside SPARK, computes that equality is row T6.
--  They are at the level Proof_Only (row T8).

pragma SPARK_Mode (On);

with Proof_Levels;

package Field_GF2_128.Laws is

   procedure Lemma_Same (X, Y : GF2_128.Element) with
     Ghost  => Proof_Only,
     Global => null,
     Pre    => X = Y,
     Post   => Same (X, Y);

   procedure Lemma_Not_Same (X, Y : GF2_128.Element) with
     Ghost  => Proof_Only,
     Global => null,
     Pre    => X /= Y,
     Post   => not Same (X, Y);

end Field_GF2_128.Laws;
