--  Local_Check_P256: Local_Check over the base field of P-256, the
--  field of the signature circuit (ADR 0100). Proof status: that of
--  Local_Check.

pragma SPARK_Mode (On);

with Local_Check;
with Sumcheck_Algebra_P256;
with Field_P256.Laws;

package Local_Check_P256 is new Local_Check
  (SA         => Sumcheck_Algebra_P256,
   Lemma_Same => Field_P256.Laws.Lemma_Same);
