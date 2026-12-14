--  Catalogue_KAT's polynomials of degree two at most (Claim_Too_Deep).
pragma SPARK_Mode (Off);
with Sumcheck_Algebra_GF2_128;
with Field_GF2_128.Laws;
with Catalogue_Polynomials;
package Catalogue_KAT_CP_Deep is new Catalogue_Polynomials
  (Sumcheck_Algebra_GF2_128, Max_Degree => 2, Max_Terms => 2 ** 15,
   Lemma_Same => Field_GF2_128.Laws.Lemma_Same);
