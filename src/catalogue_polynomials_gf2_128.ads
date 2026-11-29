pragma SPARK_Mode (On);

with Catalogue_Polynomials;
with Sumcheck_Algebra_GF2_128;
with Field_GF2_128.Laws;

--  The polynomials of the catalogue over GF(2^128), with the limits of
--  ADR 0095: Max_Claim_Degree and Max_Claim_Terms.
package Catalogue_Polynomials_GF2_128 is new Catalogue_Polynomials
  (SA         => Sumcheck_Algebra_GF2_128,
   Max_Degree => 18,
   Max_Terms  => 15_300,
   Lemma_Same => Field_GF2_128.Laws.Lemma_Same);
