pragma SPARK_Mode (On);

with Catalogue_Polynomials;
with Sumcheck_Algebra_GF2_128;
with Field_GF2_128.Laws;

--  The polynomials of the catalogue over GF(2^128), with the limit of
--  ADR 0095 on the degree, Max_Claim_Degree. Max_Terms is the capacity
--  of a polynomial, 2^15: it holds, during a substitution, the terms
--  that cancel before the end, above the 15,300 terms of
--  Max_Claim_Terms, which Catalogue_Unfolding checks after each
--  substitution.
package Catalogue_Polynomials_GF2_128 is new Catalogue_Polynomials
  (SA         => Sumcheck_Algebra_GF2_128,
   Max_Degree => 18,
   Max_Terms  => 2 ** 15,
   Lemma_Same => Field_GF2_128.Laws.Lemma_Same);
