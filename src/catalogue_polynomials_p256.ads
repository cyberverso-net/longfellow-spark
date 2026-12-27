pragma SPARK_Mode (On);

with Catalogue_Polynomials;
with Sumcheck_Algebra_P256;
with Field_P256.Laws;

--  The polynomials of the catalogue over the base field of P-256, with
--  the degree of ADR 0100, 10, the highest the signature circuit's
--  products reach before cancellation. Max_Terms is the capacity of a
--  polynomial, 2^15, as over GF(2^128): it holds, during a
--  substitution, the terms that cancel before the end, above the 2,048
--  terms of Max_Claim_Terms.
package Catalogue_Polynomials_P256 is new Catalogue_Polynomials
  (SA         => Sumcheck_Algebra_P256,
   Max_Degree => 10,
   Max_Terms  => 2 ** 15,
   Lemma_Same => Field_P256.Laws.Lemma_Same);
