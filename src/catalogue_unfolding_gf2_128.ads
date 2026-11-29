pragma SPARK_Mode (On);

with Catalogue_Polynomials_GF2_128;
with Catalogue_Unfolding;

--  The unfolding of the catalogue over GF(2^128), with the limits of
--  ADR 0095: Max_Claim_Terms and Max_Substitutions. Max_Form_Slots is
--  the walk's Max_Slots (Circuit_Checker_GF2_128).
package Catalogue_Unfolding_GF2_128 is new Catalogue_Unfolding
  (CP                => Catalogue_Polynomials_GF2_128,
   Max_Claim_Terms   => 15_300,
   Max_Substitutions => 20,
   Max_Form_Slots    => 128);
