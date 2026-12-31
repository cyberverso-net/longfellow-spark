pragma SPARK_Mode (On);

with Catalogue_Polynomials_P256;
with Catalogue_Unfolding;

--  The unfolding of the catalogue over the base field of P-256, with
--  the limits of ADR 0100: Max_Claim_Terms and Max_Substitutions.
--  Max_Form_Slots is the walk's Max_Slots (Circuit_Checker_P256).
package Catalogue_Unfolding_P256 is new Catalogue_Unfolding
  (CP                => Catalogue_Polynomials_P256,
   Max_Claim_Terms   => 2_048,
   Max_Substitutions => 1_025,
   Max_Form_Slots    => 1_024);
