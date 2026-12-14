--  Catalogue_KAT's unfolding with three terms in a claim (Claim_Too_Large).
--  A library unit, as Catalogue_KAT_CU_Many.
pragma SPARK_Mode (Off);
with Catalogue_Polynomials_GF2_128;
with Catalogue_Unfolding;
package Catalogue_KAT_CU_Large is new Catalogue_Unfolding
  (Catalogue_Polynomials_GF2_128, Max_Claim_Terms => 3,
   Max_Substitutions => 20, Max_Form_Slots => 128);
