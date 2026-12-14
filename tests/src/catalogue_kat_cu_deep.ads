--  Catalogue_KAT's unfolding over the polynomials of degree two at most.
--  A library unit, as Catalogue_KAT_CU_Many.
pragma SPARK_Mode (Off);
with Catalogue_KAT_CP_Deep;
with Catalogue_Unfolding;
package Catalogue_KAT_CU_Deep is new Catalogue_Unfolding
  (Catalogue_KAT_CP_Deep, Max_Claim_Terms => 15_300,
   Max_Substitutions => 20, Max_Form_Slots => 128);
