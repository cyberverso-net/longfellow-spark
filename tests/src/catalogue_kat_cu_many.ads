--  Catalogue_KAT's unfolding with one substitution (Too_Many_Substitutions).
--  A library unit: GNAT 16.1 does not instantiate Catalogue_Unfolding
--  inside another unit ("missing body"; docs/guide/verification-approach.md).
pragma SPARK_Mode (Off);
with Catalogue_Polynomials_GF2_128;
with Catalogue_Unfolding;
package Catalogue_KAT_CU_Many is new Catalogue_Unfolding
  (Catalogue_Polynomials_GF2_128, Max_Claim_Terms => 15_300,
   Max_Substitutions => 1, Max_Form_Slots => 128);
