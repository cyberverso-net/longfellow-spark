pragma SPARK_Mode (On);

with Circuit_Checker_GF2_128;
with Catalogue_Polynomials_GF2_128;
with Catalogue_Unfolding_GF2_128;
with Catalogue_Forms_GF2_128;
with Catalogue_Values_GF2_128;
with Catalogue_Engine;

package Catalogue_Engine_GF2_128 is new Catalogue_Engine
  (CK => Circuit_Checker_GF2_128,
   CP => Catalogue_Polynomials_GF2_128,
   CU => Catalogue_Unfolding_GF2_128,
   CF => Catalogue_Forms_GF2_128,
   CV => Catalogue_Values_GF2_128);
