pragma SPARK_Mode (On);

with Circuit_Checker_P256;
with Catalogue_Polynomials_P256;
with Catalogue_Unfolding_P256;
with Catalogue_Forms_P256;
with Catalogue_Values_P256;
with Catalogue_Engine;

package Catalogue_Engine_P256 is new Catalogue_Engine
  (CK => Circuit_Checker_P256,
   CP => Catalogue_Polynomials_P256,
   CU => Catalogue_Unfolding_P256,
   CF => Catalogue_Forms_P256,
   CV => Catalogue_Values_P256);
