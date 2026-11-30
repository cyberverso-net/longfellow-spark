pragma SPARK_Mode (On);

with Catalogue_Polynomials_GF2_128;
with Catalogue_Values;

package Catalogue_Values_GF2_128 is new Catalogue_Values
  (CP              => Catalogue_Polynomials_GF2_128,
   Max_Value_Terms => 64,
   Max_Form        => 3);
