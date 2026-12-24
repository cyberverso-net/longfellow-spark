pragma SPARK_Mode (On);

with Catalogue_Polynomials_GF2_128;
with Catalogue_Values;

--  Max_Value_Terms: exact for the hash circuit's templates, not a power
--  of two (ADR 0099): the MAC's sum of 128 bits, and the variable of its
--  point. A value's size is paid in the check's time.
package Catalogue_Values_GF2_128 is new Catalogue_Values
  (CP              => Catalogue_Polynomials_GF2_128,
   Max_Value_Terms => 129,
   Max_Form        => 3);
