pragma SPARK_Mode (On);

with Catalogue_Polynomials_P256;
with Catalogue_Values;

--  Max_Value_Terms: exact for the signature circuit's largest values,
--  not a power of two (ADR 0100): the reconstructions of the scalars,
--  the end of the curve's loop and the sums of the MAC. A value's size
--  is paid in the check's time.
package Catalogue_Values_P256 is new Catalogue_Values
  (CP              => Catalogue_Polynomials_P256,
   Max_Value_Terms => 1_027,
   Max_Form        => 2);
