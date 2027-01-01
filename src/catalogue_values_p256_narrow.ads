pragma SPARK_Mode (On);

with Catalogue_Polynomials_P256;
with Catalogue_Values;

--  The narrow values of the signature circuit's templates: every entry
--  of a vector of bits (the ports of a comparison, the operands of the
--  GF(2^128) product, the plucker's bits) has at most 27 terms, the
--  largest measured on the registered circuit. Over the same
--  polynomials as Catalogue_Values_P256, so a narrow value is widened
--  by copying its terms; a value of more than 27 terms is refused, not
--  narrowed. A vector of 256 narrow values takes 0.55 MB, where full
--  values would take 21 MB.
package Catalogue_Values_P256_Narrow is new Catalogue_Values
  (CP              => Catalogue_Polynomials_P256,
   Max_Value_Terms => 27,
   Max_Form        => 2);
