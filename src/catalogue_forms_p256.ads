pragma SPARK_Mode (On);

with Catalogue_Forms;
with Circuit_Checker_P256;
with Catalogue_Polynomials_P256;
with Catalogue_Unfolding_P256;

--  The table of forms over the base field of P-256, for the walk of
--  Circuit_Checker_P256, with the capacity of ADR 0100: Max_Form_Pool,
--  2^19 slots.
package Catalogue_Forms_P256 is new Catalogue_Forms
  (CK            => Circuit_Checker_P256,
   CP            => Catalogue_Polynomials_P256,
   CU            => Catalogue_Unfolding_P256,
   Max_Form_Pool => 2 ** 19);
