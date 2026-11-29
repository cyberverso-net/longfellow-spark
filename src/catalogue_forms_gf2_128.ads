pragma SPARK_Mode (On);

with Catalogue_Forms;
with Circuit_Checker_GF2_128;
with Catalogue_Polynomials_GF2_128;
with Catalogue_Unfolding_GF2_128;

--  The table of forms over GF(2^128), for the walk of
--  Circuit_Checker_GF2_128, with the capacity of ADR 0095:
--  Max_Form_Pool, 2^23 slots.
package Catalogue_Forms_GF2_128 is new Catalogue_Forms
  (CK            => Circuit_Checker_GF2_128,
   CP            => Catalogue_Polynomials_GF2_128,
   CU            => Catalogue_Unfolding_GF2_128,
   Max_Form_Pool => 2 ** 23);
