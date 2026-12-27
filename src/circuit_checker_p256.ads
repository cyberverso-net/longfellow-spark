--  Circuit_Checker_P256: the circuit checker over the base field of
--  P-256, for the signature circuit, with the limits of ADR 0100
--  measured on the registered one-attribute pair. Proof status: that of
--  Circuit_Checker.

pragma SPARK_Mode (On);

with Circuit_Checker;
with Sumcheck_Algebra_P256;
with Packed_Circuits_P256;

package Circuit_Checker_P256 is new Circuit_Checker
  (SA                 => Sumcheck_Algebra_P256,
   PC                 => Packed_Circuits_P256,
   Max_Form           => 2,
   Max_Terms_Per_Wire => 1_024,
   Max_Slots          => 1_024,
   Max_Layer_Slots    => 2 ** 18,
   Max_Vars           => 2 ** 18);
