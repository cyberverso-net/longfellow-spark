--  CATALOGUE_KAT: the hostile cases of the catalogue's check (ADR 0095),
--  one for each status Catalogue_Hash.Check adds, on small instances.
--
--  The circuit is c1 of tests/vectors/checker.txt, written by hand in
--  gen_checker_vectors.py: inputs x1, x2, x3 (variables 1 to 3), the
--  declared variables 4 = x1 x2 and 5 = w1 (6 x1 + x2), and one
--  assertion, x1 x3 = 0. Its honest certificate gives the walk's counts;
--  the harness replaces the catalogue's section (the bindings and the
--  assertion terms) to make each case.
--
--  A small template drives the engine as Catalogue_Hash's templates do:
--  - Product: x1 times x2, a binding point after the product;
--  - Cube: (x1 x2) times (6 x1 + x2), a point after the product only;
--  - Assertion: x1 times x3, a point after it, then the required
--    assertion that the value is zero.
--  With the bindings 4, 5, none and the one assertion term, the run is
--  accepted. Each hostile case changes one thing: a binding, a term, the
--  length of the section, or one limit of the instance.
--
--  Bad_Plucker and Bindings_Left are the two tests Catalogue_Hash.Check
--  makes outside the engine: Plucker_Ok on the plucker's table, and
--  Catalogue_Engine.Section_Read at the end of the run. Both are tested
--  here on their own: Plucker_Ok on upstream's table and on two tables
--  with a constant term 0 or 1; Section_Read on a run of the template
--  that leaves a binding, then a term, unread.
--
--  The outputs as entries of the table of assertions (ADR 0099): c1's two
--  outputs, each named by its number after the terms, and each replaced
--  with the other's; c2, c1 with a zero output between the two (a term
--  of coefficient zero, so no slot and an empty meaning), whose entry
--  the table keeps and after which the last output is still found.
--  Max_Value_Terms of the registered instance, 129: a sum of 129
--  variables is a value, a 130th term is refused.
--
--  Test code, outside the proof perimeter: SPARK_Mode is Off. Built with
--  -gnata, so the library's executable contracts run. Reads the vector
--  file given as argument (default: tests/vectors/checker.txt).
--
--  Exit status: success only if at least one case ran and none failed.

pragma SPARK_Mode (Off);

with Catalogue_KAT_Cases;

procedure Catalogue_KAT is
   --  The test build checks the executable contracts; their copies of a
   --  claim (3 MB each) do not fit the main stack.
   task Runner with Storage_Size => 512 * 2 ** 20;
   task body Runner is
   begin
      Catalogue_KAT_Cases;
   end Runner;
begin
   null;
end Catalogue_KAT;
