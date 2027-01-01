--  SIG_TEMPLATES_KAT: the templates of the bits over P-256
--  (Catalogue_Sig.Templates, chapter 10 Section 4.5) run on a small
--  circuit over P-256, on the engine of the catalogue (#304).
--
--  The circuit and the sections of its certificate come from
--  tests/vectors/gen_sig_templates_vectors.py (tests/vectors/
--  sig_templates.txt). Each case runs one scenario, a sequence of
--  template calls, with one section, and checks:
--  - the engine's status at the end, and whether every entry of the
--    section was read;
--  - for a run that passes, the value of each result at every input
--    tried (every assignment of the bits, or a sample of them), from the
--    forms the proved walk gives the declared variables: the template's
--    Boolean function, or the plucker's bits at its four points.
--  The hostile cases change one thing in an honest section: a binding
--  cut, added, set to an input, beyond the variables or to another
--  variable; a term cut, added, not an assertion or another assertion.
--  The certificate's reader reads two sections whole and cut short.
--
--  Test code, outside the proof perimeter: SPARK_Mode is Off. Built with
--  -gnata, so the library's executable contracts run. Reads the vector
--  file given as argument (default: tests/vectors/sig_templates.txt).
--
--  Exit status: success only if at least one case ran and none failed.

pragma SPARK_Mode (Off);

with Sig_Templates_KAT_Cases;

procedure Sig_Templates_KAT is
   --  The engine's values over P-256 are about 82 KB each: they do not
   --  fit the main stack.
   task Runner with Storage_Size => 512 * 2 ** 20;
   task body Runner is
   begin
      Sig_Templates_KAT_Cases;
   end Runner;
begin
   null;
end Sig_Templates_KAT;
