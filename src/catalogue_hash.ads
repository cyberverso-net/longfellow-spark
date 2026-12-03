--  The catalogue's check of the registered hash circuit (ADR 0095): the
--  templates of upstream's gadget code at 0d92f80c, the required set of
--  the four clauses Bits, Chain, Zero_Tail and Length, and Check.
--
--  The templates are upstream's functions as written, over the values
--  of Catalogue_Values, each citing its lines:
--  - Logic, lib/circuits/logic/logic.h;
--  - BitAdder, lib/circuits/logic/bit_adder.h 93 to 140;
--  - BitPlucker, lib/circuits/logic/bit_plucker.h 104 to 170, with
--    Polynomial::eval, lib/algebra/polynomial.h 36 to 67;
--  - FlatSHA256Circuit, lib/circuits/sha/flatsha256_circuit.h.
--  The required set follows the layout of the inputs of
--  Mdoc_Relation.Hash, in the order of scripts/values-check.py, the
--  order in which scripts/bindings.py writes the certificate's section.
--
--  Nothing here is trusted. A template that misstated upstream's code,
--  or a required set that was too small, would make the check refuse
--  the registered circuit or the theorem fail to prove; it could not
--  make a false statement about the circuit.
--
--  Proof status: free of run-time errors (Silver). The witness that
--  Check's postcondition gives on acceptance comes with it (ADR 0095,
--  the theorem).

pragma SPARK_Mode (On);

with Bytes;
with Circuit_Certificates;
with Circuit_Check_GF2_128;
with Circuit_Checker_GF2_128;
with Gadgets.Bits;
with GF2_128;
with Catalogue_Engine_GF2_128;
with Catalogue_Forms_GF2_128;
with Catalogue_Polynomials_GF2_128;
with Catalogue_Values_GF2_128;
with Packed_Circuits_GF2_128;
with Sumcheck_Algebra_GF2_128;
with Proof_Levels;

package Catalogue_Hash is

   package CC renames Circuit_Certificates;
   package CK renames Circuit_Checker_GF2_128;
   package CE renames Catalogue_Engine_GF2_128;
   package PC renames Packed_Circuits_GF2_128;
   package SA renames Sumcheck_Algebra_GF2_128;
   package CF renames Catalogue_Forms_GF2_128;
   package CPG renames Catalogue_Polynomials_GF2_128;
   package CVG renames Catalogue_Values_GF2_128;

   type Status is
     (Accepted,
      Forms_Too_Large,         --  the forms or the assertion table
      Bad_Plucker,             --  a constant term of the plucker is 0 or 1
      Claim_Too_Large,
      Claim_Too_Deep,
      Too_Many_Substitutions,
      Claim_Mismatch,
      Bad_Binding,
      Not_An_Assertion,
      Bindings_Short,
      Bindings_Left);          --  bindings or terms left after the run

   --  The layout of the inputs: the positions of Mdoc_Relation.Hash,
   --  which is ghost, copied for the run (X then W, W from Public_Count).
   Public_Count : constant := 952;
   X_Id         : constant := 1;
   X_Tags       : constant := 945;
   W_E          : constant := 0;
   W_Count      : constant := 768;
   W_Message    : constant := 776;
   W_Blocks     : constant := 21_112;
   W_Valid_From : constant := 79_992;
   W_Item_Blocks  : constant := 81_064;
   W_Digest_Index : constant := 84_008;
   W_Pads       : constant := 84_160;
   Max_Blocks   : constant := 40;
   Trace_Size   : constant := 1_472;    --  one block's packed elements
   Prefix_Length : constant := 18;
   Input_Count  : constant := Public_Count + 84_166;

   --  The fact of the plucker that Check compares at each run: the
   --  constant term of each of the four plucking polynomials is neither
   --  0 nor 1 (ADR 0095). Check refuses with Bad_Plucker otherwise.
   function Plucker_Ok (C : Gadgets.Bits.Coefficients) return Boolean is
     (for all KB in Gadgets.Bits.Pluck_Index =>
        not GF2_128."=" (C (KB, 0), GF2_128.Zero)
        and then not GF2_128."=" (C (KB, 0), GF2_128.One))
   with Global => null;

   --  The required set, run on the engine.
   procedure Run
     (Cx : CE.Context;
      K  : CC.Certificate;
      E  : in out CE.Engine)
   with
     Global => (In_Out => CE.Run),
     Pre    =>
       (Proof_Only =>
          CE.Engine_Ok (E, K) and then CE.Context_Ok (Cx)
          and then CE.Run_Ok (CE.Run, E, Cx, K)),
     Post   =>
       (Proof_Only =>
          CE.Engine_Ok (E, K) and then CE.Run_Ok (CE.Run, E, Cx, K));

   --  The forms of the run are those Catalogue_Forms.Build lays out
   --  for the circuit and its certificate.
   function Forms_Of
     (P : PC.Packed_Circuit; K : CC.Certificate; Cx : CE.Context)
      return Boolean
   is (Cx.First = P.Ninput
       and then Cx.Pool'First = 1 and then Cx.Start'First = 0
       and then (for all J in 0 .. P.Last_Layer =>
                   CK.Out_Count (P, J) <= SA.Max_Wires)
       and then CF.Forms_Match (P, K, Cx.Pool.all, Cx.Start.all)
       and then CF.Asserts_Match (P, K, Cx.Asserts.all))
   with Ghost => Proof_Only, Global => null,
        Pre => CE.Context_Ok (Cx);

   --  What an acceptance gives (ADR 0095, the theorem): the forms and
   --  the assertion table are Build's; every binding and every term of
   --  the section was read, each bound point and each required
   --  assertion closing under the forms; and the plucker's constant
   --  terms are not 0 or 1. No quantifier over the values V.
   function Witness_Valid
     (P  : PC.Packed_Circuit; K : CC.Certificate; Cx : CE.Context;
      Wt : CE.Witness) return Boolean
   is (Forms_Of (P, K, Cx)
       and then CE.Points_Valid (Wt, Cx, K)
       and then CE.Asserts_Valid (Wt, Cx, K)
       and then Plucker_Ok (Gadgets.Bits.Interpolate))
   with Ghost => Proof_Only, Global => null,
        Pre => CE.Context_Ok (Cx);

   --  A valid witness, at values V where the facts of the walk hold
   --  and the constant is one, gives each bound point's equality, the
   --  bound variable has the value of the template's expression there,
   --  and each required assertion's zero.
   procedure Lemma_Witness_At
     (P  : PC.Packed_Circuit; K : CC.Certificate; Cx : CE.Context;
      Wt : CE.Witness; V : SA.Element_Array)
   with
     Ghost  => Proof_Only,
     Global => null,
     Pre    =>
       PC.Valid (P) and then SA.Well_Formed (PC.Expand (P))
       and then CK.Accepts (P, K)
       and then CE.Context_Ok (Cx)
       and then Witness_Valid (P, K, Cx, Wt)
       and then CK.Facts_Hold (P, K, V)
       and then SA.Same (CPG.V_At (V, 0), SA.One),
     Post   =>
       (for all I in 1 .. Wt.NB =>
          (if Wt.Points (I).Var /= 0 then
             CVG.Model_Fits
             and then
             SA.Same (CPG.V_At (V, Wt.Points (I).Var),
                      CVG.EvalV (Wt.Points (I).Expr, V))))
       and then
       (for all I in 1 .. Wt.NA =>
          CVG.Model_Fits
          and then SA.Same (CVG.EvalV (Wt.Asserts (I).X, V), SA.Zero));

   --  The check of a circuit the walk accepts, with the forms and the
   --  assertion table that Catalogue_Forms.Build gives for it.
   procedure Check
     (P  : PC.Packed_Circuit;
      K  : CC.Certificate;
      Cx : CE.Context;
      St : out Status)
   with
     Global => (In_Out => CE.Run),
     Pre    =>
       (Runtime    =>
          PC.Indices_Ok (P) and then PC.Layers_Ok (P)
          and then CC.Spans_Ok (K) and then K.NL = P.Last_Layer + 1
          and then P.Ninput in 1 .. 2 ** 22,
        Proof_Only =>
          PC.Valid (P) and then SA.Well_Formed (PC.Expand (P))
          and then CK.Accepts (P, K)
          and then K.NB <= CC.Max_Bindings and then K.NA <= CC.Max_Required
          and then CE.Context_Ok (Cx) and then Forms_Of (P, K, Cx)),
     Post   =>
       (Proof_Only =>
          (if St = Accepted then Witness_Valid (P, K, Cx, CE.Run)));

   --  The two checks on two files, as longfellow_check_circuit runs
   --  them: the walk (Circuit_Check), then, when it accepts, the
   --  catalogue's check. Catalogue_Run says whether the second ran.
   type File_Result is record
      Walk          : Circuit_Check_GF2_128.Result;
      Catalogue_Run : Boolean;
      Catalogue     : Status;
   end record;

   procedure Check_Files
     (Circuit_File     : Bytes.Byte_Array;
      Certificate_File : Bytes.Byte_Array;
      R                : out File_Result)
   with
     Global => (In_Out => CE.Run),
     Pre    => Circuit_File'First = 0 and then Certificate_File'First = 0;

end Catalogue_Hash;
