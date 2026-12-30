--  The catalogue's check of the rest of the registered hash circuit
--  (ADR 0099): the gadgets of assert_valid_hash_mdoc after the hash
--  (lib/circuits/mdoc/mdoc_hash.h 202 to 276) and the MAC
--  (lib/circuits/mac/mac_circuit.h), as a second run on the engine of
--  Catalogue_Hash, after its run.
--
--  The second run checks five check_index, the two dates, the device
--  key, the value digests, the item's fields and the MAC, in upstream's
--  order at 0d92f80c, the order in which scripts/bindings.py writes the
--  rest of the certificate's section (required_mso). It takes the bits
--  of the length that the first run hands out (Lb), and reads
--  Catalogue_Hash.Shape without writing it.
--
--  Nothing here is trusted. A template that misstated upstream's code
--  would make the check refuse the registered circuit; it could not
--  make a false statement about the circuit (ADR 0099, point 6).
--
--  Proof status: free of run-time errors (Silver), and Check's
--  postcondition, the first run's witness on acceptance. The records of
--  the second run and its theorem are added by the rest of block 5.
--  Partition catalogue.

pragma SPARK_Mode (On);

with Bytes;
with Circuit_Certificates;
with Circuit_Check_GF2_128;
with Circuit_Checker_GF2_128;
with Catalogue_Engine_GF2_128;
with Catalogue_Hash;
with Packed_Circuits_GF2_128;
with Sumcheck_Algebra_GF2_128;
with Proof_Levels;

package Catalogue_Mso is

   package CC renames Circuit_Certificates;
   package CK renames Circuit_Checker_GF2_128;
   package CE renames Catalogue_Engine_GF2_128;
   package CH renames Catalogue_Hash;
   package PC renames Packed_Circuits_GF2_128;
   package SA renames Sumcheck_Algebra_GF2_128;
   use type CE.Status;
   use type CH.Status;

   --  The layout of the inputs the second run reads: the positions of
   --  Mdoc_Relation.Hash, which is ghost, copied for the run. Public
   --  inputs from 0, private ones from CH.Public_Count.
   X_Value         : constant := 257;
   X_Id_Len        : constant := 769;
   X_Value_Len     : constant := 777;
   X_Now           : constant := 785;
   X_Av            : constant := 951;
   W_Dpk_X         : constant := 256;
   W_Dpk_Y         : constant := 512;
   W_Valid_Until   : constant := 80_004;
   W_Device_Key    : constant := 80_016;
   W_Value_Digests : constant := 80_028;
   W_Slots         : constant := 84_068;
   W_Slot_Lengths  : constant := 84_104;
   W_Perm          : constant := 84_152;

   --  The subfield boundary of the registered circuit: the public
   --  inputs and the private ones before the MAC's pads (ADR 0099,
   --  point 10).
   Subfield_Boundary : constant := CH.Public_Count + CH.W_Pads;

   --  The second run, after Catalogue_Hash.Run on the same engine and
   --  certificate, with the length's bits that run handed out. A
   --  refusal of the first run is kept.
   procedure Run
     (Cx : CE.Context;
      K  : CC.Certificate;
      E  : in out CE.Engine;
      Lb : CH.Len_Values)
   with
     Global => (In_Out => (CE.Run, CE.Last_Times, CE.Last_Assert)),
     Pre    =>
       (Proof_Only =>
          CE.Engine_Ok (E, K) and then CE.Context_Ok (Cx)
          and then CE.Run_Ok (CE.Run, E, Cx, K)
          and then (for all J in Lb'Range => CH.CVG.Valid (Lb (J)))),
     Post   =>
       (Proof_Only =>
          CE.Engine_Ok (E, K) and then CE.Run_Ok (CE.Run, E, Cx, K)
          and then (E.St = E.St'Old or else E.St /= CE.Running));

   --  The check of a circuit the walk accepts: both runs, then the
   --  whole section read.
   procedure Check
     (P  : PC.Packed_Circuit;
      K  : CC.Certificate;
      Cx : CE.Context;
      St : out CH.Status)
   with
     Global =>
       (In_Out => (CE.Run, CE.Last_Times, CE.Last_Assert, CH.Shape)),
     Pre    =>
       (Runtime    =>
          PC.Indices_Ok (P) and then PC.Layers_Ok (P)
          and then CC.Spans_Ok (K) and then K.NL = P.Last_Layer + 1
          and then P.Ninput in 1 .. 2 ** 22,
        Proof_Only =>
          PC.Valid (P) and then SA.Well_Formed (PC.Expand (P))
          and then CK.Accepts (P, K)
          and then K.NB <= CC.Max_Bindings and then K.NA <= CC.Max_Required
          and then CE.Context_Ok (Cx) and then CH.Forms_Of (P, K, Cx)),
     Post   =>
       (Proof_Only =>
          (if St = CH.Accepted then
             CH.Witness_Valid (P, K, Cx, CE.Run, CH.Shape)));

   --  The two checks on two files, as longfellow_check_circuit runs
   --  them: the walk, then, when it accepts and the circuit's header
   --  declares the relation's layout of the inputs and its subfield
   --  boundary, the catalogue's check. Boundary_Ok says whether the
   --  boundary is Subfield_Boundary; Catalogue_Run, whether the
   --  catalogue's check ran.
   type File_Result is record
      Walk          : Circuit_Check_GF2_128.Result;
      Boundary_Ok   : Boolean;
      Catalogue_Run : Boolean;
      Catalogue     : CH.Status;
   end record;

   procedure Check_Files
     (Circuit_File     : Bytes.Byte_Array;
      Certificate_File : Bytes.Byte_Array;
      R                : out File_Result)
   with
     Global =>
       (In_Out => (CE.Run, CE.Last_Times, CE.Last_Assert, CH.Shape)),
     Pre    => Circuit_File'First = 0 and then Certificate_File'First = 0;

end Catalogue_Mso;
