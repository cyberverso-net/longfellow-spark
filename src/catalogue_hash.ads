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
with Gadgets;
with Gadgets.Bits;
with Mdoc_Relation.Hash;
with GF2_128;
with Catalogue_Engine_GF2_128;
with Catalogue_Forms_GF2_128;
with Catalogue_Unfolding_GF2_128;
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
   use type CVG.Value;
   use type CE.Status;
   use type SA.Seg_Access;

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

   -------------------------------------------------------------------
   --  Run_Shape (ADR 0095): each required instance at its place in the
   --  layout, its ports fixed by the layout, the record of what the
   --  engine did there. Only whether a point was made, and the point,
   --  is data of the run: the engine decides it at run time from the
   --  bindings before it. Organised as the templates.
   -------------------------------------------------------------------

   --  assert_is_bit, logic.h 218 to 221: V V as the engine ran it (P,
   --  the product), then V - V V, as Sub writes it (Ng = -1 times P,
   --  T = V + Ng), required zero.
   type Is_Bit_Rec is record
      V        : CVG.Value;
      VV       : CE.Times_Rec;
      P, Ng, T : CVG.Value;
      A        : CE.Assert_Done;
   end record;

   function Is_Bit_Ok (B : Is_Bit_Rec; Cx : CE.Context) return Boolean is
     (CVG.Model_Fits
      and then CE.Times_Ok (B.VV, Cx)
      and then CVG.Same_Value (B.VV.X, B.V)
      and then CVG.Same_Value (B.VV.Y, B.V)
      and then CVG.Same_Value (B.VV.R, B.P)
      and then CVG.Is_Scaled (B.Ng, SA.Neg (SA.One), B.P)
      and then CVG.Is_Sum (B.T, B.V, B.Ng)
      and then CE.Done_Ok (B.A, B.T, Cx))
   with Ghost => Proof_Only, Global => null,
        Pre => CE.Context_Ok (Cx);

   --  The variables of the bit inputs: Bits (X, W) of
   --  Mdoc_Relation.Hash, the variable of an input its position.
   Last_Bit_Var : constant := Public_Count + W_Pads - 1;
   subtype Bit_Var is Positive range 1 .. Last_Bit_Var;

   function Is_Bit_Input (I : Bit_Var) return Boolean is
     (I in X_Id .. X_Tags - 1
      or else I in Public_Count + W_E .. Public_Count + W_Blocks - 1
      or else I in Public_Count + W_Valid_From
                   .. Public_Count + W_Item_Blocks - 1
      or else I in Public_Count + W_Digest_Index .. Public_Count + W_Pads - 1)
   with Global => null;

   type Bit_Recs is array (Bit_Var) of Is_Bit_Rec;

   type Shape_State is record
      Bits : Bit_Recs;
   end record;

   No_Bit : constant Is_Bit_Rec :=
     (V | P | Ng | T => CVG.Zero_Value, VV => CE.No_Times,
      A => CE.No_Done)
   with Ghost => Proof_Only;

   --  The records the run keeps (ghost state at the level Proof_Only).
   Shape : Shape_State := (Bits => [others => No_Bit])
   with Ghost => Proof_Only;

   --  Bits: each bit input asserted a bit (Logic::input, logic.h 976
   --  to 980), the port V the input's variable.
   function Shape_Bits (Sh : Shape_State; Cx : CE.Context) return Boolean
   is (for all I in Bit_Var =>
         (if Is_Bit_Input (I) then
            CVG.Same_Value (Sh.Bits (I).V, CVG.Var (I))
            and then Is_Bit_Ok (Sh.Bits (I), Cx)))
   with Ghost => Proof_Only, Global => null,
        Pre => CE.Context_Ok (Cx);

   function Run_Shape (Sh : Shape_State; Cx : CE.Context) return Boolean
   is (Shape_Bits (Sh, Cx))
   with Ghost => Proof_Only, Global => null,
        Pre => CE.Context_Ok (Cx);

   --  The required set, run on the engine. When the run is not refused,
   --  the records of its instances are those of Run_Shape.
   procedure Run
     (Cx : CE.Context;
      K  : CC.Certificate;
      E  : in out CE.Engine)
   with
     Global => (In_Out => (CE.Run, CE.Last_Times, CE.Last_Assert, Shape)),
     Pre    =>
       (Proof_Only =>
          CE.Engine_Ok (E, K) and then CE.Context_Ok (Cx)
          and then CE.Run_Ok (CE.Run, E, Cx, K)),
     Post   =>
       (Proof_Only =>
          CE.Engine_Ok (E, K) and then CE.Run_Ok (CE.Run, E, Cx, K)
          and then (if E.St = CE.Running then Run_Shape (Shape, Cx)));

   --  What an acceptance gives (ADR 0095, the theorem): the forms and
   --  the assertion table are Build's; every binding and every term of
   --  the section was read, each bound point and each required
   --  assertion closing under the forms; and the plucker's constant
   --  terms are not 0 or 1. No quantifier over the values V.
   function Witness_Valid
     (P  : PC.Packed_Circuit; K : CC.Certificate; Cx : CE.Context;
      Wt : CE.Witness; Sh : Shape_State) return Boolean
   is (Forms_Of (P, K, Cx)
       and then CE.Points_Valid (Wt, Cx, K)
       and then CE.Asserts_Valid (Wt, Cx, K)
       and then Run_Shape (Sh, Cx)
       and then Plucker_Ok (Gadgets.Bits.Interpolate))
   with Ghost => Proof_Only, Global => null,
        Pre => CE.Context_Ok (Cx);

   --  A valid witness, at values V where the facts of the walk hold
   --  and the constant is one, gives each bound point's equality, the
   --  bound variable has the value of the template's expression there,
   --  and each required assertion's zero.
   procedure Lemma_Witness_At
     (P  : PC.Packed_Circuit; K : CC.Certificate; Cx : CE.Context;
      Wt : CE.Witness; Sh : Shape_State; V : SA.Element_Array)
   with
     Ghost  => Proof_Only,
     Global => null,
     Pre    =>
       PC.Valid (P) and then SA.Well_Formed (PC.Expand (P))
       and then CK.Accepts (P, K)
       and then CE.Context_Ok (Cx)
       and then Witness_Valid (P, K, Cx, Wt, Sh)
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

   --  At values V where the forms hold, the constant is one and each
   --  entry of the assertion table has the product zero, an instance of
   --  assert_is_bit makes its port a bit (G1, Lemma_Output_Is_Bit).
   procedure Lemma_Is_Bit_At
     (B : Is_Bit_Rec; Cx : CE.Context; V : SA.Element_Array)
   with
     Ghost  => Proof_Only,
     Global => null,
     Pre    =>
       CE.Context_Ok (Cx) and then Is_Bit_Ok (B, Cx)
       and then Catalogue_Unfolding_GF2_128.Forms_Hold
                  (Cx.Pool.all, Cx.Start.all, Cx.First, V)
       and then SA.Same (CPG.V_At (V, 0), SA.One)
       and then
       (for all I in Cx.Asserts'Range =>
          SA.Same (SA."*" (CF.Meaning_At (Cx.Asserts (I).A, V),
                           CF.Meaning_At (Cx.Asserts (I).B, V)),
                   SA.Zero)),
     Post   => CVG.Model_Fits and then Gadgets.Is_Bit (CVG.EvalV (B.V, V));

   --  An evaluation of the circuit that is OK, with its inputs laid out
   --  as X followed by W: the premise of Circuit_Checker.Lemma_Accepts
   --  (ADR 0095, Evaluated_Ok), the constant one first.
   Private_Count : constant := Input_Count - Public_Count;

   --  The variables of the walk's instance (Circuit_Checker_GF2_128).
   Max_Vars : constant := 2 ** 22;

   --  Each layer of Wr holds over the one below it, as the evaluation
   --  computes it.
   function Layers_Ok (P : PC.Packed_Circuit; Wr : SA.Seg_Array)
     return Boolean
   is (for all J in 0 .. P.Last_Layer =>
         Wr (J)'Length = CK.Out_Count (P, J)
         and then SA.Layer_Holds_Seg (PC.Expand (P), Wr (J).all,
                                      Wr (J + 1).all, J)
         and then SA.Layer_Z_Seg (PC.Expand (P), Wr (J + 1).all, J))
   with Ghost => Proof_Only, Global => null,
        Pre => PC.Valid (P) and then SA.Well_Formed (PC.Expand (P))
               and then Wr'First = 0 and then Wr'Last = P.Last_Layer + 1
               and then (for all L in Wr'Range =>
                           Wr (L) /= null and then Wr (L)'First = 0);

   function Evaluated_Ok
     (P : PC.Packed_Circuit; X, W : SA.Element_Array; Wr : SA.Seg_Array)
      return Boolean
   is (X'First = 0 and then X'Length = Public_Count
       and then W'First = 0 and then W'Length = Private_Count
       and then P.Ninput = Input_Count
       and then SA.Same (X (0), SA.One)
       and then Wr'First = 0 and then Wr'Last = P.Last_Layer + 1
       and then (for all L in Wr'Range =>
                   Wr (L) /= null and then Wr (L)'First = 0)
       and then Wr (P.Last_Layer + 1)'Length = P.Ninput
       and then (for all I in 0 .. Public_Count - 1 =>
                   SA.Same (Wr (P.Last_Layer + 1) (I), X (I)))
       and then (for all I in Public_Count .. Input_Count - 1 =>
                   SA.Same (Wr (P.Last_Layer + 1) (I),
                            W (I - Public_Count)))
       and then Layers_Ok (P, Wr)
       and then (for all G in 0 .. P.Noutput - 1 =>
                   GF2_128."=" (Wr (0) (G), GF2_128.Zero)))
   with Ghost => Proof_Only, Global => null,
        Pre => PC.Valid (P) and then SA.Well_Formed (PC.Expand (P));

   --  The clause Bits of the theorem (ADR 0095): with a valid witness,
   --  every bit input of an evaluation that is OK is 0 or 1.
   procedure Lemma_Hash_Bits
     (P  : PC.Packed_Circuit; K : CC.Certificate; Cx : CE.Context;
      Wt : CE.Witness; Sh : Shape_State;
      X, W : SA.Element_Array; Wr : SA.Seg_Array;
      V  : out SA.Element_Array)
   with
     Ghost  => Proof_Only,
     Global => null,
     Pre    =>
       PC.Valid (P) and then SA.Well_Formed (PC.Expand (P))
       and then CK.Accepts (P, K)
       and then CE.Context_Ok (Cx)
       and then Witness_Valid (P, K, Cx, Wt, Sh)
       and then Evaluated_Ok (P, X, W, Wr)
       and then V'First = 0 and then V'Length = Max_Vars,
     Post   =>
       Mdoc_Relation.Hash.Shape_Ok (X, W)
       and then Mdoc_Relation.Hash.Bits (X, W);

   --  The check of a circuit the walk accepts, with the forms and the
   --  assertion table that Catalogue_Forms.Build gives for it.
   procedure Check
     (P  : PC.Packed_Circuit;
      K  : CC.Certificate;
      Cx : CE.Context;
      St : out Status)
   with
     Global => (In_Out => (CE.Run, CE.Last_Times, CE.Last_Assert, Shape)),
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
          (if St = Accepted then Witness_Valid (P, K, Cx, CE.Run, Shape)));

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
     Global => (In_Out => (CE.Run, CE.Last_Times, CE.Last_Assert, Shape)),
     Pre    => Circuit_File'First = 0 and then Certificate_File'First = 0;

end Catalogue_Hash;
