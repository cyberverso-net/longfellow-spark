--  Catalogue_Forms: the table of the forms of the declared variables,
--  which the catalogue's claims are unfolded with (ADR 0095), generic
--  over the walk and the unfolding.
--
--  A declared variable is a wire of the circuit that the walk did not
--  keep as its slots (Circuit_Checker, the kind rule): the walk numbers
--  it, and its form is its slots, each a coefficient times a monomial
--  v_A * v_B. Build follows the walk over the layers, from the last to
--  layer 0, computes each layer's slots and meanings with
--  Layer_Coefficients and Next_Layer, and copies the slots of each
--  declared wire, in the order of its variable, into one table: Pool
--  holds the slots, and Start (X) .. Start (X + 1) - 1 are the slots of
--  declared variable Ninput + X, as Catalogue_Unfolding reads them.
--
--  What is proved:
--  - Build lays out the model's slots: Forms_Match, slot by slot, the
--    monomial of Mono_End and a coefficient Same to Coef_End;
--  - Lemma_Forms_Hold: where the facts of the walk hold (Facts_Hold,
--    which Lemma_Accepts gives for an evaluation that is OK), each
--    declared variable is the value of its form in the table
--    (Catalogue_Unfolding.Forms_Hold), the premise of Lemma_Closed;
--  - Build also lays out the table of assertions: the circuit's
--    assertion terms, then its outputs (Asserts_Match), and
--    Lemma_Entry_Zero gives each entry's product zero where the facts
--    hold, an output's from Outputs_Zero (ADR 0099).
--
--  Documentation: docs/guide/10-certified-circuits.md, the section on
--  the catalogue. Decisions: ADR 0095, ADR 0099.
--
--  Proof status (per instance): Gold on Forms_Match and
--  Lemma_Forms_Hold; Silver on the status (the table's capacity).
--
--  Trusted: as Circuit_Checker and Catalogue_Polynomials (register rows
--  T6, T8).
--
--  Constant-time discipline (ADR 0006): NOT APPLICABLE, the circuits
--  and their certificates are public data (ADR 0037; register row S4).

pragma SPARK_Mode (On);

with Proof_Levels;
with Circuit_Checker;
with Catalogue_Polynomials;
with Catalogue_Unfolding;

generic
   with package CK is new Circuit_Checker (<>);
   with package CP is new Catalogue_Polynomials (SA => CK.SA, others => <>);
   with package CU is new Catalogue_Unfolding (CP => CP, others => <>);
   --  The slots of all declared variables together.
   Max_Form_Pool : Positive;
package Catalogue_Forms is

   package SA renames CK.SA;
   package PC renames CK.PC;
   package CC renames CK.CC;

   type Forms_Status is
     (Built,
      Forms_Too_Large);  --  more than Max_Form_Pool slots, or variables

   type Pool_Access is access CU.Slot_Pool;
   type Start_Access is access CU.Start_Array;

   --  The circuit's assertion terms, for the catalogue's required
   --  assertions to name: each with its number among all the terms of
   --  the circuit, from 1 in the order of the walk (scripts/bindings.py
   --  numbers them so), and the two meanings its product reads, of the
   --  wires H1 and H0 of the layer below. The product of the two is
   --  zero where the facts hold (Asserts_Hold of the checker). Then the
   --  circuit's outputs, numbered after all the terms, output G as the
   --  count of terms plus one plus G (ADR 0099).
   --  With defaults, so that the table is allocated in place.
   type Meaning is record
      S : CK.Form_Shape := CK.No_Shape;
      C : CK.Coef_List := CK.No_Coefs;
   end record;
   --  Layer and Index name the term in the circuit, for the proof that
   --  the entry is the term's (Asserts_Match).
   type Assert_Entry is record
      Term  : Positive := 1;
      A, B  : Meaning;      --  the meanings of H1 and H0
      Layer : Natural := 0;
      Index : Natural := 0;
   end record;
   type Assert_Table is array (Positive range <>) of Assert_Entry;
   type Assert_Access is access Assert_Table;

   -------------------------------------------------------------------
   --  The assertion table as the model's assertion terms
   -------------------------------------------------------------------

   --  The meaning M is the shape Sh with the coefficients C.
   function Same_Meaning
     (M : Meaning; Sh : CK.Form_Shape; C : CK.Coef_List) return Boolean
   is (M.S.N = Sh.N
       and then (for all E in CK.Entry_Index =>
                   M.S.V (E) = Sh.V (E) and then SA.Same (M.C (E), C (E))))
   with Ghost => Proof_Only, Global => null;

   --  Entry Ent is the term Index of layer Layer, an assertion term (its
   --  constant is zero), with the meanings of the wires H1 and H0 it
   --  reads, as the walk's model has them.
   function Entry_Is
     (P : PC.Packed_Circuit; K : CC.Certificate; Ent : Assert_Entry)
      return Boolean
   is (Ent.Layer <= P.Last_Layer
       and then Ent.Index in 1 .. CK.Len (P, Ent.Layer)
       and then SA.F."=" (CK.TT (P, Ent.Layer, Ent.Index).K, SA.Zero)
       and then
       Same_Meaning
         (Ent.A,
          CK.Shape_At (CK.Reads (P, K, Ent.Layer),
                       CK.TT (P, Ent.Layer, Ent.Index).H1),
          CK.Coefs_At (CK.Read_Coefs (P, K, Ent.Layer),
                       CK.TT (P, Ent.Layer, Ent.Index).H1))
       and then
       Same_Meaning
         (Ent.B,
          CK.Shape_At (CK.Reads (P, K, Ent.Layer),
                       CK.TT (P, Ent.Layer, Ent.Index).H0),
          CK.Coefs_At (CK.Read_Coefs (P, K, Ent.Layer),
                       CK.TT (P, Ent.Layer, Ent.Index).H0)))
   with Ghost => Proof_Only, Global => null;

   --  Entry Ent is output G of the circuit, G = Ent.Index - Len (P, 0) - 1:
   --  numbered on layer 0 after its terms, with the meaning of output
   --  wire G as its first (ADR 0099). The circuit says each output is
   --  zero (Outputs_Zero of the checker), so the entry's product is zero
   --  whatever its second meaning; Build gives it the constant one.
   function Output_Is
     (P : PC.Packed_Circuit; K : CC.Certificate; Ent : Assert_Entry)
      return Boolean
   is (Ent.Layer = 0
       and then CK.Len (P, 0) <= SA.Max_Terms
       and then Ent.Index > CK.Len (P, 0)
       and then Ent.Index - CK.Len (P, 0) - 1 < CK.Out_Count (P, 0)
       and then Ent.Index - CK.Len (P, 0) - 1 <= SA.Max_Wires
       and then
       Same_Meaning
         (Ent.A,
          CK.Out_Shape (P, K, 0, CK.Reads (P, K, 0), CK.First_Var (P, K, 0),
                        Ent.Index - CK.Len (P, 0) - 1),
          CK.Coefs_At (CK.Out_Coefs (P, K, 0, CK.Reads (P, K, 0),
                                     CK.Read_Coefs (P, K, 0)),
                       Ent.Index - CK.Len (P, 0) - 1)))
   with Ghost => Proof_Only, Global => null;

   --  Every entry is an assertion term of the circuit, or one of its
   --  outputs, or has the empty meaning (an entry the table was
   --  allocated with and not filled).
   function Asserts_Match
     (P : PC.Packed_Circuit; K : CC.Certificate; T : Assert_Table)
      return Boolean
   is (for all I in T'Range =>
         T (I).A.S.N = 0 or else Entry_Is (P, K, T (I))
         or else Output_Is (P, K, T (I)))
   with Ghost => Proof_Only, Global => null;

   --  The value of a meaning at V.
   function Meaning_At (M : Meaning; V : SA.Element_Array) return SA.Element
   is (CK.Eval_Meaning (M.S, M.C, V, M.S.N))
   with Ghost => Proof_Only, Global => null;

   -------------------------------------------------------------------
   --  The table as the model's slots
   -------------------------------------------------------------------

   --  The place among the declared variables, from 0, of declared wire
   --  G of layer J: its variable less the inputs.
   function Decl_Index
     (P : PC.Packed_Circuit; K : CC.Certificate; J, G : Natural)
      return Integer
   is (CK.First_Var (P, K, J)
       + CK.Declared_Before (P, K, J, CK.Reads (P, K, J), G) - P.Ninput)
   with Ghost => Proof_Only, Global => null,
        Pre => J <= P.Last_Layer and then G <= SA.Max_Wires;

   --  Declared wire G of layer J has its slots in the table, at a place
   --  before Lim_S and slots before Lim_P.
   function Wire_Match
     (P     : PC.Packed_Circuit; K : CC.Certificate; J, G : Natural;
      Pool  : CU.Slot_Pool; Start : CU.Start_Array;
      Lim_S : Natural; Lim_P : Natural) return Boolean
   is (Decl_Index (P, K, J, G) >= 0
       and then Decl_Index (P, K, J, G) < Lim_S
       and then Lim_S <= Start'Last
       and then Start (Decl_Index (P, K, J, G))
                <= Start (Decl_Index (P, K, J, G) + 1)
       and then Start (Decl_Index (P, K, J, G) + 1) <= Lim_P
       and then Lim_P <= Pool'Last
       and then Start (Decl_Index (P, K, J, G) + 1)
                - Start (Decl_Index (P, K, J, G))
                = CK.Count_Of (P, K, J, G)
       and then
       (for all S in 0 .. CK.Count_Of (P, K, J, G) - 1 =>
          Pool (Start (Decl_Index (P, K, J, G)) + S + 1).A
          = CK.Mono_End (P, K, J, CK.Reads (P, K, J), G, S).A
          and then Pool (Start (Decl_Index (P, K, J, G)) + S + 1).B
                   = CK.Mono_End (P, K, J, CK.Reads (P, K, J), G, S).B
          and then
          SA.Same (Pool (Start (Decl_Index (P, K, J, G)) + S + 1).C,
                   CK.Coef_End (P, K, J, CK.Reads (P, K, J),
                                CK.Read_Coefs (P, K, J), G, S))))
   with Ghost => Proof_Only, Global => null,
        Annotate => (GNATprove, Hide_Info, "Expression_Function_Body"),
        Pre => J <= P.Last_Layer and then G <= SA.Max_Wires
               and then Pool'First = 1 and then Start'First = 0;

   --  Every declared wire of layer J has its slots in the table.
   function Layer_Match
     (P     : PC.Packed_Circuit; K : CC.Certificate; J : Natural;
      Pool  : CU.Slot_Pool; Start : CU.Start_Array;
      Lim_S : Natural; Lim_P : Natural) return Boolean
   is (for all G in 0 .. CK.Out_Count (P, J) - 1 =>
         (if not CK.Linear (P, K, J, CK.Reads (P, K, J), G) then
            Wire_Match (P, K, J, G, Pool, Start, Lim_S, Lim_P)))
   with Ghost => Proof_Only, Global => null,
        Annotate => (GNATprove, Hide_Info, "Expression_Function_Body"),
        Pre => J <= P.Last_Layer and then CK.Out_Count (P, J) <= SA.Max_Wires
               and then Pool'First = 1 and then Start'First = 0;

   --  The declared variables of the circuit: all of them, after layer 0.
   function Total_Declared
     (P : PC.Packed_Circuit; K : CC.Certificate) return Integer
   is (CK.First_Var (P, K, 0)
       + CK.Declared_Before (P, K, 0, CK.Reads (P, K, 0),
                             CK.Out_Count (P, 0))
       - P.Ninput)
   with Ghost => Proof_Only, Global => null,
        Pre => CK.Out_Count (P, 0) <= SA.Max_Wires;

   function Forms_Match
     (P    : PC.Packed_Circuit; K : CC.Certificate;
      Pool : CU.Slot_Pool; Start : CU.Start_Array) return Boolean
   is (Start'Last >= 0 and then Pool'Last >= 0
       and then Start'Last = Total_Declared (P, K)
       and then
       (for all J in 0 .. P.Last_Layer =>
          Layer_Match (P, K, J, Pool, Start, Start'Last, Pool'Last)))
   with Ghost => Proof_Only, Global => null,
        Pre => Pool'First = 1 and then Start'First = 0
               and then (for all J in 0 .. P.Last_Layer =>
                           CK.Out_Count (P, J) <= SA.Max_Wires);

   -------------------------------------------------------------------
   --  Building the table
   -------------------------------------------------------------------

   --  Builds the table for a circuit the walk accepts. On Built, Pool
   --  and Start hold the forms of every declared variable, and Asserts
   --  the circuit's assertion terms in the order of their numbers, then
   --  its outputs; otherwise all three are null.
   procedure Build
     (P       : PC.Packed_Circuit;
      K       : CC.Certificate;
      Pool    : out Pool_Access;
      Start   : out Start_Access;
      Asserts : out Assert_Access;
      St      : out Forms_Status)
   with
     Global => null,
     Pre    =>
       (Runtime    =>
          PC.Indices_Ok (P) and then PC.Layers_Ok (P)
          and then CC.Spans_Ok (K) and then K.NL = P.Last_Layer + 1
          and then P.Ninput in 1 .. CK.Max_Vars
          and then CK.Max_Slots <= CU.Max_Form_Slots,
        Proof_Only =>
          PC.Valid (P) and then SA.Well_Formed (PC.Expand (P))
          and then CK.Accepts (P, K)),
     Post   =>
       (Runtime    =>
          (if St = Built then
             Pool /= null and then Start /= null and then Asserts /= null
             and then CU.Starts_Ok (Pool.all, Start.all)
             and then P.Ninput <= Natural'Last - Start'Last
             and then Asserts'First = 1
             and then Asserts'Last in 0 .. Natural'Last - 1
           else Pool = null and then Start = null and then Asserts = null),
        Proof_Only =>
          (if St = Built then
             (for all J in 0 .. P.Last_Layer =>
                CK.Out_Count (P, J) <= SA.Max_Wires)
             and then Forms_Match (P, K, Pool.all, Start.all)
             and then Asserts_Match (P, K, Asserts.all)));

   -------------------------------------------------------------------
   --  The forms hold where the facts hold
   -------------------------------------------------------------------

   procedure Lemma_Forms_Hold
     (P     : PC.Packed_Circuit;
      K     : CC.Certificate;
      Pool  : CU.Slot_Pool;
      Start : CU.Start_Array;
      V     : SA.Element_Array)
   with
     Ghost  => Proof_Only,
     Global => null,
     Pre    =>
       PC.Valid (P) and then SA.Well_Formed (PC.Expand (P))
       and then CK.Accepts (P, K)
       and then P.Ninput >= 1
       and then CU.Starts_Ok (Pool, Start)
       and then P.Ninput <= Natural'Last - Start'Last
       and then (for all J in 0 .. P.Last_Layer =>
                   CK.Out_Count (P, J) <= SA.Max_Wires)
       and then Forms_Match (P, K, Pool, Start)
       and then CK.Facts_Hold (P, K, V),
     Post   => CU.Forms_Hold (Pool, Start, P.Ninput, V);

   -------------------------------------------------------------------
   --  Each entry's product is zero where the facts hold
   -------------------------------------------------------------------

   procedure Lemma_Entry_Zero
     (P   : PC.Packed_Circuit;
      K   : CC.Certificate;
      Ent : Assert_Entry;
      V   : SA.Element_Array)
   with
     Ghost  => Proof_Only,
     Global => null,
     Pre    =>
       (Ent.A.S.N = 0 or else Entry_Is (P, K, Ent)
        or else Output_Is (P, K, Ent))
       and then CK.Facts_Hold (P, K, V),
     Post   =>
       SA.Same (SA."*" (Meaning_At (Ent.A, V), Meaning_At (Ent.B, V)),
                SA.Zero);

end Catalogue_Forms;
