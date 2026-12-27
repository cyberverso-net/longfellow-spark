pragma SPARK_Mode (On);

with Ada.Unchecked_Deallocation;

package body Catalogue_Forms is

   use type SA.Layer;
   use type CK.Monomial;

   type Shape_Ptr is access CK.Shape_Array;
   type Coef_Ptr is access CK.Coef_Array;
   type Flag_Ptr is access CK.Flag_Array;
   type Mono_Ptr is access CK.Mono_Array;
   type Cpool_Ptr is access CK.Coef_Pool;

   procedure Free is new Ada.Unchecked_Deallocation
     (CK.Shape_Array, Shape_Ptr);
   procedure Free is new Ada.Unchecked_Deallocation
     (CK.Coef_Array, Coef_Ptr);
   procedure Free is new Ada.Unchecked_Deallocation
     (CK.Flag_Array, Flag_Ptr);
   procedure Free is new Ada.Unchecked_Deallocation
     (CK.Mono_Array, Mono_Ptr);
   procedure Free is new Ada.Unchecked_Deallocation
     (CK.Coef_Pool, Cpool_Ptr);
   procedure Free is new Ada.Unchecked_Deallocation
     (CU.Slot_Pool, Pool_Access);
   procedure Free is new Ada.Unchecked_Deallocation
     (CU.Start_Array, Start_Access);
   procedure Free is new Ada.Unchecked_Deallocation
     (Assert_Table, Assert_Access);

   -------------------------------------------------------------------
   --  The assertion terms
   -------------------------------------------------------------------

   --  The assertion terms of layer J: those whose constant is zero.
   procedure Count_Layer
     (P : PC.Packed_Circuit; J : Natural; N : in out Natural)
   with
     Global => null,
     Pre    =>
       (Runtime    => J <= P.Last_Layer,
        Proof_Only => PC.Indices_Ok (P) and then PC.Layers_Ok (P)
                      and then PC.Valid (P))
   is
      L   : constant Natural := CK.Len (P, J);
      Cur : PC.Cursor := PC.Start (P, J);
      Tm  : SA.Term;
   begin
      PC.Lemma_Walked_Start (P, J);
      for I in 1 .. L loop
         pragma Loop_Invariant (Proof_Only => PC.Walked (P, J, I - 1, Cur));
         PC.Lemma_Walked_Step (P, J, I, Cur);
         Tm := PC.Term_Of (P, Cur);
         Cur := PC.Step (P, Cur);
         if SA.F."=" (Tm.K, SA.Zero) and then N < Natural'Last then
            N := N + 1;
         end if;
      end loop;
   end Count_Layer;

   --  Records the assertion terms of layer J, whose terms are numbered
   --  from T0 + 1, with the meanings M and CM of the layer it reads.
   --  Ok is False when the table is full or a number does not fit.
   procedure Collect_Layer
     (P     : PC.Packed_Circuit;
      K     : CC.Certificate;
      J     : Natural;
      M     : CK.Shape_Array;
      CM    : CK.Coef_Array;
      T0    : Natural;
      Table : in out Assert_Table;
      NA    : in out Natural;
      Ok    : out Boolean)
   with
     Global => null,
     Pre    =>
       (Runtime    => J <= P.Last_Layer
                      and then Table'First = 1 and then NA <= Table'Last,
        Proof_Only => PC.Indices_Ok (P) and then PC.Layers_Ok (P)
                      and then PC.Valid (P)
                      and then CK.Same_Shapes (M, CK.Reads (P, K, J))
                      and then CK.Same_Coefs (CM, CK.Read_Coefs (P, K, J))
                      and then Asserts_Match (P, K, Table)),
     Post   =>
       (Proof_Only =>
          NA <= Table'Last and then Asserts_Match (P, K, Table))
   is
      L   : constant Natural := CK.Len (P, J);
      Cur : PC.Cursor := PC.Start (P, J);
      Tm  : SA.Term;
   begin
      Ok := True;
      PC.Lemma_Walked_Start (P, J);
      for I in 1 .. L loop
         pragma Loop_Invariant (Proof_Only => PC.Walked (P, J, I - 1, Cur));
         pragma Loop_Invariant (NA <= Table'Last and then Ok);
         pragma Loop_Invariant (Proof_Only => Asserts_Match (P, K, Table));
         PC.Lemma_Walked_Step (P, J, I, Cur);
         Tm := PC.Term_Of (P, Cur);
         Cur := PC.Step (P, Cur);
         if SA.F."=" (Tm.K, SA.Zero) then
            if NA = Table'Last or else T0 > Natural'Last - I
              or else Tm.H1 not in M'Range or else Tm.H0 not in M'Range
              or else Tm.H1 not in CM'Range or else Tm.H0 not in CM'Range
            then
               Ok := False;
               return;
            end if;
            NA := NA + 1;
            Table (NA) :=
              (Term  => T0 + I,
               A     => (S => M (Tm.H1), C => CM (Tm.H1)),
               B     => (S => M (Tm.H0), C => CM (Tm.H0)),
               Layer => J,
               Index => I);
            pragma Assert (Proof_Only => Entry_Is (P, K, Table (NA)));
         end if;
      end loop;
   end Collect_Layer;

   --  The constant one as a meaning: one entry, variable 0, coefficient
   --  one. An output's second meaning (ADR 0099).
   One_Meaning : constant Meaning :=
     (S => (N => 1, V => [others => 0]),
      C => [1 => SA.One, others => SA.Zero]);

   --  Records the circuit's outputs after its terms, T0 of them: output
   --  G numbered T0 + 1 + G, with the meaning NM (G), NC (G) of output
   --  wire G on layer 0, as Next_Layer gives it, and the constant one.
   --  Ok is False when the table is full or a number does not fit.
   procedure Collect_Outputs
     (P     : PC.Packed_Circuit;
      K     : CC.Certificate;
      NM    : CK.Shape_Array;
      NC    : CK.Coef_Array;
      T0    : Natural;
      Table : in out Assert_Table;
      NA    : in out Natural;
      Ok    : out Boolean)
   with
     Global => null,
     Pre    =>
       (Runtime    => Table'First = 1 and then NA <= Table'Last
                      and then NM'First = 0
                      and then NM'Last = CK.Out_Count (P, 0) - 1
                      and then NC'First = 0 and then NC'Last = NM'Last,
        Proof_Only => CK.Len (P, 0) <= SA.Max_Terms
                      and then CK.Out_Count (P, 0) <= SA.Max_Wires
                      and then
                      CK.Same_Shapes
                        (NM, CK.Out_Shapes (P, K, 0, CK.Reads (P, K, 0),
                                            CK.First_Var (P, K, 0)))
                      and then
                      CK.Same_Coefs
                        (NC, CK.Out_Coefs (P, K, 0, CK.Reads (P, K, 0),
                                           CK.Read_Coefs (P, K, 0)))
                      and then Asserts_Match (P, K, Table)),
     Post   =>
       (Proof_Only =>
          NA <= Table'Last and then Asserts_Match (P, K, Table))
   is
      L : constant Natural := CK.Len (P, 0);
   begin
      Ok := True;
      for G in NM'Range loop
         pragma Loop_Invariant (NA <= Table'Last and then Ok);
         pragma Loop_Invariant (Proof_Only => Asserts_Match (P, K, Table));
         if NA = Table'Last or else T0 > Natural'Last - 1 - G
           or else L > Natural'Last - 1 - G
         then
            Ok := False;
            return;
         end if;
         --  Output G's meaning, cell by cell, as Output_Is states it.
         pragma Assert
           (Proof_Only =>
              CK."="
                (CK.Out_Shapes (P, K, 0, CK.Reads (P, K, 0),
                                CK.First_Var (P, K, 0)) (G),
                 CK.Out_Shape (P, K, 0, CK.Reads (P, K, 0),
                               CK.First_Var (P, K, 0), G)));
         NA := NA + 1;
         Table (NA) :=
           (Term  => T0 + 1 + G,
            A     => (S => NM (G), C => NC (G)),
            B     => One_Meaning,
            Layer => 0,
            Index => L + 1 + G);
         pragma Assert (Proof_Only => Output_Is (P, K, Table (NA)));
      end loop;
   end Collect_Outputs;

   -------------------------------------------------------------------
   --  What the walk's acceptance gives a layer, and one step of the
   --  hidden functions of the model
   -------------------------------------------------------------------

   procedure Lemma_Accepted_Layer
     (P : PC.Packed_Circuit; K : CC.Certificate; J : Natural)
   with Ghost => Proof_Only, Global => null,
        Pre  => J <= P.Last_Layer and then CK.Accepts (P, K),
        Post => P.Ninput <= CK.Max_Vars
                and then CK.Span (P, K, J).Wires = CK.Out_Count (P, J)
                and then CK.Slot_Base (P, K, J, CK.Out_Count (P, J))
                         <= Long_Long_Integer (CK.Max_Layer_Slots)
                and then (for all G in 0 .. CK.Out_Count (P, J) - 1 =>
                            CK.Count_Of (P, K, J, G) <= CK.Max_Slots)
                and then CK.First_Var (P, K, J)
                         + CK.Declared_Before
                             (P, K, J, CK.Reads (P, K, J),
                              CK.Out_Count (P, J))
                         <= CK.Max_Vars;

   --  What one accepted layer gives, from Layer_Accepted alone: the
   --  bodies of Layer_Accepted and Layer_Ok are unhidden here only, in
   --  a context without Accepts, so that the goal does not carry the
   --  quantifier over every layer.
   procedure Lemma_Layer_Accepted_Gives
     (P : PC.Packed_Circuit; K : CC.Certificate; J : Natural)
   with Ghost => Proof_Only, Global => null,
        Pre  => J <= P.Last_Layer and then CK.Layer_Accepted (P, K, J),
        Post => CK.Span (P, K, J).Wires = CK.Out_Count (P, J)
                and then CK.Slot_Base (P, K, J, CK.Out_Count (P, J))
                         <= Long_Long_Integer (CK.Max_Layer_Slots)
                and then (for all G in 0 .. CK.Out_Count (P, J) - 1 =>
                            CK.Count_Of (P, K, J, G) <= CK.Max_Slots)
                and then CK.First_Var (P, K, J)
                         + CK.Declared_Before
                             (P, K, J, CK.Reads (P, K, J),
                              CK.Out_Count (P, J))
                         <= CK.Max_Vars;

   procedure Lemma_Layer_Accepted_Gives
     (P : PC.Packed_Circuit; K : CC.Certificate; J : Natural)
   is
      pragma Annotate
        (GNATprove, Unhide_Info, "Expression_Function_Body",
         CK.Layer_Accepted);
      pragma Annotate
        (GNATprove, Unhide_Info, "Expression_Function_Body", CK.Layer_Ok);
   begin
      pragma Assert (CK.Layer_Ok (P, K, J, CK.Reads (P, K, J)));
   end Lemma_Layer_Accepted_Gives;

   --  Accepts is unhidden alone: Layer_Accepted at J is then one
   --  instance of its quantifier, with the body of Layer_Accepted
   --  hidden, and the lemma above takes its content apart.
   procedure Lemma_Accepted_Layer
     (P : PC.Packed_Circuit; K : CC.Certificate; J : Natural)
   is
      pragma Annotate
        (GNATprove, Unhide_Info, "Expression_Function_Body", CK.Accepts);
   begin
      pragma Assert (CK.Layer_Accepted (P, K, J));
      Lemma_Layer_Accepted_Gives (P, K, J);
   end Lemma_Accepted_Layer;

   procedure Lemma_Slot_Base_Step
     (P : PC.Packed_Circuit; K : CC.Certificate; J, G : Natural)
   with Ghost => Proof_Only, Global => null,
        Pre  => J <= P.Last_Layer and then G < SA.Max_Wires,
        Post => CK.Slot_Base (P, K, J, 0) = 0
                and then CK.Slot_Base (P, K, J, G + 1)
                         = CK.Slot_Base (P, K, J, G)
                           + Long_Long_Integer (CK.Count_Of (P, K, J, G));

   procedure Lemma_Slot_Base_Step
     (P : PC.Packed_Circuit; K : CC.Certificate; J, G : Natural)
   is
      pragma Annotate
        (GNATprove, Unhide_Info, "Expression_Function_Body", CK.Slot_Base);
   begin
      null;
   end Lemma_Slot_Base_Step;

   procedure Lemma_Declared_Step
     (P : PC.Packed_Circuit; K : CC.Certificate; J, G : Natural)
   with Ghost => Proof_Only, Global => null,
        Pre  => J <= P.Last_Layer and then G < SA.Max_Wires,
        Post => CK.Declared_Before (P, K, J, CK.Reads (P, K, J), 0) = 0
                and then
                CK.Declared_Before (P, K, J, CK.Reads (P, K, J), G + 1)
                = CK.Declared_Before (P, K, J, CK.Reads (P, K, J), G)
                  + (if CK.Linear (P, K, J, CK.Reads (P, K, J), G) then 0
                     else 1);

   procedure Lemma_Declared_Step
     (P : PC.Packed_Circuit; K : CC.Certificate; J, G : Natural)
   is
      pragma Annotate
        (GNATprove, Unhide_Info, "Expression_Function_Body",
         CK.Declared_Before);
   begin
      null;
   end Lemma_Declared_Step;

   -------------------------------------------------------------------
   --  The frame: what is written beyond the limits keeps the matches
   -------------------------------------------------------------------

   --  Pool2 and Start2 agree with Pool1 and Start1 up to the limits.
   function Agree
     (Pool1, Pool2   : CU.Slot_Pool; Start1, Start2 : CU.Start_Array;
      Lim_S, Lim_P   : Natural) return Boolean
   is (Pool1'First = 1 and then Pool2'First = 1
       and then Start1'First = 0 and then Start2'First = 0
       and then Lim_P <= Pool1'Last and then Lim_P <= Pool2'Last
       and then Lim_S <= Start1'Last and then Lim_S <= Start2'Last
       and then (for all I in 0 .. Lim_S => Start2 (I) = Start1 (I))
       and then (for all I in 1 .. Lim_P =>
                   Pool2 (I).A = Pool1 (I).A
                   and then Pool2 (I).B = Pool1 (I).B
                   and then SA.Same (Pool2 (I).C, Pool1 (I).C)))
   with Ghost => Proof_Only, Global => null;

   --  One wire's match is kept where the table agrees up to its limits.
   procedure Lemma_Wire_Frame
     (P              : PC.Packed_Circuit; K : CC.Certificate;
      J, G           : Natural;
      Pool1, Pool2   : CU.Slot_Pool; Start1, Start2 : CU.Start_Array;
      Lim_S, Lim_P   : Natural;
      Lim_S2, Lim_P2 : Natural)
   with Ghost => Proof_Only, Global => null,
        Pre  => J <= P.Last_Layer and then G <= SA.Max_Wires
                and then Agree (Pool1, Pool2, Start1, Start2, Lim_S, Lim_P)
                and then Lim_S <= Lim_S2 and then Lim_S2 <= Start2'Last
                and then Lim_P <= Lim_P2 and then Lim_P2 <= Pool2'Last
                and then Wire_Match (P, K, J, G, Pool1, Start1, Lim_S, Lim_P),
        Post => Wire_Match (P, K, J, G, Pool2, Start2, Lim_S2, Lim_P2);

   procedure Lemma_Wire_Frame
     (P              : PC.Packed_Circuit; K : CC.Certificate;
      J, G           : Natural;
      Pool1, Pool2   : CU.Slot_Pool; Start1, Start2 : CU.Start_Array;
      Lim_S, Lim_P   : Natural;
      Lim_S2, Lim_P2 : Natural)
   is
      pragma Annotate
        (GNATprove, Unhide_Info, "Expression_Function_Body", Wire_Match);
      X : constant Natural := Decl_Index (P, K, J, G);
   begin
      pragma Assert (Agree (Pool1, Pool2, Start1, Start2, Lim_S, Lim_P));
      pragma Assert (Lim_S <= Lim_S2 and then Lim_P <= Lim_P2);
      pragma Assert (Start2 (X) = Start1 (X));
      pragma Assert (Start2 (X + 1) = Start1 (X + 1));
      for S in 0 .. CK.Count_Of (P, K, J, G) - 1 loop
         pragma Assert (Start1 (X) + S + 1 <= Lim_P);
         pragma Loop_Invariant
           (for all S2 in 0 .. S =>
              Pool2 (Start2 (X) + S2 + 1).A
              = CK.Mono_End (P, K, J, CK.Reads (P, K, J), G, S2).A
              and then Pool2 (Start2 (X) + S2 + 1).B
                       = CK.Mono_End (P, K, J, CK.Reads (P, K, J), G, S2).B
              and then
              SA.Same (Pool2 (Start2 (X) + S2 + 1).C,
                       CK.Coef_End (P, K, J, CK.Reads (P, K, J),
                                    CK.Read_Coefs (P, K, J), G, S2)));
      end loop;
   end Lemma_Wire_Frame;

   --  A wire whose slots were just copied to Next + 1 .. Next + Cnt.
   procedure Lemma_Wire_New
     (P     : PC.Packed_Circuit; K : CC.Certificate; J, G : Natural;
      Pool  : CU.Slot_Pool; Start : CU.Start_Array;
      Kc, Next, Cnt : Natural)
   with Ghost => Proof_Only, Global => null,
        Pre  => J <= P.Last_Layer and then G <= SA.Max_Wires
                and then Pool'First = 1 and then Start'First = 0
                and then Kc = Decl_Index (P, K, J, G)
                and then Kc < Start'Last
                and then Start (Kc) = Next
                and then Cnt <= Pool'Last and then Next <= Pool'Last - Cnt
                and then Start (Kc + 1) = Next + Cnt
                and then Cnt = CK.Count_Of (P, K, J, G)
                and then
                (for all X2 in 1 .. Cnt =>
                   Pool (Next + X2).A
                   = CK.Mono_End (P, K, J, CK.Reads (P, K, J), G, X2 - 1).A
                   and then
                   Pool (Next + X2).B
                   = CK.Mono_End (P, K, J, CK.Reads (P, K, J), G, X2 - 1).B
                   and then
                   SA.Same (Pool (Next + X2).C,
                            CK.Coef_End (P, K, J, CK.Reads (P, K, J),
                                         CK.Read_Coefs (P, K, J), G,
                                         X2 - 1))),
        Post => Wire_Match (P, K, J, G, Pool, Start, Kc + 1, Next + Cnt);

   procedure Lemma_Wire_New
     (P     : PC.Packed_Circuit; K : CC.Certificate; J, G : Natural;
      Pool  : CU.Slot_Pool; Start : CU.Start_Array;
      Kc, Next, Cnt : Natural)
   is
      pragma Annotate
        (GNATprove, Unhide_Info, "Expression_Function_Body", Wire_Match);
   begin
      for S in 0 .. Cnt - 1 loop
         pragma Assert (Start (Kc) + S + 1 = Next + (S + 1));
         pragma Loop_Invariant
           (for all S2 in 0 .. S =>
              Pool (Start (Kc) + S2 + 1).A
              = CK.Mono_End (P, K, J, CK.Reads (P, K, J), G, S2).A
              and then Pool (Start (Kc) + S2 + 1).B
                       = CK.Mono_End (P, K, J, CK.Reads (P, K, J), G, S2).B
              and then
              SA.Same (Pool (Start (Kc) + S2 + 1).C,
                       CK.Coef_End (P, K, J, CK.Reads (P, K, J),
                                    CK.Read_Coefs (P, K, J), G, S2)));
      end loop;
   end Lemma_Wire_New;

   --  Layer_Match from its wires, and a wire from Layer_Match.
   procedure Lemma_Layer_Intro
     (P     : PC.Packed_Circuit; K : CC.Certificate; J : Natural;
      Pool  : CU.Slot_Pool; Start : CU.Start_Array;
      Lim_S : Natural; Lim_P : Natural)
   with Ghost => Proof_Only, Global => null,
        Pre  => J <= P.Last_Layer and then CK.Out_Count (P, J) <= SA.Max_Wires
                and then Pool'First = 1 and then Start'First = 0
                and then (for all G in 0 .. CK.Out_Count (P, J) - 1 =>
                            (if not CK.Linear (P, K, J, CK.Reads (P, K, J), G)
                             then Wire_Match (P, K, J, G, Pool, Start,
                                              Lim_S, Lim_P))),
        Post => Layer_Match (P, K, J, Pool, Start, Lim_S, Lim_P);

   procedure Lemma_Layer_Intro
     (P     : PC.Packed_Circuit; K : CC.Certificate; J : Natural;
      Pool  : CU.Slot_Pool; Start : CU.Start_Array;
      Lim_S : Natural; Lim_P : Natural)
   is
      pragma Annotate
        (GNATprove, Unhide_Info, "Expression_Function_Body", Layer_Match);
   begin
      null;
   end Lemma_Layer_Intro;

   procedure Lemma_Layer_Elim
     (P     : PC.Packed_Circuit; K : CC.Certificate; J, G : Natural;
      Pool  : CU.Slot_Pool; Start : CU.Start_Array;
      Lim_S : Natural; Lim_P : Natural)
   with Ghost => Proof_Only, Global => null,
        Pre  => J <= P.Last_Layer and then CK.Out_Count (P, J) <= SA.Max_Wires
                and then G < CK.Out_Count (P, J)
                and then Pool'First = 1 and then Start'First = 0
                and then Layer_Match (P, K, J, Pool, Start, Lim_S, Lim_P)
                and then not CK.Linear (P, K, J, CK.Reads (P, K, J), G),
        Post => Wire_Match (P, K, J, G, Pool, Start, Lim_S, Lim_P);

   procedure Lemma_Layer_Elim
     (P     : PC.Packed_Circuit; K : CC.Certificate; J, G : Natural;
      Pool  : CU.Slot_Pool; Start : CU.Start_Array;
      Lim_S : Natural; Lim_P : Natural)
   is
      pragma Annotate
        (GNATprove, Unhide_Info, "Expression_Function_Body", Layer_Match);
   begin
      null;
   end Lemma_Layer_Elim;

   procedure Lemma_Layers_Frame
     (P              : PC.Packed_Circuit; K : CC.Certificate;
      Lo, Hi         : Natural;
      Pool1, Pool2   : CU.Slot_Pool; Start1, Start2 : CU.Start_Array;
      Lim_S, Lim_P   : Natural;
      Lim_S2, Lim_P2 : Natural)
   with Ghost => Proof_Only, Global => null,
        Pre  => Hi <= P.Last_Layer
                and then (for all J in Lo .. Hi =>
                            CK.Out_Count (P, J) <= SA.Max_Wires)
                and then Agree (Pool1, Pool2, Start1, Start2, Lim_S, Lim_P)
                and then Lim_S <= Lim_S2 and then Lim_S2 <= Start2'Last
                and then Lim_P <= Lim_P2 and then Lim_P2 <= Pool2'Last
                and then (for all J in Lo .. Hi =>
                            Layer_Match (P, K, J, Pool1, Start1,
                                         Lim_S, Lim_P)),
        Post => (for all J in Lo .. Hi =>
                   Layer_Match (P, K, J, Pool2, Start2, Lim_S2, Lim_P2));

   procedure Lemma_Layers_Frame
     (P              : PC.Packed_Circuit; K : CC.Certificate;
      Lo, Hi         : Natural;
      Pool1, Pool2   : CU.Slot_Pool; Start1, Start2 : CU.Start_Array;
      Lim_S, Lim_P   : Natural;
      Lim_S2, Lim_P2 : Natural)
   is
   begin
      for J in Lo .. Hi loop
         for G in 0 .. CK.Out_Count (P, J) - 1 loop
            if not CK.Linear (P, K, J, CK.Reads (P, K, J), G) then
               Lemma_Layer_Elim (P, K, J, G, Pool1, Start1, Lim_S, Lim_P);
               Lemma_Wire_Frame
                 (P, K, J, G, Pool1, Pool2, Start1, Start2, Lim_S, Lim_P,
                  Lim_S2, Lim_P2);
            end if;
            pragma Loop_Invariant
              (for all G2 in 0 .. G =>
                 (if not CK.Linear (P, K, J, CK.Reads (P, K, J), G2) then
                    Wire_Match (P, K, J, G2, Pool2, Start2,
                                Lim_S2, Lim_P2)));
         end loop;
         Lemma_Layer_Intro (P, K, J, Pool2, Start2, Lim_S2, Lim_P2);
         pragma Loop_Invariant
           (for all J2 in Lo .. J =>
              Layer_Match (P, K, J2, Pool2, Start2, Lim_S2, Lim_P2));
      end loop;
   end Lemma_Layers_Frame;

   --  The same, for the wires before G of one layer.
   procedure Lemma_Wires_Frame
     (P              : PC.Packed_Circuit; K : CC.Certificate;
      J, G           : Natural;
      Pool1, Pool2   : CU.Slot_Pool; Start1, Start2 : CU.Start_Array;
      Lim_S, Lim_P   : Natural;
      Lim_S2, Lim_P2 : Natural)
   with Ghost => Proof_Only, Global => null,
        Pre  => J <= P.Last_Layer and then G <= SA.Max_Wires
                and then Agree (Pool1, Pool2, Start1, Start2, Lim_S, Lim_P)
                and then Lim_S <= Lim_S2 and then Lim_S2 <= Start2'Last
                and then Lim_P <= Lim_P2 and then Lim_P2 <= Pool2'Last
                and then (for all G2 in 0 .. G - 1 =>
                            (if not CK.Linear (P, K, J, CK.Reads (P, K, J),
                                               G2)
                             then Wire_Match (P, K, J, G2, Pool1, Start1,
                                              Lim_S, Lim_P))),
        Post => (for all G2 in 0 .. G - 1 =>
                   (if not CK.Linear (P, K, J, CK.Reads (P, K, J), G2)
                    then Wire_Match (P, K, J, G2, Pool2, Start2,
                                     Lim_S2, Lim_P2)));

   procedure Lemma_Wires_Frame
     (P              : PC.Packed_Circuit; K : CC.Certificate;
      J, G           : Natural;
      Pool1, Pool2   : CU.Slot_Pool; Start1, Start2 : CU.Start_Array;
      Lim_S, Lim_P   : Natural;
      Lim_S2, Lim_P2 : Natural)
   is
   begin
      for G2 in 0 .. G - 1 loop
         if not CK.Linear (P, K, J, CK.Reads (P, K, J), G2) then
            Lemma_Wire_Frame
              (P, K, J, G2, Pool1, Pool2, Start1, Start2, Lim_S, Lim_P,
               Lim_S2, Lim_P2);
         end if;
         pragma Loop_Invariant
           (for all G3 in 0 .. G2 =>
              (if not CK.Linear (P, K, J, CK.Reads (P, K, J), G3) then
                 Wire_Match (P, K, J, G3, Pool2, Start2, Lim_S2, Lim_P2)));
      end loop;
   end Lemma_Wires_Frame;

   -------------------------------------------------------------------
   --  Building the table
   -------------------------------------------------------------------

   --  The slots Base + 1 .. Base + Cnt of a layer's pool, copied to
   --  Next + 1 .. Next + Cnt of the table; the rest of the table kept.
   procedure Copy_Wire
     (Pool : in out CU.Slot_Pool;
      Mono : CK.Mono_Array;
      C    : CK.Coef_Pool;
      Next, Base, Cnt : Natural)
   with
     Global => null,
     Pre    => Pool'First = 1 and then Cnt <= Pool'Last
               and then Next <= Pool'Last - Cnt
               and then Mono'First = 1 and then C'First = 1
               and then Cnt <= Mono'Last and then Base <= Mono'Last - Cnt
               and then Cnt <= C'Last and then Base <= C'Last - Cnt,
     Post   =>
       (Runtime    => Pool'First = 1,
        Proof_Only =>
          Pool'Last = Pool'Old'Last
          and then
          (for all I in 1 .. Next =>
             Pool (I).A = Pool'Old (I).A
             and then Pool (I).B = Pool'Old (I).B
             and then SA.Same (Pool (I).C, Pool'Old (I).C))
          and then
          (for all X in 1 .. Cnt =>
             Pool (Next + X).A = Mono (Base + X).A
             and then Pool (Next + X).B = Mono (Base + X).B
             and then SA.Same (Pool (Next + X).C, C (Base + X))));

   procedure Copy_Wire
     (Pool : in out CU.Slot_Pool;
      Mono : CK.Mono_Array;
      C    : CK.Coef_Pool;
      Next, Base, Cnt : Natural)
   is
   begin
      for X in 1 .. Cnt loop
         Pool (Next + X) :=
           (A => Mono (Base + X).A, B => Mono (Base + X).B,
            C => C (Base + X));
         pragma Loop_Invariant (Pool'First = 1);
         pragma Loop_Invariant
           (Proof_Only =>
              (for all I in 1 .. Next =>
                 Pool (I).A = Pool'Loop_Entry (I).A
                 and then Pool (I).B = Pool'Loop_Entry (I).B
                 and then SA.Same (Pool (I).C, Pool'Loop_Entry (I).C))
              and then
              (for all X2 in 1 .. X =>
                 Pool (Next + X2).A = Mono (Base + X2).A
                 and then Pool (Next + X2).B = Mono (Base + X2).B
                 and then SA.Same (Pool (Next + X2).C, C (Base + X2))));
      end loop;
   end Copy_Wire;

   --  The copied slots are the model's, where the layer's pool holds
   --  the model's slots of wire G from Base + 1.
   procedure Lemma_Wire_From_Copy
     (P    : PC.Packed_Circuit; K : CC.Certificate; J, G : Natural;
      Pool : CU.Slot_Pool; Mono : CK.Mono_Array; C : CK.Coef_Pool;
      Next, Base, Cnt : Natural)
   with Ghost => Proof_Only, Global => null,
        Pre  => J <= P.Last_Layer
                and then Pool'First = 1 and then Cnt <= Pool'Last
                and then Next <= Pool'Last - Cnt
                and then Mono'First = 1 and then C'First = 1
                and then Cnt <= Mono'Last and then Base <= Mono'Last - Cnt
                and then Cnt <= C'Last and then Base <= C'Last - Cnt
                and then
                (for all X in 1 .. Cnt =>
                   Pool (Next + X).A = Mono (Base + X).A
                   and then Pool (Next + X).B = Mono (Base + X).B
                   and then SA.Same (Pool (Next + X).C, C (Base + X)))
                and then
                (for all S in 0 .. Cnt - 1 =>
                   Mono (Base + S + 1)
                   = CK.Mono_End (P, K, J, CK.Reads (P, K, J), G, S)
                   and then
                   SA.Same (C (Base + S + 1),
                            CK.Coef_End (P, K, J, CK.Reads (P, K, J),
                                         CK.Read_Coefs (P, K, J), G, S))),
        Post => (for all X2 in 1 .. Cnt =>
                   Pool (Next + X2).A
                   = CK.Mono_End (P, K, J, CK.Reads (P, K, J), G, X2 - 1).A
                   and then
                   Pool (Next + X2).B
                   = CK.Mono_End (P, K, J, CK.Reads (P, K, J), G, X2 - 1).B
                   and then
                   SA.Same (Pool (Next + X2).C,
                            CK.Coef_End (P, K, J, CK.Reads (P, K, J),
                                         CK.Read_Coefs (P, K, J), G,
                                         X2 - 1)));

   procedure Lemma_Wire_From_Copy
     (P    : PC.Packed_Circuit; K : CC.Certificate; J, G : Natural;
      Pool : CU.Slot_Pool; Mono : CK.Mono_Array; C : CK.Coef_Pool;
      Next, Base, Cnt : Natural)
   is
   begin
      for X2 in 1 .. Cnt loop
         pragma Assert (Mono (Base + X2)
                        = CK.Mono_End (P, K, J, CK.Reads (P, K, J), G,
                                       X2 - 1));
         pragma Assert
           (SA.Same (C (Base + X2),
                     CK.Coef_End (P, K, J, CK.Reads (P, K, J),
                                  CK.Read_Coefs (P, K, J), G, X2 - 1)));
         pragma Loop_Invariant
           (for all X3 in 1 .. X2 =>
              Pool (Next + X3).A
              = CK.Mono_End (P, K, J, CK.Reads (P, K, J), G, X3 - 1).A
              and then
              Pool (Next + X3).B
              = CK.Mono_End (P, K, J, CK.Reads (P, K, J), G, X3 - 1).B
              and then
              SA.Same (Pool (Next + X3).C,
                       CK.Coef_End (P, K, J, CK.Reads (P, K, J),
                                    CK.Read_Coefs (P, K, J), G, X3 - 1)));
      end loop;
   end Lemma_Wire_From_Copy;

   --  Declared wire G of layer J, at Kc among the declared variables:
   --  its Cnt slots, at Base + 1 in the layer's pool, copied to Next + 1
   --  in the table, and its start written. The matches of the layers
   --  after J and of the wires before G are kept.
   procedure Add_Wire
     (P     : PC.Packed_Circuit; K : CC.Certificate; J, G : Natural;
      Pool  : in out CU.Slot_Pool; St0 : in out CU.Start_Array;
      Mono  : CK.Mono_Array; C : CK.Coef_Pool;
      Kc, Next, Base, Cnt : Natural)
   with
     Global => null,
     Pre    =>
       (Runtime    =>
          Pool'First = 1 and then St0'First = 0
          and then Kc < St0'Last
          and then Cnt <= Pool'Last and then Next <= Pool'Last - Cnt
          and then Mono'First = 1 and then C'First = 1
          and then Cnt <= Mono'Last and then Base <= Mono'Last - Cnt
          and then Cnt <= C'Last and then Base <= C'Last - Cnt,
        Proof_Only =>
          J <= P.Last_Layer and then G < CK.Out_Count (P, J)
          and then (for all J2 in J .. P.Last_Layer =>
                      CK.Out_Count (P, J2) <= SA.Max_Wires)
          and then St0 (Kc) = Next
          and then Kc = Decl_Index (P, K, J, G)
          and then Cnt = CK.Count_Of (P, K, J, G)
          and then
          (for all S in 0 .. Cnt - 1 =>
             Mono (Base + S + 1)
             = CK.Mono_End (P, K, J, CK.Reads (P, K, J), G, S)
             and then
             SA.Same (C (Base + S + 1),
                      CK.Coef_End (P, K, J, CK.Reads (P, K, J),
                                   CK.Read_Coefs (P, K, J), G, S)))
          and then
          (for all J2 in J + 1 .. P.Last_Layer =>
             Layer_Match (P, K, J2, Pool, St0, Kc, Next))
          and then
          (for all G2 in 0 .. G - 1 =>
             (if not CK.Linear (P, K, J, CK.Reads (P, K, J), G2)
              then Wire_Match (P, K, J, G2, Pool, St0, Kc, Next)))),
     Post   =>
       (Runtime    =>
          Pool'First = 1 and then St0'First = 0
          and then St0 (Kc + 1) = Next + Cnt,
        Proof_Only =>
          St0'Last = St0'Old'Last
          and then (for all I in 0 .. Kc => St0 (I) = St0'Old (I))
          and then
          (for all J2 in J + 1 .. P.Last_Layer =>
             Layer_Match (P, K, J2, Pool, St0, Kc + 1, Next + Cnt))
          and then
          Wire_Match (P, K, J, G, Pool, St0, Kc + 1, Next + Cnt)
          and then
          (for all G2 in 0 .. G - 1 =>
             (if not CK.Linear (P, K, J, CK.Reads (P, K, J), G2)
              then Wire_Match (P, K, J, G2, Pool, St0, Kc + 1,
                               Next + Cnt))));

   procedure Add_Wire
     (P     : PC.Packed_Circuit; K : CC.Certificate; J, G : Natural;
      Pool  : in out CU.Slot_Pool; St0 : in out CU.Start_Array;
      Mono  : CK.Mono_Array; C : CK.Coef_Pool;
      Kc, Next, Base, Cnt : Natural)
   is
      Pool1  : constant CU.Slot_Pool := Pool with Ghost => Proof_Only;
      Start1 : constant CU.Start_Array := St0 with Ghost => Proof_Only;
   begin
      pragma Assert
        (Proof_Only => Agree (Pool, Pool1, St0, Start1, Kc, Next));
      Lemma_Layers_Frame
        (P, K, J + 1, P.Last_Layer, Pool, Pool1, St0, Start1,
         Kc, Next, Kc, Next);
      Lemma_Wires_Frame
        (P, K, J, G, Pool, Pool1, St0, Start1, Kc, Next, Kc, Next);
      Copy_Wire (Pool, Mono, C, Next, Base, Cnt);
      pragma Assert
        (Proof_Only => Agree (Pool1, Pool, Start1, St0, Kc, Next));
      Lemma_Wire_From_Copy (P, K, J, G, Pool, Mono, C, Next, Base, Cnt);
      St0 (Kc + 1) := Next + Cnt;
      Lemma_Layers_Frame
        (P, K, J + 1, P.Last_Layer, Pool1, Pool, Start1, St0,
         Kc, Next, Kc + 1, Next + Cnt);
      Lemma_Wires_Frame
        (P, K, J, G, Pool1, Pool, Start1, St0, Kc, Next, Kc + 1, Next + Cnt);
      Lemma_Wire_New (P, K, J, G, Pool, St0, Kc, Next, Cnt);
   end Add_Wire;

   --  The declared wires of layer J, from the layer's pool to the table:
   --  Kc and Next advance past them. Ok is False when the table is full.
   procedure Copy_Layer
     (P    : PC.Packed_Circuit; K : CC.Certificate; J : Natural;
      Mono : CK.Mono_Array; C : CK.Coef_Pool; Lin : CK.Flag_Array;
      Pool : in out CU.Slot_Pool; St0 : in out CU.Start_Array;
      Kc, Next : in out Natural;
      Ok   : out Boolean)
   with
     Global => null,
     Pre    =>
       (Runtime    =>
          J <= P.Last_Layer
          and then CC.Spans_Ok (K) and then K.NL = P.Last_Layer + 1
          and then Pool'First = 1 and then Pool'Last = Max_Form_Pool
          and then St0'First = 0 and then St0'Last = CK.Max_Vars
          and then Mono'First = 1 and then Mono'Last = CK.Max_Layer_Slots
          and then C'First = 1 and then C'Last = CK.Max_Layer_Slots
          and then Lin'First = 0 and then Lin'Last = CK.Out_Count (P, J) - 1
          and then Kc <= CK.Max_Vars
          and then Next <= Max_Form_Pool and then St0 (Kc) = Next
          and then St0 (0) = 0,
        Proof_Only =>
          --  Quantified over the table: proved, not run.
          (for all I in 0 .. Kc => St0 (I) <= Next)
          and then (for all I in 0 .. Kc - 1 =>
                      St0 (I) <= St0 (I + 1)
                      and then St0 (I + 1) - St0 (I) <= CU.Max_Form_Slots)
          and then CK.Accepts (P, K)
          and then (for all J2 in J .. P.Last_Layer =>
                      CK.Out_Count (P, J2) <= SA.Max_Wires)
          and then CK.Span (P, K, J).Wires = CK.Out_Count (P, J)
          and then (for all G in 0 .. CK.Out_Count (P, J) - 1 =>
                      CK.Count_Of (P, K, J, G) <= CK.Max_Slots)
          and then CK.Max_Slots <= CU.Max_Form_Slots
          and then Kc = Decl_Index (P, K, J, 0)
          and then
          (for all G in 0 .. CK.Out_Count (P, J) - 1 =>
             CK.Slot_Base (P, K, J, G)
             + Long_Long_Integer (CK.Count_Of (P, K, J, G))
             <= Long_Long_Integer (CK.Max_Layer_Slots)
             and then
             (for all S in 0 .. CK.Count_Of (P, K, J, G) - 1 =>
                Mono (Natural (CK.Slot_Base (P, K, J, G)) + S + 1)
                = CK.Mono_End (P, K, J, CK.Reads (P, K, J), G, S)
                and then
                SA.Same (C (Natural (CK.Slot_Base (P, K, J, G)) + S + 1),
                         CK.Coef_End (P, K, J, CK.Reads (P, K, J),
                                      CK.Read_Coefs (P, K, J), G, S))))
          and then
          (for all G in 0 .. CK.Out_Count (P, J) - 1 =>
             Lin (G) = CK.Linear (P, K, J, CK.Reads (P, K, J), G))
          and then
          (for all J2 in J + 1 .. P.Last_Layer =>
             Layer_Match (P, K, J2, Pool, St0, Kc, Next))),
     Post   =>
       (Runtime    =>
          Pool'First = 1 and then St0'First = 0
          and then
          (if Ok then
             Kc <= CK.Max_Vars
             and then Next <= Max_Form_Pool and then St0 (Kc) = Next
             and then St0 (0) = 0),
        Proof_Only =>
          (if Ok then
             (for all I in 0 .. Kc => St0 (I) <= Next)
             and then (for all I in 0 .. Kc - 1 =>
                         St0 (I) <= St0 (I + 1)
                         and then St0 (I + 1) - St0 (I)
                                  <= CU.Max_Form_Slots))
          and then St0'Last = St0'Old'Last
          and then
          (if Ok then
             Kc = Decl_Index (P, K, J, CK.Out_Count (P, J))
             and then
             (for all J2 in J .. P.Last_Layer =>
                Layer_Match (P, K, J2, Pool, St0, Kc, Next))));

   procedure Copy_Layer
     (P    : PC.Packed_Circuit; K : CC.Certificate; J : Natural;
      Mono : CK.Mono_Array; C : CK.Coef_Pool; Lin : CK.Flag_Array;
      Pool : in out CU.Slot_Pool; St0 : in out CU.Start_Array;
      Kc, Next : in out Natural;
      Ok   : out Boolean)
   is
      NO   : constant Natural := CK.Out_Count (P, J);
      S    : constant CC.Layer_Span := CK.Span (P, K, J);
      Base : Natural := 0;
   begin
      Ok := True;
      Lemma_Slot_Base_Step (P, K, J, 0);
      for G in 0 .. NO - 1 loop
         pragma Loop_Invariant
           (Pool'First = 1 and then Pool'Last = Max_Form_Pool
            and then St0'First = 0 and then St0'Last = CK.Max_Vars);
         pragma Loop_Invariant
           (Base = Natural (CK.Slot_Base (P, K, J, G))
            and then Kc <= CK.Max_Vars and then Ok
            and then Next <= Max_Form_Pool and then St0 (Kc) = Next
            and then St0 (0) = 0
            and then (for all I in 0 .. Kc => St0 (I) <= Next)
            and then (for all I in 0 .. Kc - 1 =>
                        St0 (I) <= St0 (I + 1)
                        and then St0 (I + 1) - St0 (I)
                                 <= CU.Max_Form_Slots));
         pragma Loop_Invariant
           (Proof_Only =>
              Kc = Decl_Index (P, K, J, G)
              and then
              (for all J2 in J + 1 .. P.Last_Layer =>
                 Layer_Match (P, K, J2, Pool, St0, Kc, Next))
              and then
              (for all G2 in 0 .. G - 1 =>
                 (if not CK.Linear (P, K, J, CK.Reads (P, K, J), G2)
                  then Wire_Match (P, K, J, G2, Pool, St0, Kc, Next))));
         CK.Lemma_Count_Of (P, K, J, G);
         declare
            Cnt : constant Natural := K.Counts (S.First_Wire + G + 1);
         begin
            if not Lin (G) then
               if Cnt > Max_Form_Pool - Next or else Kc = St0'Last then
                  Ok := False;
                  return;
               end if;
               Add_Wire
                 (P, K, J, G, Pool, St0, Mono, C, Kc, Next, Base, Cnt);
               Next := Next + Cnt;
               Kc := Kc + 1;
            end if;
            Lemma_Slot_Base_Step (P, K, J, G);
            Lemma_Declared_Step (P, K, J, G);
            Base := Base + Cnt;
         end;
      end loop;
      Lemma_Layer_Intro (P, K, J, Pool, St0, Kc, Next);
   end Copy_Layer;

   procedure Build
     (P       : PC.Packed_Circuit;
      K       : CC.Certificate;
      Pool    : out Pool_Access;
      Start   : out Start_Access;
      Asserts : out Assert_Access;
      St      : out Forms_Status)
   is
      NA   : Natural := 0;
      T0   : Natural := 0;
      Done : Boolean;
      M    : Shape_Ptr;
      CM   : Coef_Ptr;
      Mono : Mono_Ptr;
      C    : Cpool_Ptr;
      St0  : Start_Access;
      Vb   : Natural;
      Kc   : Natural := 0;
      Next : Natural := 0;
      Fits : Boolean;
      Ok   : Boolean;
   begin
      Start := null;
      Asserts := null;
      PC.Lemma_Valid (P);
      for J in 0 .. P.Last_Layer loop
         Count_Layer (P, J, NA);
      end loop;
      --  The outputs after the terms (ADR 0099).
      if NA >= Natural'Last - CK.Out_Count (P, 0) then
         Pool := null;
         St := Forms_Too_Large;
         return;
      end if;
      Asserts := new Assert_Table (1 .. NA + CK.Out_Count (P, 0));
      NA := 0;
      Pool := new CU.Slot_Pool (1 .. Max_Form_Pool);
      St0 := new CU.Start_Array (0 .. CK.Max_Vars);
      Mono := new CK.Mono_Array'
        (1 .. CK.Max_Layer_Slots => (A => 0, B => 0));
      C := new CK.Coef_Pool'(1 .. CK.Max_Layer_Slots => SA.Zero);
      M := new CK.Shape_Array'(CK.Input_Shapes (P));
      CM := new CK.Coef_Array'(CK.Input_Coefs (P));
      PC.Lemma_Valid (P);
      pragma Assert
        (Proof_Only =>
           PC.Expand (P).Layers (P.Last_Layer) = P.Layers (P.Last_Layer));
      pragma Assert (P.Layers (P.Last_Layer).NW_In = P.Ninput);
      CK.Lemma_Walk_Step (P, K, P.Last_Layer);
      Vb := P.Ninput;
      St := Built;
      for J in reverse 0 .. P.Last_Layer loop
         pragma Loop_Invariant
           (Pool /= null and then St0 /= null and then Mono /= null
            and then C /= null and then M /= null and then CM /= null);
         pragma Loop_Invariant
           (Pool'First = 1 and then Pool'Last = Max_Form_Pool
            and then St0'First = 0 and then St0'Last = CK.Max_Vars
            and then Mono'First = 1 and then Mono'Last = CK.Max_Layer_Slots
            and then C'First = 1 and then C'Last = CK.Max_Layer_Slots);
         pragma Loop_Invariant
           (M'First = 0 and then M'Last = P.Layers (J).NW_In - 1
            and then CM'First = 0 and then CM'Last = M'Last);
         pragma Loop_Invariant
           (Vb <= CK.Max_Vars and then Kc = Vb - P.Ninput
            and then Start = null
            and then Next <= Max_Form_Pool and then St0 (Kc) = Next
            and then St0 (0) = 0
            and then (for all I in 0 .. Kc => St0 (I) <= Next)
            and then (for all I in 0 .. Kc - 1 =>
                        St0 (I) <= St0 (I + 1)
                        and then St0 (I + 1) - St0 (I)
                                 <= CU.Max_Form_Slots));
         pragma Loop_Invariant (St = Built);
         pragma Loop_Invariant
           (Asserts /= null and then Asserts'First = 1
            and then Asserts'Last in 0 .. Natural'Last - 1
            and then NA <= Asserts'Last);
         pragma Loop_Invariant
           (Proof_Only => Asserts_Match (P, K, Asserts.all));
         pragma Loop_Invariant
           (Proof_Only =>
              CK.Same_Shapes (M.all, CK.Reads (P, K, J))
              and then CK.Same_Coefs (CM.all, CK.Read_Coefs (P, K, J))
              and then Vb = CK.First_Var (P, K, J)
              and then (for all J2 in J + 1 .. P.Last_Layer =>
                          Layer_Match (P, K, J2, Pool.all, St0.all,
                                       Kc, Next)));
         Lemma_Accepted_Layer (P, K, J);
         Collect_Layer (P, K, J, M.all, CM.all, T0, Asserts.all, NA, Done);
         if not Done or else T0 > Natural'Last - CK.Len (P, J) then
            Free (M);
            Free (CM);
            Free (Mono);
            Free (C);
            Free (St0);
            Free (Pool);
            Free (Asserts);
            St := Forms_Too_Large;
            return;
         end if;
         T0 := T0 + CK.Len (P, J);
         CK.Layer_Coefficients
           (P, K, J, M.all, CM.all, Mono.all, C.all, Fits);
         declare
            NO  : constant Natural := CK.Out_Count (P, J);
            NM  : Shape_Ptr := new CK.Shape_Array'(0 .. NO - 1 => CK.No_Shape);
            NC  : Coef_Ptr := new CK.Coef_Array'(0 .. NO - 1 => CK.No_Coefs);
            Lin : Flag_Ptr := new CK.Flag_Array'(0 .. NO - 1 => False);
         begin
            if not Fits then
               Free (NM);
               Free (NC);
               Free (Lin);
               Free (M);
               Free (CM);
               Free (Mono);
               Free (C);
               Free (St0);
               Free (Pool);
               Free (Asserts);
               Start := null;
               St := Forms_Too_Large;
               return;
            end if;
            CK.Next_Layer
              (P, K, J, Vb, Mono.all, C.all, NM.all, NC.all, Lin.all);
            if J = 0 then
               Collect_Outputs
                 (P, K, NM.all, NC.all, T0, Asserts.all, NA, Ok);
               if not Ok then
                  Free (NM);
                  Free (NC);
                  Free (Lin);
                  Free (M);
                  Free (CM);
                  Free (Mono);
                  Free (C);
                  Free (St0);
                  Free (Pool);
                  Free (Asserts);
                  St := Forms_Too_Large;
                  return;
               end if;
            end if;
            Lemma_Declared_Step (P, K, J, 0);
            Copy_Layer
              (P, K, J, Mono.all, C.all, Lin.all, Pool.all, St0.all,
               Kc, Next, Ok);
            if not Ok then
               Free (NM);
               Free (NC);
               Free (Lin);
               Free (M);
               Free (CM);
               Free (Mono);
               Free (C);
               Free (St0);
               Free (Pool);
               Free (Asserts);
               St := Forms_Too_Large;
               return;
            end if;
            CK.Lemma_Walk_Step (P, K, J);
            pragma Assert
              (Proof_Only =>
                 (if J > 0 then
                    CK.Same_Shapes (NM.all, CK.Reads (P, K, J - 1))
                    and then CK.Same_Coefs (NC.all,
                                            CK.Read_Coefs (P, K, J - 1))));
            Free (M);
            Free (CM);
            Free (Lin);
            M := NM;
            CM := NC;
            Vb := Kc + P.Ninput;
         end;
      end loop;
      Free (M);
      Free (CM);
      Free (Mono);
      Free (C);
      pragma Assert
        (Proof_Only =>
           (for all J2 in 0 .. P.Last_Layer =>
              Layer_Match (P, K, J2, Pool.all, St0.all, Kc, Next)));
      begin
         Start := new CU.Start_Array (0 .. Kc);
         for I in 0 .. Kc loop
            Start (I) := St0 (I);
            pragma Loop_Invariant
              (Start /= null and then Start'First = 0
               and then Start'Last = Kc
               and then (for all I2 in 0 .. I => Start (I2) = St0 (I2)));
         end loop;
         pragma Assert
           (Proof_Only => Agree (Pool.all, Pool.all, St0.all, Start.all,
                                 Kc, Next));
         Lemma_Layers_Frame
           (P, K, 0, P.Last_Layer, Pool.all, Pool.all, St0.all, Start.all,
            Kc, Next, Kc, Pool'Last);
      end;
      Free (St0);
   end Build;

   -------------------------------------------------------------------
   --  The forms hold where the facts hold
   -------------------------------------------------------------------

   --  The value of a form in the table is the value of the wire's slots.
   procedure Lemma_Eval_Match
     (P     : PC.Packed_Circuit; K : CC.Certificate; J, G : Natural;
      Pool  : CU.Slot_Pool; Start : CU.Start_Array; V : SA.Element_Array)
   with Ghost => Proof_Only, Global => null,
        Pre  => J <= P.Last_Layer and then G <= SA.Max_Wires
                and then P.Ninput >= 1
                and then CU.Starts_Ok (Pool, Start)
                and then P.Ninput <= Natural'Last - Start'Last
                and then Pool'Last >= 0
                and then Wire_Match (P, K, J, G, Pool, Start, Start'Last,
                                     Pool'Last),
        Post =>
          Decl_Index (P, K, J, G) >= 0
          and then Decl_Index (P, K, J, G) < Start'Last
          and then Start (Decl_Index (P, K, J, G) + 1)
                   - Start (Decl_Index (P, K, J, G))
                   = CK.Count_Of (P, K, J, G)
          and then
          SA.Same
            (CP.Eval_Form
               (CU.Form_Of (Pool, Start, P.Ninput,
                            P.Ninput + Decl_Index (P, K, J, G)),
                V, CK.Count_Of (P, K, J, G)),
             CK.Eval_Slots (P, K, J, CK.Reads (P, K, J),
                            CK.Read_Coefs (P, K, J), V, G,
                            CK.Count_Of (P, K, J, G)));

   procedure Lemma_Eval_Match
     (P     : PC.Packed_Circuit; K : CC.Certificate; J, G : Natural;
      Pool  : CU.Slot_Pool; Start : CU.Start_Array; V : SA.Element_Array)
   is
      pragma Annotate
        (GNATprove, Unhide_Info, "Expression_Function_Body", CK.Eval_Slots);
      pragma Annotate
        (GNATprove, Unhide_Info, "Expression_Function_Body", Wire_Match);
      X : constant Natural := Decl_Index (P, K, J, G);
      F : constant CP.Slot_Array :=
        CU.Form_Of (Pool, Start, P.Ninput, P.Ninput + X);
      N : constant Natural := CK.Count_Of (P, K, J, G);
   begin
      pragma Assert (F'Last = N);
      for S in 1 .. N loop
         pragma Assert (F (S).A = Pool (Start (X) + S).A);
         pragma Assert (F (S).B = Pool (Start (X) + S).B);
         pragma Loop_Invariant
           (SA.Same
              (CP.Eval_Form (F, V, S),
               CK.Eval_Slots (P, K, J, CK.Reads (P, K, J),
                              CK.Read_Coefs (P, K, J), V, G, S)));
      end loop;
   end Lemma_Eval_Match;

   --  The facts of one layer give its declared wires' values.
   procedure Lemma_Declared_Of
     (P : PC.Packed_Circuit; K : CC.Certificate; V : SA.Element_Array;
      J : Natural)
   with Ghost => Proof_Only, Global => null,
        Pre  => J <= P.Last_Layer and then CK.Facts_Hold (P, K, V),
        Post => CK.Declared_Hold (P, K, J, V);

   procedure Lemma_Declared_Of
     (P : PC.Packed_Circuit; K : CC.Certificate; V : SA.Element_Array;
      J : Natural)
   is
      pragma Annotate
        (GNATprove, Unhide_Info, "Expression_Function_Body", CK.Layer_Facts);
   begin
      pragma Assert (CK.Layer_Facts (P, K, J, V));
   end Lemma_Declared_Of;

   procedure Lemma_Forms_Hold
     (P     : PC.Packed_Circuit;
      K     : CC.Certificate;
      Pool  : CU.Slot_Pool;
      Start : CU.Start_Array;
      V     : SA.Element_Array)
   is
      Kc : Natural := 0;
   begin
      Lemma_Accepted_Layer (P, K, P.Last_Layer);
      CK.Lemma_Walk_Step (P, K, P.Last_Layer);
      for J in reverse 0 .. P.Last_Layer loop
         pragma Loop_Invariant
           (Kc = CK.First_Var (P, K, J) - P.Ninput
            and then CK.First_Var (P, K, J) >= P.Ninput
            and then Kc <= Start'Last
            and then
            (for all X in 0 .. Kc - 1 =>
               SA.Same (CP.V_At (V, P.Ninput + X),
                        CP.Eval_Form
                          (CU.Form_Of (Pool, Start, P.Ninput, P.Ninput + X),
                           V, Start (X + 1) - Start (X)))));
         Lemma_Accepted_Layer (P, K, J);
         Lemma_Declared_Of (P, K, V, J);
         Lemma_Declared_Step (P, K, J, 0);
         for G in 0 .. CK.Out_Count (P, J) - 1 loop
            pragma Loop_Invariant
              (Kc = Decl_Index (P, K, J, G)
               and then Kc <= Start'Last
               and then
               (for all X in 0 .. Kc - 1 =>
                  SA.Same (CP.V_At (V, P.Ninput + X),
                           CP.Eval_Form
                             (CU.Form_Of (Pool, Start, P.Ninput,
                                          P.Ninput + X),
                              V, Start (X + 1) - Start (X)))));
            Lemma_Declared_Step (P, K, J, G);
            if not CK.Linear (P, K, J, CK.Reads (P, K, J), G) then
               Lemma_Layer_Elim
                 (P, K, J, G, Pool, Start, Start'Last, Pool'Last);
               Lemma_Eval_Match (P, K, J, G, Pool, Start, V);
               Kc := Kc + 1;
            end if;
         end loop;
         CK.Lemma_Walk_Step (P, K, J);
      end loop;
   end Lemma_Forms_Hold;

   --  The same shape and coefficients, entry by entry: the same value.
   procedure Lemma_Meaning_Cong
     (S1 : CK.Form_Shape; C1 : CK.Coef_List;
      S2 : CK.Form_Shape; C2 : CK.Coef_List;
      V  : SA.Element_Array; N : Natural)
   with Ghost => Proof_Only, Global => null,
        Pre  => N <= CK.Max_Entries
                and then (for all E in CK.Entry_Index =>
                            S1.V (E) = S2.V (E)
                            and then SA.Same (C1 (E), C2 (E))),
        Post => SA.Same (CK.Eval_Meaning (S1, C1, V, N),
                         CK.Eval_Meaning (S2, C2, V, N)),
        Subprogram_Variant => (Decreases => N);

   procedure Lemma_Meaning_Cong
     (S1 : CK.Form_Shape; C1 : CK.Coef_List;
      S2 : CK.Form_Shape; C2 : CK.Coef_List;
      V  : SA.Element_Array; N : Natural)
   is
   begin
      if N > 0 then
         Lemma_Meaning_Cong (S1, C1, S2, C2, V, N - 1);
      end if;
   end Lemma_Meaning_Cong;

   --  The facts of one layer give its assertions' zeros.
   procedure Lemma_Asserts_Of
     (P : PC.Packed_Circuit; K : CC.Certificate; V : SA.Element_Array;
      J : Natural)
   with Ghost => Proof_Only, Global => null,
        Pre  => J <= P.Last_Layer and then CK.Facts_Hold (P, K, V),
        Post => CK.Asserts_Hold (P, K, J, V);

   --  The content of one layer's facts: the body of Layer_Facts is
   --  unhidden here only, in a context without Facts_Hold, so that the
   --  goal does not carry the quantifier over every layer.
   procedure Lemma_Layer_Facts_Give
     (P : PC.Packed_Circuit; K : CC.Certificate; V : SA.Element_Array;
      J : Natural)
   with Ghost => Proof_Only, Global => null,
        Pre  => J <= P.Last_Layer and then CK.Layer_Facts (P, K, J, V),
        Post => CK.Asserts_Hold (P, K, J, V)
                and then CK.Outputs_Zero (P, K, J, V);

   procedure Lemma_Layer_Facts_Give
     (P : PC.Packed_Circuit; K : CC.Certificate; V : SA.Element_Array;
      J : Natural)
   is
      pragma Annotate
        (GNATprove, Unhide_Info, "Expression_Function_Body", CK.Layer_Facts);
   begin
      null;
   end Lemma_Layer_Facts_Give;

   procedure Lemma_Asserts_Of
     (P : PC.Packed_Circuit; K : CC.Certificate; V : SA.Element_Array;
      J : Natural)
   is
   begin
      --  One instance of Facts_Hold, with the body of Layer_Facts hidden.
      pragma Assert (CK.Layer_Facts (P, K, J, V));
      Lemma_Layer_Facts_Give (P, K, V, J);
   end Lemma_Asserts_Of;

   --  The facts of layer 0 give its outputs' zeros.
   procedure Lemma_Outputs_Of
     (P : PC.Packed_Circuit; K : CC.Certificate; V : SA.Element_Array)
   with Ghost => Proof_Only, Global => null,
        Pre  => CK.Facts_Hold (P, K, V),
        Post => CK.Outputs_Zero (P, K, 0, V);

   procedure Lemma_Outputs_Of
     (P : PC.Packed_Circuit; K : CC.Certificate; V : SA.Element_Array)
   is
   begin
      --  One instance of Facts_Hold, with the body of Layer_Facts hidden.
      pragma Assert (CK.Layer_Facts (P, K, 0, V));
      Lemma_Layer_Facts_Give (P, K, V, 0);
   end Lemma_Outputs_Of;

   procedure Lemma_Entry_Zero
     (P   : PC.Packed_Circuit;
      K   : CC.Certificate;
      Ent : Assert_Entry;
      V   : SA.Element_Array)
   is
   begin
      if Ent.A.S.N = 0 then
         SA.Lemma_Mul_Comm (SA.Zero, Meaning_At (Ent.B, V));
         SA.RL.Lemma_Mul_Zero (Meaning_At (Ent.B, V));
      elsif not Entry_Is (P, K, Ent) then
         --  An output: its meaning is zero (Outputs_Zero), so the product
         --  is, whatever the second meaning.
         declare
            G    : constant Natural := Ent.Index - CK.Len (P, 0) - 1;
            Sh_A : constant CK.Form_Shape :=
              CK.Out_Shape (P, K, 0, CK.Reads (P, K, 0),
                            CK.First_Var (P, K, 0), G);
            Co_A : constant CK.Coef_List :=
              CK.Coefs_At (CK.Out_Coefs (P, K, 0, CK.Reads (P, K, 0),
                                         CK.Read_Coefs (P, K, 0)), G);
         begin
            Lemma_Outputs_Of (P, K, V);
            CP.Lemma_Eq_Same (CK.Eval_Meaning (Sh_A, Co_A, V, Sh_A.N),
                              SA.Zero);
            Lemma_Meaning_Cong (Ent.A.S, Ent.A.C, Sh_A, Co_A, V, Sh_A.N);
            pragma Assert (SA.Same (Meaning_At (Ent.A, V), SA.Zero));
            SA.Lemma_Mul_Comm (SA.Zero, Meaning_At (Ent.B, V));
            SA.RL.Lemma_Mul_Zero (Meaning_At (Ent.B, V));
         end;
      else
         declare
            J  : constant Natural := Ent.Layer;
            N  : constant Positive := Ent.Index;
            H1 : constant Natural := CK.TT (P, J, N).H1;
            H0 : constant Natural := CK.TT (P, J, N).H0;
            Sh_A : constant CK.Form_Shape :=
              CK.Shape_At (CK.Reads (P, K, J), H1);
            Sh_B : constant CK.Form_Shape :=
              CK.Shape_At (CK.Reads (P, K, J), H0);
            Co_A : constant CK.Coef_List :=
              CK.Coefs_At (CK.Read_Coefs (P, K, J), H1);
            Co_B : constant CK.Coef_List :=
              CK.Coefs_At (CK.Read_Coefs (P, K, J), H0);
         begin
            Lemma_Asserts_Of (P, K, V, J);
            CP.Lemma_Eq_Same
              (SA."*" (CK.Eval_Meaning (Sh_A, Co_A, V, Sh_A.N),
                       CK.Eval_Meaning (Sh_B, Co_B, V, Sh_B.N)),
               SA.Zero);
            Lemma_Meaning_Cong (Ent.A.S, Ent.A.C, Sh_A, Co_A, V, Sh_A.N);
            Lemma_Meaning_Cong (Ent.B.S, Ent.B.C, Sh_B, Co_B, V, Sh_B.N);
         end;
      end if;
   end Lemma_Entry_Zero;

end Catalogue_Forms;
