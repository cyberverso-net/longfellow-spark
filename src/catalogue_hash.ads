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
with Interfaces;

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
   use type Interfaces.Unsigned_64;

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

   -------------------------------------------------------------------
   --  The logic gadgets (lib/circuits/logic/logic.h): each instance's
   --  record, with its ports as parameters (fixed by the caller, as the
   --  layout gives them), and what it means at V on bits.
   -------------------------------------------------------------------

   --  The facts of the walk at V: the forms hold, the constant is one,
   --  each entry of the assertion table has the product zero.
   function Facts_At (Cx : CE.Context; V : SA.Element_Array)
     return Boolean
   is (Catalogue_Unfolding_GF2_128.Forms_Hold
         (Cx.Pool.all, Cx.Start.all, Cx.First, V)
       and then SA.Same (CPG.V_At (V, 0), SA.One)
       and then
       (for all I in Cx.Asserts'Range =>
          SA.Same (SA."*" (CF.Meaning_At (Cx.Asserts (I).A, V),
                           CF.Meaning_At (Cx.Asserts (I).B, V)),
                   SA.Zero)))
   with Ghost => Proof_Only, Global => null,
        Pre => CE.Context_Ok (Cx);

   --  A bit at V: Same as zero or one; read as a Boolean.
   function Is_B (X : SA.Element) return Boolean is
     (SA.Same (X, SA.Zero) or else SA.Same (X, SA.One))
   with Ghost => Proof_Only, Global => null;

   function B_Of (X : SA.Element) return Boolean is (SA.Same (X, SA.One))
   with Ghost => Proof_Only, Global => null;

   --  On bits, 1 - a is not a, a b is a and b, a + b is a xor b.
   procedure Lemma_Not_B (A, R : SA.Element)
   with Ghost => Proof_Only, Global => null,
        Pre  => Is_B (A)
                and then SA.Same (R, SA."+" (SA.One,
                                             SA."*" (SA.Neg (SA.One), A))),
        Post => Is_B (R) and then B_Of (R) = not B_Of (A);

   procedure Lemma_And_B (A, B, R : SA.Element)
   with Ghost => Proof_Only, Global => null,
        Pre  => Is_B (A) and then Is_B (B)
                and then SA.Same (R, SA."*" (A, B)),
        Post => Is_B (R) and then B_Of (R) = (B_Of (A) and B_Of (B));

   procedure Lemma_Xor_B (A, B, R : SA.Element)
   with Ghost => Proof_Only, Global => null,
        Pre  => Is_B (A) and then Is_B (B)
                and then SA.Same (R, SA."+" (A, B)),
        Post => Is_B (R) and then B_Of (R) = (B_Of (A) xor B_Of (B));

   --  lnot, logic.h 239 to 242: 1 - x, as Sub writes it (Ng = -1 x).
   type Not_Rec is record
      Ng : CVG.Value;
   end record;

   function Not_Ok (N : Not_Rec; X, R : CVG.Value) return Boolean is
     (CVG.Model_Fits
      and then CVG.Is_Scaled (N.Ng, SA.Neg (SA.One), X)
      and then CVG.Is_Sum (R, CVG.Const (SA.One), N.Ng))
   with Ghost => Proof_Only, Global => null;

   procedure Lemma_Not_At (N : Not_Rec; X, R : CVG.Value;
                           V : SA.Element_Array)
   with Ghost => Proof_Only, Global => null,
        Pre  => Not_Ok (N, X, R) and then Is_B (CVG.EvalV (X, V)),
        Post => CVG.Model_Fits and then Is_B (CVG.EvalV (R, V))
                and then B_Of (CVG.EvalV (R, V))
                         = not B_Of (CVG.EvalV (X, V));

   --  land, 244 to 247: the product, as Times ran it.
   function And_Ok
     (T : CE.Times_Rec; X, Y, R : CVG.Value; Cx : CE.Context)
      return Boolean
   is (CE.Times_Ok (T, Cx)
       and then CVG.Same_Value (T.X, X) and then CVG.Same_Value (T.Y, Y)
       and then CVG.Same_Value (T.R, R))
   with Ghost => Proof_Only, Global => null,
        Pre => CE.Context_Ok (Cx);

   procedure Lemma_And_At
     (T : CE.Times_Rec; X, Y, R : CVG.Value; Cx : CE.Context;
      V : SA.Element_Array)
   with Ghost => Proof_Only, Global => null,
        Pre  => CE.Context_Ok (Cx) and then And_Ok (T, X, Y, R, Cx)
                and then Facts_At (Cx, V)
                and then Is_B (CVG.EvalV (X, V))
                and then Is_B (CVG.EvalV (Y, V)),
        Post => CVG.Model_Fits and then Is_B (CVG.EvalV (R, V))
                and then B_Of (CVG.EvalV (R, V))
                         = (B_Of (CVG.EvalV (X, V))
                            and B_Of (CVG.EvalV (Y, V)));

   --  lxor, 258 to 263, and lor_exclusive, 278: the sum.
   function Xor_Ok (X, Y, R : CVG.Value) return Boolean is
     (CVG.Model_Fits and then CVG.Is_Sum (R, X, Y))
   with Ghost => Proof_Only, Global => null;

   procedure Lemma_Xor_At (X, Y, R : CVG.Value; V : SA.Element_Array)
   with Ghost => Proof_Only, Global => null,
        Pre  => Xor_Ok (X, Y, R)
                and then Is_B (CVG.EvalV (X, V))
                and then Is_B (CVG.EvalV (Y, V)),
        Post => CVG.Model_Fits and then Is_B (CVG.EvalV (R, V))
                and then B_Of (CVG.EvalV (R, V))
                         = (B_Of (CVG.EvalV (X, V))
                            xor B_Of (CVG.EvalV (Y, V)));

   --  lor, 265 to 269: not (not a and not b).
   type Or_Rec is record
      NA, NB, NT : Not_Rec;
      T          : CE.Times_Rec;
      VA, VB, VT : CVG.Value;
   end record;

   function Or_Ok
     (O : Or_Rec; A, B, R : CVG.Value; Cx : CE.Context) return Boolean
   is (Not_Ok (O.NA, A, O.VA) and then Not_Ok (O.NB, B, O.VB)
       and then And_Ok (O.T, O.VA, O.VB, O.VT, Cx)
       and then Not_Ok (O.NT, O.VT, R))
   with Ghost => Proof_Only, Global => null,
        Pre => CE.Context_Ok (Cx);

   procedure Lemma_Or_At
     (O : Or_Rec; A, B, R : CVG.Value; Cx : CE.Context;
      V : SA.Element_Array)
   with Ghost => Proof_Only, Global => null,
        Pre  => CE.Context_Ok (Cx) and then Or_Ok (O, A, B, R, Cx)
                and then Facts_At (Cx, V)
                and then Is_B (CVG.EvalV (A, V))
                and then Is_B (CVG.EvalV (B, V)),
        Post => CVG.Model_Fits and then Is_B (CVG.EvalV (R, V))
                and then B_Of (CVG.EvalV (R, V))
                         = (B_Of (CVG.EvalV (A, V))
                            or B_Of (CVG.EvalV (B, V)));

   --  lCh, 286 to 290: x y + (1 - x) z.
   type Ch_Rec is record
      XY, T         : CE.Times_Rec;
      NX            : Not_Rec;
      VXY, VNX, VT  : CVG.Value;
   end record;

   function Ch_Ok
     (C : Ch_Rec; X, Y, Z, R : CVG.Value; Cx : CE.Context) return Boolean
   is (And_Ok (C.XY, X, Y, C.VXY, Cx)
       and then Not_Ok (C.NX, X, C.VNX)
       and then And_Ok (C.T, C.VNX, Z, C.VT, Cx)
       and then Xor_Ok (C.VXY, C.VT, R))
   with Ghost => Proof_Only, Global => null,
        Pre => CE.Context_Ok (Cx);

   procedure Lemma_Ch_At
     (C : Ch_Rec; X, Y, Z, R : CVG.Value; Cx : CE.Context;
      V : SA.Element_Array)
   with Ghost => Proof_Only, Global => null,
        Pre  => CE.Context_Ok (Cx) and then Ch_Ok (C, X, Y, Z, R, Cx)
                and then Facts_At (Cx, V)
                and then Is_B (CVG.EvalV (X, V))
                and then Is_B (CVG.EvalV (Y, V))
                and then Is_B (CVG.EvalV (Z, V)),
        Post => CVG.Model_Fits and then Is_B (CVG.EvalV (R, V))
                and then B_Of (CVG.EvalV (R, V))
                         = (if B_Of (CVG.EvalV (X, V))
                            then B_Of (CVG.EvalV (Y, V))
                            else B_Of (CVG.EvalV (Z, V)));

   --  lMaj, 293 to 299: x y + (x + y) z.
   type Maj_Rec is record
      G, T         : CE.Times_Rec;
      VP, VG, VT   : CVG.Value;
   end record;

   function Maj_Ok
     (M : Maj_Rec; X, Y, Z, R : CVG.Value; Cx : CE.Context) return Boolean
   is (Xor_Ok (X, Y, M.VP)
       and then And_Ok (M.G, X, Y, M.VG, Cx)
       and then And_Ok (M.T, M.VP, Z, M.VT, Cx)
       and then Xor_Ok (M.VG, M.VT, R))
   with Ghost => Proof_Only, Global => null,
        Pre => CE.Context_Ok (Cx);

   procedure Lemma_Maj_At
     (M : Maj_Rec; X, Y, Z, R : CVG.Value; Cx : CE.Context;
      V : SA.Element_Array)
   with Ghost => Proof_Only, Global => null,
        Pre  => CE.Context_Ok (Cx) and then Maj_Ok (M, X, Y, Z, R, Cx)
                and then Facts_At (Cx, V)
                and then Is_B (CVG.EvalV (X, V))
                and then Is_B (CVG.EvalV (Y, V))
                and then Is_B (CVG.EvalV (Z, V)),
        Post => CVG.Model_Fits and then Is_B (CVG.EvalV (R, V))
                and then B_Of (CVG.EvalV (R, V))
                         = ((B_Of (CVG.EvalV (X, V))
                             and B_Of (CVG.EvalV (Y, V)))
                            or (B_Of (CVG.EvalV (X, V))
                                and B_Of (CVG.EvalV (Z, V)))
                            or (B_Of (CVG.EvalV (Y, V))
                                and B_Of (CVG.EvalV (Z, V))));

   --  assert1, 192 to 195: not x, required zero.
   type A1_Rec is record
      N  : Not_Rec;
      VT : CVG.Value;
      A  : CE.Assert_Done;
   end record;

   function A1_Ok (R : A1_Rec; X : CVG.Value; Cx : CE.Context)
     return Boolean
   is (Not_Ok (R.N, X, R.VT) and then CE.Done_Ok (R.A, R.VT, Cx))
   with Ghost => Proof_Only, Global => null,
        Pre => CE.Context_Ok (Cx);

   procedure Lemma_A1_At
     (R : A1_Rec; X : CVG.Value; Cx : CE.Context; V : SA.Element_Array)
   with Ghost => Proof_Only, Global => null,
        Pre  => CE.Context_Ok (Cx) and then A1_Ok (R, X, Cx)
                and then Facts_At (Cx, V)
                and then Is_B (CVG.EvalV (X, V)),
        Post => CVG.Model_Fits and then B_Of (CVG.EvalV (X, V));

   --  assert_eq, 201 to 203: a + b, required zero.
   type AEq_Rec is record
      VT : CVG.Value;
      A  : CE.Assert_Done;
   end record;

   function AEq_Ok (R : AEq_Rec; A, B : CVG.Value; Cx : CE.Context)
     return Boolean
   is (Xor_Ok (A, B, R.VT) and then CE.Done_Ok (R.A, R.VT, Cx))
   with Ghost => Proof_Only, Global => null,
        Pre => CE.Context_Ok (Cx);

   procedure Lemma_AEq_At
     (R : AEq_Rec; A, B : CVG.Value; Cx : CE.Context;
      V : SA.Element_Array)
   with Ghost => Proof_Only, Global => null,
        Pre  => CE.Context_Ok (Cx) and then AEq_Ok (R, A, B, Cx)
                and then Facts_At (Cx, V),
        Post => CVG.Model_Fits
                and then SA.Same (CVG.EvalV (A, V), CVG.EvalV (B, V));

   --  assert_implies, 204 to 206: lor (lnot a, b), asserted one.
   type Imp_Rec is record
      NA       : Not_Rec;
      O        : Or_Rec;
      A1       : A1_Rec;
      VNA, VT  : CVG.Value;
   end record;

   function Imp_Ok (R : Imp_Rec; A, B : CVG.Value; Cx : CE.Context)
     return Boolean
   is (Not_Ok (R.NA, A, R.VNA)
       and then Or_Ok (R.O, R.VNA, B, R.VT, Cx)
       and then A1_Ok (R.A1, R.VT, Cx))
   with Ghost => Proof_Only, Global => null,
        Pre => CE.Context_Ok (Cx);

   procedure Lemma_Imp_At
     (R : Imp_Rec; A, B : CVG.Value; Cx : CE.Context;
      V : SA.Element_Array)
   with Ghost => Proof_Only, Global => null,
        Pre  => CE.Context_Ok (Cx) and then Imp_Ok (R, A, B, Cx)
                and then Facts_At (Cx, V)
                and then Is_B (CVG.EvalV (A, V))
                and then Is_B (CVG.EvalV (B, V)),
        Post => CVG.Model_Fits
                and then (if B_Of (CVG.EvalV (A, V))
                          then B_Of (CVG.EvalV (B, V)));

   No_Not : constant Not_Rec := (Ng => CVG.Zero_Value)
   with Ghost => Proof_Only;

   No_Or : constant Or_Rec :=
     (NA | NB | NT => No_Not, T => CE.No_Times,
      VA | VB | VT => CVG.Zero_Value)
   with Ghost => Proof_Only;

   No_A1 : constant A1_Rec :=
     (N => No_Not, VT => CVG.Zero_Value, A => CE.No_Done)
   with Ghost => Proof_Only;

   --  The bits of a vector: the ports of a comparison.
   type Bit_Vector is array (Natural range <>) of CVG.Value;
   subtype Bit8 is Bit_Vector (0 .. 7);

   --  eq_reduce and lt_reduce, logic.h 1182 to 1237: a comparison of the
   --  bits I0 .. I1 - 1 of A and B, by halves. Every comparison of the
   --  run is on 8 bits, so a range is within 0 .. 8. The record of a call
   --  is a table with a cell for each range of its recursion, the cell
   --  of (I0, I1) at row I1, column I0; its predicate reads the cells of
   --  the ranges below it.
   subtype Red_Pos is Natural range 0 .. 8;

   function Mid (I0, I1 : Red_Pos) return Red_Pos is (I0 + (I1 - I0) / 2)
   with Ghost => Proof_Only, Global => null, Pre => I0 <= I1;

   --  A range of bits of both ports, not empty.
   function Ports_Ok (A, B : Bit_Vector; I0, I1 : Red_Pos) return Boolean
   is (I0 < I1 and then I0 >= A'First and then I0 >= B'First
       and then I1 - 1 <= A'Last and then I1 - 1 <= B'Last)
   with Ghost => Proof_Only, Global => null;

   --  eq_reduce: a leaf is lnot (lxor (a, b)), a node land of the halves.
   type Eq_Cell is record
      VX   : CVG.Value;
      N    : Not_Rec;
      T    : CE.Times_Rec;
      L, H : CVG.Value;
      R    : CVG.Value;
   end record;

   type Eq_Row is array (Red_Pos) of Eq_Cell;
   type Eq_Table is array (Red_Pos) of Eq_Row;

   function Eq_Set (R : Eq_Row; I : Red_Pos; C : Eq_Cell) return Eq_Row
   is ([for J in Red_Pos => (if J = I then C else R (J))])
   with Ghost => Proof_Only, Global => null;

   --  The cell C of a leaf, on the bits X and Y.
   function Eq_Leaf_Ok (C : Eq_Cell; X, Y : CVG.Value) return Boolean
   is (Xor_Ok (X, Y, C.VX) and then Not_Ok (C.N, C.VX, C.R))
   with Ghost => Proof_Only, Global => null;

   --  The cell C of a node, on the cells Lo and Hi of its halves.
   function Eq_Node_Ok
     (C, Lo, Hi : Eq_Cell; Cx : CE.Context) return Boolean
   is (CVG.Same_Value (Lo.R, C.L) and then CVG.Same_Value (Hi.R, C.H)
       and then And_Ok (C.T, C.L, C.H, C.R, Cx))
   with Ghost => Proof_Only, Global => null, Pre => CE.Context_Ok (Cx);

   function Eq_Ok
     (Tb : Eq_Table; I0, I1 : Red_Pos; A, B : Bit_Vector; Cx : CE.Context)
      return Boolean
   is (if I1 = I0 + 1 then
         Eq_Leaf_Ok (Tb (I1) (I0), A (I0), B (I0))
       else
         Eq_Ok (Tb, I0, Mid (I0, I1), A, B, Cx)
         and then Eq_Ok (Tb, Mid (I0, I1), I1, A, B, Cx)
         and then Eq_Node_Ok (Tb (I1) (I0), Tb (Mid (I0, I1)) (I0),
                              Tb (I1) (Mid (I0, I1)), Cx))
   with Ghost => Proof_Only, Global => null,
        Pre => CE.Context_Ok (Cx) and then Ports_Ok (A, B, I0, I1),
        Subprogram_Variant => (Decreases => I1 - I0);

   --  One step of Eq_Ok. The proofs that join two halves hide the body
   --  of Eq_Ok, which the provers would otherwise unfold without end,
   --  and take the steps they need from this lemma.
   procedure Lemma_Eq_Step
     (Tb : Eq_Table; I0, I1 : Red_Pos; A, B : Bit_Vector; Cx : CE.Context)
   with Ghost => Proof_Only, Global => null,
        Pre  => CE.Context_Ok (Cx) and then Ports_Ok (A, B, I0, I1),
        Post =>
          Eq_Ok (Tb, I0, I1, A, B, Cx)
          = (if I1 = I0 + 1 then
               Eq_Leaf_Ok (Tb (I1) (I0), A (I0), B (I0))
             else
               Eq_Ok (Tb, I0, Mid (I0, I1), A, B, Cx)
               and then Eq_Ok (Tb, Mid (I0, I1), I1, A, B, Cx)
               and then Eq_Node_Ok (Tb (I1) (I0), Tb (Mid (I0, I1)) (I0),
                                    Tb (I1) (Mid (I0, I1)), Cx));

   --  The table of a node: the rows up to Im from the first half's
   --  table Lo, the others from the second's, Hi, with the node's cell C.
   function Eq_Merge
     (Lo, Hi : Eq_Table; I0, Im, I1 : Red_Pos; C : Eq_Cell) return Eq_Table
   is ([for J in Red_Pos =>
          (if J <= Im then Lo (J)
           elsif J = I1 then Eq_Set (Hi (J), I0, C)
           else Hi (J))])
   with Ghost => Proof_Only, Global => null;

   procedure Lemma_Eq_Lo
     (Lo, Hi : Eq_Table; I0, Im, I1 : Red_Pos; C : Eq_Cell;
      J0, J1 : Red_Pos; A, B : Bit_Vector; Cx : CE.Context)
   with Ghost => Proof_Only, Global => null,
        Pre  => CE.Context_Ok (Cx) and then Ports_Ok (A, B, J0, J1)
                and then J1 <= Im and then Im < I1,
        Post => (if Eq_Ok (Lo, J0, J1, A, B, Cx) then
                   Eq_Ok (Eq_Merge (Lo, Hi, I0, Im, I1, C), J0, J1, A, B,
                          Cx)),
        Subprogram_Variant => (Decreases => J1 - J0);

   procedure Lemma_Eq_Hi
     (Lo, Hi : Eq_Table; I0, Im, I1 : Red_Pos; C : Eq_Cell;
      J0, J1 : Red_Pos; A, B : Bit_Vector; Cx : CE.Context)
   with Ghost => Proof_Only, Global => null,
        Pre  => CE.Context_Ok (Cx) and then Ports_Ok (A, B, J0, J1)
                and then I0 < Im and then Im <= J0,
        Post => (if Eq_Ok (Hi, J0, J1, A, B, Cx) then
                   Eq_Ok (Eq_Merge (Lo, Hi, I0, Im, I1, C), J0, J1, A, B,
                          Cx)),
        Subprogram_Variant => (Decreases => J1 - J0);

   --  The cells of the merged table that the proofs read, one lemma
   --  each, in a context without the recursion: in the second half's
   --  ranges the cells are those of Hi (row I1 changes only at column
   --  I0, below them); at the node, its cell is C and its halves' cells
   --  are those of Lo and Hi.
   procedure Lemma_Eq_Hi_Cells
     (Lo, Hi : Eq_Table; I0, Im, I1 : Red_Pos; C : Eq_Cell;
      J0, J1 : Red_Pos; A, B : Bit_Vector; Cx : CE.Context)
   with Ghost => Proof_Only, Global => null,
        Pre  => CE.Context_Ok (Cx) and then Ports_Ok (A, B, J0, J1)
                and then I0 < Im and then Im <= J0,
        Post =>
          (if J1 = J0 + 1 then
             Eq_Leaf_Ok (Eq_Merge (Lo, Hi, I0, Im, I1, C) (J1) (J0),
                         A (J0), B (J0))
             = Eq_Leaf_Ok (Hi (J1) (J0), A (J0), B (J0))
           else
             Eq_Node_Ok
               (Eq_Merge (Lo, Hi, I0, Im, I1, C) (J1) (J0),
                Eq_Merge (Lo, Hi, I0, Im, I1, C) (Mid (J0, J1)) (J0),
                Eq_Merge (Lo, Hi, I0, Im, I1, C) (J1) (Mid (J0, J1)), Cx)
             = Eq_Node_Ok (Hi (J1) (J0), Hi (Mid (J0, J1)) (J0),
                           Hi (J1) (Mid (J0, J1)), Cx));

   procedure Lemma_Eq_Node_Cells
     (Lo, Hi : Eq_Table; I0, Im, I1 : Red_Pos; C : Eq_Cell;
      Cx : CE.Context)
   with Ghost => Proof_Only, Global => null,
        Pre  => CE.Context_Ok (Cx) and then I0 < Im and then Im < I1,
        Post =>
          Eq_Node_Ok
            (Eq_Merge (Lo, Hi, I0, Im, I1, C) (I1) (I0),
             Eq_Merge (Lo, Hi, I0, Im, I1, C) (Im) (I0),
             Eq_Merge (Lo, Hi, I0, Im, I1, C) (I1) (Im), Cx)
          = Eq_Node_Ok (C, Lo (Im) (I0), Hi (I1) (Im), Cx)
          and then CVG.Same_Value
                     (Eq_Merge (Lo, Hi, I0, Im, I1, C) (I1) (I0).R,
                      C.R);

   --  The table of a leaf: Tb with the cell C at (I0, I1).
   function Eq_Put
     (Tb : Eq_Table; I0, I1 : Red_Pos; C : Eq_Cell) return Eq_Table
   is ([for J in Red_Pos =>
          (if J = I1 then Eq_Set (Tb (J), I0, C) else Tb (J))])
   with Ghost => Proof_Only, Global => null;

   --  The templates' last steps, out of the context of Run: a leaf, and
   --  a node from its halves.
   procedure Lemma_Eq_Leaf
     (Tb : Eq_Table; I0 : Red_Pos; C : Eq_Cell; A, B : Bit_Vector;
      Cx : CE.Context)
   with Ghost => Proof_Only, Global => null,
        Pre  => CE.Context_Ok (Cx) and then I0 < Red_Pos'Last
                and then Ports_Ok (A, B, I0, I0 + 1),
        Post => (if Eq_Leaf_Ok (C, A (I0), B (I0)) then
                   Eq_Ok (Eq_Put (Tb, I0, I0 + 1, C), I0, I0 + 1, A, B,
                          Cx))
                and then CVG.Same_Value
                           (Eq_Put (Tb, I0, I0 + 1, C) (I0 + 1) (I0).R, C.R);

   procedure Lemma_Eq_Node
     (Lo, Hi : Eq_Table; I0, Im, I1 : Red_Pos; C : Eq_Cell;
      A, B : Bit_Vector; Cx : CE.Context)
   with Ghost => Proof_Only, Global => null,
        Pre  => CE.Context_Ok (Cx) and then Ports_Ok (A, B, I0, I1)
                and then I1 > I0 + 1 and then Im = Mid (I0, I1),
        Post => (if Eq_Ok (Lo, I0, Im, A, B, Cx)
                   and then Eq_Ok (Hi, Im, I1, A, B, Cx)
                   and then Eq_Node_Ok (C, Lo (Im) (I0), Hi (I1) (Im), Cx)
                 then
                   Eq_Ok (Eq_Merge (Lo, Hi, I0, Im, I1, C), I0, I1, A, B,
                          Cx))
                and then CVG.Same_Value
                           (Eq_Merge (Lo, Hi, I0, Im, I1, C) (I1) (I0).R, C.R);

   --  lt_reduce: a leaf is eq = lnot (lxor (a, b)), lt = land (lnot (a),
   --  b); a node eq = land (eq1, eq0), lt = lor_exclusive (lt1, land
   --  (eq1, lt0)), with 0 the low half and 1 the high half.
   type Lt_Cell is record
      VX, VNA                : CVG.Value;
      NE, NA                 : Not_Rec;
      TE, TL                 : CE.Times_Rec;
      E0, L0, E1, L1, VT     : CVG.Value;
      Eq, Lt                 : CVG.Value;
   end record;

   type Lt_Row is array (Red_Pos) of Lt_Cell;
   type Lt_Table is array (Red_Pos) of Lt_Row;

   function Lt_Set (R : Lt_Row; I : Red_Pos; C : Lt_Cell) return Lt_Row
   is ([for J in Red_Pos => (if J = I then C else R (J))])
   with Ghost => Proof_Only, Global => null;

   function Lt_Leaf_Ok
     (C : Lt_Cell; X, Y : CVG.Value; Cx : CE.Context) return Boolean
   is (Xor_Ok (X, Y, C.VX)
       and then Not_Ok (C.NE, C.VX, C.Eq)
       and then Not_Ok (C.NA, X, C.VNA)
       and then And_Ok (C.TL, C.VNA, Y, C.Lt, Cx))
   with Ghost => Proof_Only, Global => null, Pre => CE.Context_Ok (Cx);

   function Lt_Node_Ok
     (C, Lo, Hi : Lt_Cell; Cx : CE.Context) return Boolean
   is (CVG.Same_Value (Lo.Eq, C.E0)
       and then CVG.Same_Value (Lo.Lt, C.L0)
       and then CVG.Same_Value (Hi.Eq, C.E1)
       and then CVG.Same_Value (Hi.Lt, C.L1)
       and then And_Ok (C.TE, C.E1, C.E0, C.Eq, Cx)
       and then And_Ok (C.TL, C.E1, C.L0, C.VT, Cx)
       and then Xor_Ok (C.L1, C.VT, C.Lt))
   with Ghost => Proof_Only, Global => null, Pre => CE.Context_Ok (Cx);

   function Lt_Ok
     (Tb : Lt_Table; I0, I1 : Red_Pos; A, B : Bit_Vector; Cx : CE.Context)
      return Boolean
   is (if I1 = I0 + 1 then
         Lt_Leaf_Ok (Tb (I1) (I0), A (I0), B (I0), Cx)
       else
         Lt_Ok (Tb, I0, Mid (I0, I1), A, B, Cx)
         and then Lt_Ok (Tb, Mid (I0, I1), I1, A, B, Cx)
         and then Lt_Node_Ok (Tb (I1) (I0), Tb (Mid (I0, I1)) (I0),
                              Tb (I1) (Mid (I0, I1)), Cx))
   with Ghost => Proof_Only, Global => null,
        Pre => CE.Context_Ok (Cx) and then Ports_Ok (A, B, I0, I1),
        Subprogram_Variant => (Decreases => I1 - I0);

   --  One step of Lt_Ok, as Lemma_Eq_Step.
   procedure Lemma_Lt_Step
     (Tb : Lt_Table; I0, I1 : Red_Pos; A, B : Bit_Vector; Cx : CE.Context)
   with Ghost => Proof_Only, Global => null,
        Pre  => CE.Context_Ok (Cx) and then Ports_Ok (A, B, I0, I1),
        Post =>
          Lt_Ok (Tb, I0, I1, A, B, Cx)
          = (if I1 = I0 + 1 then
               Lt_Leaf_Ok (Tb (I1) (I0), A (I0), B (I0), Cx)
             else
               Lt_Ok (Tb, I0, Mid (I0, I1), A, B, Cx)
               and then Lt_Ok (Tb, Mid (I0, I1), I1, A, B, Cx)
               and then Lt_Node_Ok (Tb (I1) (I0), Tb (Mid (I0, I1)) (I0),
                                    Tb (I1) (Mid (I0, I1)), Cx));

   function Lt_Merge
     (Lo, Hi : Lt_Table; I0, Im, I1 : Red_Pos; C : Lt_Cell) return Lt_Table
   is ([for J in Red_Pos =>
          (if J <= Im then Lo (J)
           elsif J = I1 then Lt_Set (Hi (J), I0, C)
           else Hi (J))])
   with Ghost => Proof_Only, Global => null;

   procedure Lemma_Lt_Lo
     (Lo, Hi : Lt_Table; I0, Im, I1 : Red_Pos; C : Lt_Cell;
      J0, J1 : Red_Pos; A, B : Bit_Vector; Cx : CE.Context)
   with Ghost => Proof_Only, Global => null,
        Pre  => CE.Context_Ok (Cx) and then Ports_Ok (A, B, J0, J1)
                and then J1 <= Im and then Im < I1,
        Post => (if Lt_Ok (Lo, J0, J1, A, B, Cx) then
                   Lt_Ok (Lt_Merge (Lo, Hi, I0, Im, I1, C), J0, J1, A, B,
                          Cx)),
        Subprogram_Variant => (Decreases => J1 - J0);

   procedure Lemma_Lt_Hi
     (Lo, Hi : Lt_Table; I0, Im, I1 : Red_Pos; C : Lt_Cell;
      J0, J1 : Red_Pos; A, B : Bit_Vector; Cx : CE.Context)
   with Ghost => Proof_Only, Global => null,
        Pre  => CE.Context_Ok (Cx) and then Ports_Ok (A, B, J0, J1)
                and then I0 < Im and then Im <= J0 and then J1 <= I1,
        Post => (if Lt_Ok (Hi, J0, J1, A, B, Cx) then
                   Lt_Ok (Lt_Merge (Lo, Hi, I0, Im, I1, C), J0, J1, A, B,
                          Cx)),
        Subprogram_Variant => (Decreases => J1 - J0);

   --  The cells of the merged table that the proofs read, one lemma
   --  each, in a context without the recursion: in the second half's
   --  ranges the cells are those of Hi (row I1 changes only at column
   --  I0, below them); at the node, its cell is C and its halves' cells
   --  are those of Lo and Hi.
   procedure Lemma_Lt_Hi_Cells
     (Lo, Hi : Lt_Table; I0, Im, I1 : Red_Pos; C : Lt_Cell;
      J0, J1 : Red_Pos; A, B : Bit_Vector; Cx : CE.Context)
   with Ghost => Proof_Only, Global => null,
        Pre  => CE.Context_Ok (Cx) and then Ports_Ok (A, B, J0, J1)
                and then I0 < Im and then Im <= J0 and then J1 <= I1,
        Post =>
          (if J1 = J0 + 1 then
             Lt_Leaf_Ok (Lt_Merge (Lo, Hi, I0, Im, I1, C) (J1) (J0),
                         A (J0), B (J0), Cx)
             = Lt_Leaf_Ok (Hi (J1) (J0), A (J0), B (J0), Cx)
           else
             Lt_Node_Ok
               (Lt_Merge (Lo, Hi, I0, Im, I1, C) (J1) (J0),
                Lt_Merge (Lo, Hi, I0, Im, I1, C) (Mid (J0, J1)) (J0),
                Lt_Merge (Lo, Hi, I0, Im, I1, C) (J1) (Mid (J0, J1)), Cx)
             = Lt_Node_Ok (Hi (J1) (J0), Hi (Mid (J0, J1)) (J0),
                           Hi (J1) (Mid (J0, J1)), Cx));

   procedure Lemma_Lt_Node_Cells
     (Lo, Hi : Lt_Table; I0, Im, I1 : Red_Pos; C : Lt_Cell;
      Cx : CE.Context)
   with Ghost => Proof_Only, Global => null,
        Pre  => CE.Context_Ok (Cx) and then I0 < Im and then Im < I1,
        Post =>
          Lt_Node_Ok
            (Lt_Merge (Lo, Hi, I0, Im, I1, C) (I1) (I0),
             Lt_Merge (Lo, Hi, I0, Im, I1, C) (Im) (I0),
             Lt_Merge (Lo, Hi, I0, Im, I1, C) (I1) (Im), Cx)
          = Lt_Node_Ok (C, Lo (Im) (I0), Hi (I1) (Im), Cx)
          and then CVG.Same_Value
                     (Lt_Merge (Lo, Hi, I0, Im, I1, C) (I1) (I0).Eq,
                      C.Eq)
          and then CVG.Same_Value
                     (Lt_Merge (Lo, Hi, I0, Im, I1, C) (I1) (I0).Lt, C.Lt);

   --  The table of a leaf: Tb with the cell C at (I0, I1).
   function Lt_Put
     (Tb : Lt_Table; I0, I1 : Red_Pos; C : Lt_Cell) return Lt_Table
   is ([for J in Red_Pos =>
          (if J = I1 then Lt_Set (Tb (J), I0, C) else Tb (J))])
   with Ghost => Proof_Only, Global => null;

   --  The templates' last steps, out of the context of Run: a leaf, and
   --  a node from its halves.
   procedure Lemma_Lt_Leaf
     (Tb : Lt_Table; I0 : Red_Pos; C : Lt_Cell; A, B : Bit_Vector;
      Cx : CE.Context)
   with Ghost => Proof_Only, Global => null,
        Pre  => CE.Context_Ok (Cx) and then I0 < Red_Pos'Last
                and then Ports_Ok (A, B, I0, I0 + 1),
        Post => (if Lt_Leaf_Ok (C, A (I0), B (I0), Cx) then
                   Lt_Ok (Lt_Put (Tb, I0, I0 + 1, C), I0, I0 + 1, A, B,
                          Cx))
                and then CVG.Same_Value
                           (Lt_Put (Tb, I0, I0 + 1, C) (I0 + 1) (I0).Eq, C.Eq)
                and then CVG.Same_Value
                           (Lt_Put (Tb, I0, I0 + 1, C) (I0 + 1) (I0).Lt, C.Lt);

   procedure Lemma_Lt_Node
     (Lo, Hi : Lt_Table; I0, Im, I1 : Red_Pos; C : Lt_Cell;
      A, B : Bit_Vector; Cx : CE.Context)
   with Ghost => Proof_Only, Global => null,
        Pre  => CE.Context_Ok (Cx) and then Ports_Ok (A, B, I0, I1)
                and then I1 > I0 + 1 and then Im = Mid (I0, I1),
        Post => (if Lt_Ok (Lo, I0, Im, A, B, Cx)
                   and then Lt_Ok (Hi, Im, I1, A, B, Cx)
                   and then Lt_Node_Ok (C, Lo (Im) (I0), Hi (I1) (Im), Cx)
                 then
                   Lt_Ok (Lt_Merge (Lo, Hi, I0, Im, I1, C), I0, I1, A, B,
                          Cx))
                and then CVG.Same_Value
                           (Lt_Merge (Lo, Hi, I0, Im, I1, C) (I1) (I0).Eq,
                            C.Eq)
                and then CVG.Same_Value
                           (Lt_Merge (Lo, Hi, I0, Im, I1, C) (I1) (I0).Lt,
                            C.Lt);

   --  The meaning at V. Bits_At: the bits I0 .. I1 - 1 of A are bits.
   --  Eq_Of: A and B agree there. Lt_Of: A is below B there, read with
   --  bit I1 - 1 the most significant: at some K, a is 0 and b is 1, and
   --  above K they agree.
   function Bits_At
     (A : Bit_Vector; I0, I1 : Red_Pos; V : SA.Element_Array)
      return Boolean
   is (for all I in I0 .. I1 - 1 => Is_B (CVG.EvalV (A (I), V)))
   with Ghost => Proof_Only, Global => null,
        Pre => CVG.Model_Fits and then I0 >= A'First
               and then (if I0 < I1 then I1 - 1 <= A'Last);

   function Eq_Of
     (A, B : Bit_Vector; I0, I1 : Red_Pos; V : SA.Element_Array)
      return Boolean
   is (for all I in I0 .. I1 - 1 =>
         B_Of (CVG.EvalV (A (I), V)) = B_Of (CVG.EvalV (B (I), V)))
   with Ghost => Proof_Only, Global => null,
        Pre => CVG.Model_Fits and then I0 >= A'First and then I0 >= B'First
               and then (if I0 < I1 then
                           I1 - 1 <= A'Last and then I1 - 1 <= B'Last);

   function Lt_At
     (A, B : Bit_Vector; K, I1 : Red_Pos; V : SA.Element_Array)
      return Boolean
   is (not B_Of (CVG.EvalV (A (K), V)) and then B_Of (CVG.EvalV (B (K), V))
       and then Eq_Of (A, B, K + 1, I1, V))
   with Ghost => Proof_Only, Global => null,
        Pre => CVG.Model_Fits and then K < I1
               and then K >= A'First and then K >= B'First
               and then K <= A'Last and then K <= B'Last
               and then I1 - 1 <= A'Last and then I1 - 1 <= B'Last;

   function Lt_Of
     (A, B : Bit_Vector; I0, I1 : Red_Pos; V : SA.Element_Array)
      return Boolean
   is (for some K in I0 .. I1 - 1 => Lt_At (A, B, K, I1, V))
   with Ghost => Proof_Only, Global => null,
        Pre => CVG.Model_Fits and then I0 >= A'First and then I0 >= B'First
               and then (if I0 < I1 then
                           I1 - 1 <= A'Last and then I1 - 1 <= B'Last);

   procedure Lemma_Eq_At
     (Tb : Eq_Table; I0, I1 : Red_Pos; A, B : Bit_Vector; Cx : CE.Context;
      V : SA.Element_Array)
   with Ghost => Proof_Only, Global => null,
        Pre  => CE.Context_Ok (Cx) and then Ports_Ok (A, B, I0, I1)
                and then Eq_Ok (Tb, I0, I1, A, B, Cx)
                and then Facts_At (Cx, V) and then CVG.Model_Fits
                and then Bits_At (A, I0, I1, V)
                and then Bits_At (B, I0, I1, V),
        Post => Is_B (CVG.EvalV (Tb (I1) (I0).R, V))
                and then B_Of (CVG.EvalV (Tb (I1) (I0).R, V))
                         = Eq_Of (A, B, I0, I1, V),
        Subprogram_Variant => (Decreases => I1 - I0);

   --  The step of a node of lt_reduce, on the meaning alone.
   procedure Lemma_Lt_Split
     (A, B : Bit_Vector; I0, Im, I1 : Red_Pos; V : SA.Element_Array)
   with Ghost => Proof_Only, Global => null,
        Pre  => CVG.Model_Fits and then I0 < Im and then Im < I1
                and then Ports_Ok (A, B, I0, I1),
        Post => Lt_Of (A, B, I0, I1, V)
                = (Lt_Of (A, B, Im, I1, V)
                   or else (Eq_Of (A, B, Im, I1, V)
                            and then Lt_Of (A, B, I0, Im, V)))
                and then not (Lt_Of (A, B, Im, I1, V)
                              and then Eq_Of (A, B, Im, I1, V))
                and then Eq_Of (A, B, I0, I1, V)
                         = (Eq_Of (A, B, I0, Im, V)
                            and then Eq_Of (A, B, Im, I1, V));

   procedure Lemma_Lt_At
     (Tb : Lt_Table; I0, I1 : Red_Pos; A, B : Bit_Vector; Cx : CE.Context;
      V : SA.Element_Array)
   with Ghost => Proof_Only, Global => null,
        Pre  => CE.Context_Ok (Cx) and then Ports_Ok (A, B, I0, I1)
                and then Lt_Ok (Tb, I0, I1, A, B, Cx)
                and then Facts_At (Cx, V) and then CVG.Model_Fits
                and then Bits_At (A, I0, I1, V)
                and then Bits_At (B, I0, I1, V),
        Post => Is_B (CVG.EvalV (Tb (I1) (I0).Eq, V))
                and then B_Of (CVG.EvalV (Tb (I1) (I0).Eq, V))
                         = Eq_Of (A, B, I0, I1, V)
                and then Is_B (CVG.EvalV (Tb (I1) (I0).Lt, V))
                and then B_Of (CVG.EvalV (Tb (I1) (I0).Lt, V))
                         = Lt_Of (A, B, I0, I1, V),
        Subprogram_Variant => (Decreases => I1 - I0);

   --  vbit, logic.h 778 to 784: bit I of N as a constant.
   function Bit_Set (N : Interfaces.Unsigned_64; I : Natural) return Boolean
   is (I < 64 and then (Interfaces.Shift_Right (N, I) and 1) = 1)
   with Ghost => Proof_Only, Global => null;

   function VBit_Of (N : Interfaces.Unsigned_64; I : Natural)
     return CVG.Value
   is (CVG.Const (if Bit_Set (N, I) then SA.One else SA.Zero))
   with Ghost => Proof_Only, Global => null;

   --  The constant's bits, as vbit gave them.
   function Const_Bits (B : Bit8; N : Interfaces.Unsigned_64) return Boolean
   is (for all I in 0 .. 7 => CVG.Same_Value (B (I), VBit_Of (N, I)))
   with Ghost => Proof_Only, Global => null;

   procedure Lemma_Const_Bits
     (B : Bit8; N : Interfaces.Unsigned_64; V : SA.Element_Array)
   with Ghost => Proof_Only, Global => null,
        Pre  => CVG.Model_Fits and then Const_Bits (B, N),
        Post => Bits_At (B, 0, 8, V)
                and then (for all I in 0 .. 7 =>
                            B_Of (CVG.EvalV (B (I), V)) = Bit_Set (N, I));

   --  veq, logic.h 925 to 932: A equals the constant N.
   type Veq_Rec is record
      B  : Bit8;
      Tb : Eq_Table;
   end record;

   function Veq_Ok
     (Q : Veq_Rec; A : Bit8; N : Interfaces.Unsigned_64; R : CVG.Value;
      Cx : CE.Context) return Boolean
   is (Const_Bits (Q.B, N)
       and then Eq_Ok (Q.Tb, 0, 8, A, Q.B, Cx)
       and then CVG.Same_Value (Q.Tb (8) (0).R, R))
   with Ghost => Proof_Only, Global => null,
        Pre => CE.Context_Ok (Cx);

   procedure Lemma_Veq_At
     (Q : Veq_Rec; A : Bit8; N : Interfaces.Unsigned_64; R : CVG.Value;
      Cx : CE.Context; V : SA.Element_Array)
   with Ghost => Proof_Only, Global => null,
        Pre  => CE.Context_Ok (Cx) and then Veq_Ok (Q, A, N, R, Cx)
                and then Facts_At (Cx, V) and then CVG.Model_Fits
                and then Bits_At (A, 0, 8, V),
        Post => Is_B (CVG.EvalV (R, V))
                and then B_Of (CVG.EvalV (R, V))
                         = (for all I in 0 .. 7 =>
                              B_Of (CVG.EvalV (A (I), V)) = Bit_Set (N, I));

   --  vleq, logic.h 952 to 956: A at most the constant N, as not (N < A).
   --  vlt, 934 to 937, is the lt of lt_reduce over the 8 bits.
   type Vleq_Rec is record
      B  : Bit8;
      Tb : Lt_Table;
      VT : CVG.Value;
      N  : Not_Rec;
   end record;

   function Vleq_Ok
     (Q : Vleq_Rec; A : Bit8; N : Interfaces.Unsigned_64; R : CVG.Value;
      Cx : CE.Context) return Boolean
   is (Const_Bits (Q.B, N)
       and then Lt_Ok (Q.Tb, 0, 8, Q.B, A, Cx)
       and then CVG.Same_Value (Q.Tb (8) (0).Lt, Q.VT)
       and then Not_Ok (Q.N, Q.VT, R))
   with Ghost => Proof_Only, Global => null,
        Pre => CE.Context_Ok (Cx);

   --  N below A at V: at some K, a is 1 and N's bit is 0, and above K
   --  they agree.
   function Above_At
     (A : Bit8; N : Interfaces.Unsigned_64; K : Natural;
      V : SA.Element_Array) return Boolean
   is (B_Of (CVG.EvalV (A (K), V)) and then not Bit_Set (N, K)
       and then (for all J in K + 1 .. 7 =>
                   B_Of (CVG.EvalV (A (J), V)) = Bit_Set (N, J)))
   with Ghost => Proof_Only, Global => null,
        Pre => CVG.Model_Fits and then K <= 7;

   function Above_Of
     (A : Bit8; N : Interfaces.Unsigned_64; V : SA.Element_Array)
      return Boolean
   is (for some K in 0 .. 7 => Above_At (A, N, K, V))
   with Ghost => Proof_Only, Global => null,
        Pre => CVG.Model_Fits;

   procedure Lemma_Vleq_At
     (Q : Vleq_Rec; A : Bit8; N : Interfaces.Unsigned_64; R : CVG.Value;
      Cx : CE.Context; V : SA.Element_Array)
   with Ghost => Proof_Only, Global => null,
        Pre  => CE.Context_Ok (Cx) and then Vleq_Ok (Q, A, N, R, Cx)
                and then Facts_At (Cx, V) and then CVG.Model_Fits
                and then Bits_At (A, 0, 8, V),
        Post => Is_B (CVG.EvalV (R, V))
                and then B_Of (CVG.EvalV (R, V)) = not Above_Of (A, N, V);

   No_Eq_Cell : constant Eq_Cell :=
     (VX | L | H | R => CVG.Zero_Value, N => No_Not, T => CE.No_Times)
   with Ghost => Proof_Only;

   No_Lt_Cell : constant Lt_Cell :=
     (VX | VNA | E0 | L0 | E1 | L1 | VT | Eq | Lt => CVG.Zero_Value,
      NE | NA => No_Not, TE | TL => CE.No_Times)
   with Ghost => Proof_Only;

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
