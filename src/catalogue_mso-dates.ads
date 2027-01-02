--  The clauses Valid_From and Valid_Until of Mdoc_Relation.Hash, from
--  the records of the second run (ADR 0099): at an evaluation of the
--  circuit whose facts hold,
--  - the shift at a date's index gives the MSO's bytes there;
--  - assert_bytes_at makes them the key's;
--  - Memcmp::leq, asserted, orders the twenty bytes after the key and
--    now's twenty bytes, as Date_Leq does.
--
--  A child unit of Catalogue_Mso, proved apart from the unit that runs
--  the templates. Nothing here is trusted and nothing executes: every
--  subprogram is a ghost lemma.
--
--  Proof status: every lemma proved (Gold). Partition catalogue-mso.

pragma SPARK_Mode (On);

with Interfaces;
with Mdoc_Relation.Hash;
with Catalogue_Hash.Chain;
with Catalogue_Mso.Shifts;

package Catalogue_Mso.Dates
  with Ghost => Proof_Only
is

   package MH renames Mdoc_Relation.Hash;
   package C renames Catalogue_Hash.Chain;
   package Shs renames Catalogue_Mso.Shifts;

   subtype U64 is Interfaces.Unsigned_64;
   use type Interfaces.Unsigned_8;

   --  The evaluation: the facts hold at V, whose inputs are X and W,
   --  and the inputs the circuit takes as bits are bits.
   function Env_Ok
     (Cx : CE.Context; V, X, W : SA.Element_Array) return Boolean
   is (CE.Context_Ok (Cx) and then CH.Facts_At (Cx, V)
       and then CVG.Model_Fits
       and then X'First = 0 and then X'Last = CH.Public_Count - 1
       and then W'First = 0 and then W'Last = MH.Private_Count - 1
       and then C.X_Is_V (X, V) and then C.W_Is_V (W, V)
       and then MH.Bits_In (X, MH.X_Id, MH.X_Tags - MH.X_Id)
       and then MH.Bits_In (W, MH.W_E, MH.W_Blocks - MH.W_E))
   with Global => null;

   --  Twelve bits in four groups of three, from the top.
   procedure Lemma_Groups (N : U64)
   with Global => null,
        Pre  => N < 4_096,
        Post => Natural (N)
                = SC.Value3 (CH.Bit_Set (N, 9), CH.Bit_Set (N, 10),
                             CH.Bit_Set (N, 11)) * 512
                  + SC.Value3 (CH.Bit_Set (N, 6), CH.Bit_Set (N, 7),
                               CH.Bit_Set (N, 8)) * 64
                  + SC.Value3 (CH.Bit_Set (N, 3), CH.Bit_Set (N, 4),
                               CH.Bit_Set (N, 5)) * 8
                  + SC.Value3 (CH.Bit_Set (N, 0), CH.Bit_Set (N, 1),
                               CH.Bit_Set (N, 2));

   --  The bits Am, the index's variables, give at V the index of the
   --  witness that check_index bounded.
   procedure Lemma_Amount_Index
     (Am : CH.Bit_Vector; R : Index_Rec; Pos : Natural;
      Hs : CH.Shape_State; Cx : CE.Context; V, X, W : SA.Element_Array)
   with Global => null,
        Pre  => Env_Ok (Cx, V, X, W) and then Pos <= CH.W_Pads - 12
                and then Index_Ok (R, Pos, Hs, Cx)
                and then Am'First = 0 and then Am'Last = 11
                and then
                (for all J in Ix_Bit =>
                   CVG.Same_Value
                     (Am (J), CVG.Var (CH.Public_Count + Pos + J))),
        Post => (for all J in Ix_Bit => CH.Is_B (CVG.EvalV (Am (J), V)))
                and then Shs.Amount_At (Am, V) = MH.Index_At (W, Pos);

   --  The MSO's bits at V are the message's from byte 7 on.
   procedure Lemma_Mso_Bits (V, X, W : SA.Element_Array; Cx : CE.Context)
   with Global => null,
        Pre  => Env_Ok (Cx, V, X, W),
        Post => Shs.In_Bits (Mso_Count, Mso_First, V)
                and then
                (for all Y in 0 .. Mso_Count - 1 =>
                   (for all T in Byte_Bit =>
                      Shs.In_Bit (Mso_Count, Mso_First, Y, T, V)
                      = CH.Bit_Set
                          (U64 (MH.Decode_Private (W).Message (7 + Y)), T)));

   --  assert_bytes_at at V: the rows' bits are the pattern's.
   procedure Lemma_Bytes_At
     (Ar : Ab_Recs; Tb : Sh_Table; From : Natural; Want : Byte_List;
      Cx : CE.Context; V : SA.Element_Array)
   with Global => null,
        Pre  => CE.Context_Ok (Cx) and then Want'First = 0
                and then Want'Last in 0 .. 63
                and then From <= Sh_Row'Last - Want'Last
                and then Bytes_Ok (Ar, Tb, From, Want, Cx)
                and then CH.Facts_At (Cx, V) and then CVG.Model_Fits,
        Post => (for all I in 0 .. Want'Last =>
                   (for all T in Byte_Bit =>
                      CH.Is_B (CVG.EvalV (Tb (From + I) (T), V))
                      and then CH.B_Of (CVG.EvalV (Tb (From + I) (T), V))
                               = CH.Bit_Set (U64 (Want (I)), T)));

   --  A date's rows at V: the MSO's bytes at its index.
   procedure Lemma_Window
     (Sm : Shape_State; S : Date_Site; Hs : CH.Shape_State;
      Cx : CE.Context; V, X, W : SA.Element_Array)
   with Global => null,
        Pre  => Env_Ok (Cx, V, X, W)
                and then Index_Ok (Sm.Ix (S), Index_Pos (S), Hs, Cx)
                and then Date_Ok (Sm.Dt (S), S, Sm.Nw, Cx),
        Post => (for all I in 0 .. Date_Count (S) - 1 =>
                   (for all T in Byte_Bit =>
                      CH.Is_B (CVG.EvalV (Sm.Dt (S).Cb (I) (T), V))
                      and then
                      CH.B_Of (CVG.EvalV (Sm.Dt (S).Cb (I) (T), V))
                      = CH.Bit_Set
                          (U64 (MH.Mso_At
                                  (MH.Decode_Private (W),
                                   MH.Index_At (W, Index_Pos (S)), I)),
                           T)));

   --  Now's rows at V: the public input's bytes.
   procedure Lemma_Now_At
     (Nw : Sh_Table; Cx : CE.Context; V, X, W : SA.Element_Array)
   with Global => null,
        Pre  => Env_Ok (Cx, V, X, W)
                and then
                (for all I in 0 .. 19 =>
                   (for all T in Byte_Bit =>
                      CVG.Same_Value
                        (Nw (I) (T), CVG.Var (X_Now + 8 * I + T)))),
        Post => (for all I in 0 .. 19 =>
                   (for all T in Byte_Bit =>
                      CH.Is_B (CVG.EvalV (Nw (I) (T), V))
                      and then CH.B_Of (CVG.EvalV (Nw (I) (T), V))
                               = CH.Bit_Set
                                   (U64 (MH.Decode_Public (X).Now (I)), T)));

   --  Byte I of an arranged vector, last byte first: its bits 8 (19 -
   --  I) to 8 (19 - I) + 7 are bits at V, those of Byte.
   function Byte_At
     (R : CH.Bit_Vector; I : Natural; Byte : U64; V : SA.Element_Array)
      return Boolean
   is (for all J in Byte_Bit =>
         CH.Is_B (CVG.EvalV (R (8 * (19 - I) + J), V))
         and then CH.B_Of (CVG.EvalV (R (8 * (19 - I) + J), V))
                  = CH.Bit_Set (Byte, J))
   with Global => null,
        Pre => CVG.Model_Fits and then R'First = 0 and then R'Last = 159
               and then I <= 19;

   --  One byte of the arranged vectors: bits 8 M to 8 M + 7, M = 19 -
   --  I, are byte I.
   procedure Lemma_Byte_Order
     (Ra, Rb : CH.Bit_Vector; Ab, Bb : MH.Date_Bytes; I : Natural;
      V : SA.Element_Array)
   with Global => null,
        Pre  => CVG.Model_Fits and then Ra'First = 0 and then Ra'Last = 159
                and then Rb'First = 0 and then Rb'Last = 159
                and then I <= 19
                and then Byte_At (Ra, I, U64 (Ab (I)), V)
                and then Byte_At (Rb, I, U64 (Bb (I)), V),
        Post => Wlt_Of (Rb, Ra, 8 * (19 - I), 8 * (19 - I) + 8, V)
                = (Bb (I) < Ab (I))
                and then Weq_Of (Rb, Ra, 8 * (19 - I), 8 * (19 - I) + 8, V)
                         = (Bb (I) = Ab (I));

   --  The arranged vectors: B below A as numbers, last byte first, is
   --  B before A in the order of bytes.
   procedure Lemma_Wlt_Bytes
     (Ra, Rb : CH.Bit_Vector; Ab, Bb : MH.Date_Bytes; V : SA.Element_Array)
   with Global => null,
        Pre  => CVG.Model_Fits and then Ra'First = 0 and then Ra'Last = 159
                and then Rb'First = 0 and then Rb'Last = 159
                and then
                (for all I in 0 .. 19 =>
                   Byte_At (Ra, I, U64 (Ab (I)), V)
                   and then Byte_At (Rb, I, U64 (Bb (I)), V)),
        Post => Wlt_Of (Rb, Ra, 0, 160, V)
                = (for some I in 0 .. 19 =>
                     Bb (I) < Ab (I)
                     and then (for all J in 0 .. I - 1 => Bb (J) = Ab (J)));

   --  B not before A is A at most B.
   procedure Lemma_Not_Before (Ab, Bb : MH.Date_Bytes)
   with Global => null,
        Pre  => not (for some I in 0 .. 19 =>
                       Bb (I) < Ab (I)
                       and then (for all J in 0 .. I - 1 => Bb (J) = Ab (J))),
        Post => MH.Date_Leq (Ab, Bb);

   --  Memcmp::leq, asserted, at V: A at most B.
   procedure Lemma_Leq_At
     (Lr : Leq_Rec; Ta : Sh_Table; Fa : Natural; Tb : Sh_Table;
      Fb : Natural; Ab, Bb : MH.Date_Bytes; Cx : CE.Context;
      V : SA.Element_Array)
   with Global => null,
        Pre  => CE.Context_Ok (Cx) and then Fa <= Sh_Row'Last - 19
                and then Fb <= Sh_Row'Last - 19
                and then Leq_Ok (Lr, Ta, Fa, Tb, Fb, Cx)
                and then CH.Facts_At (Cx, V) and then CVG.Model_Fits
                and then
                (for all I in 0 .. 19 =>
                   (for all J in Byte_Bit =>
                      CH.Is_B (CVG.EvalV (Ta (Fa + I) (J), V))
                      and then CH.B_Of (CVG.EvalV (Ta (Fa + I) (J), V))
                               = CH.Bit_Set (U64 (Ab (I)), J)
                      and then CH.Is_B (CVG.EvalV (Tb (Fb + I) (J), V))
                      and then CH.B_Of (CVG.EvalV (Tb (Fb + I) (J), V))
                               = CH.Bit_Set (U64 (Bb (I)), J))),
        Post => MH.Date_Leq (Ab, Bb);

   --  The clauses.
   procedure Lemma_Valid_From
     (Sm : Shape_State; Hs : CH.Shape_State; Cx : CE.Context;
      V, X, W : SA.Element_Array)
   with Global => null,
        Pre  => Env_Ok (Cx, V, X, W)
                and then CH.Shape_Length (Hs, Cx)
                and then Index_Ok (Sm.Ix (0), Index_Pos (0), Hs, Cx)
                and then Shape_Dates (Sm, Cx),
        Post => MH.Valid_From (MH.Decode_Public (X), MH.Decode_Private (W));

   procedure Lemma_Valid_Until
     (Sm : Shape_State; Hs : CH.Shape_State; Cx : CE.Context;
      V, X, W : SA.Element_Array)
   with Global => null,
        Pre  => Env_Ok (Cx, V, X, W)
                and then CH.Shape_Length (Hs, Cx)
                and then Index_Ok (Sm.Ix (1), Index_Pos (1), Hs, Cx)
                and then Shape_Dates (Sm, Cx),
        Post => MH.Valid_Until (MH.Decode_Public (X), MH.Decode_Private (W));

end Catalogue_Mso.Dates;
