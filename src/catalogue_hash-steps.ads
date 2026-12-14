--  The steps of the records of the end of the run (assert_hash,
--  assert_zero_padding, find_len, extract_vind): which records are kept
--  up to a point of the run, a record added, and the records complete
--  as Run_Shape states them.
--
--  The run keeps its records in arrays it updates one record at a time.
--  Each lemma here states one such update: the records kept before it
--  are still kept after it, and the new one is added. The run's body
--  calls them and proves nothing about the arrays itself, so that the
--  provers of the run do not see the arrays' quantifiers.
--
--  A child unit of Catalogue_Hash: its proof is generated and run apart
--  from the unit that runs the templates.
--
--  Nothing here is trusted and nothing executes: every subprogram is a
--  ghost function or lemma.
--
--  Proof status: every lemma proved (Gold). Partition
--  catalogue-clauses.

pragma SPARK_Mode (On);

package Catalogue_Hash.Steps
  with Ghost => Proof_Only
is

   -------------------------------------------------------------------
   --  Chain: assert_hash
   -------------------------------------------------------------------

   --  The selectors of the blocks below N.
   function Sb_Upto
     (Hs : Hash_Recs; Nb : Bit8; Cx : CE.Context; N : Natural)
      return Boolean
   is (for all B2 in Block_Index =>
         (if B2 < N then Sel_Bk_Ok (Hs.Bk (B2), Nb, B2, Cx)))
   with Global => null, Pre => CE.Context_Ok (Cx);

   --  Element P of the sum after block Bk.
   function Sel_At
     (Hs : Hash_Recs; Bk : Block_Index; P : Sel_Index; Cx : CE.Context)
      return Boolean
   is (Sel_Ok (Hs.Sl (Bk, P), Hs.Bk (Bk).Bt,
               (if Bk = 0 then CVG.Zero_Value else Hs.Sl (Bk - 1, P).S),
               Bk, P, Cx))
   with Global => null, Pre => CE.Context_Ok (Cx);

   --  The sums of the blocks below Bk, and of block Bk below P.
   function Sl_Upto
     (Hs : Hash_Recs; Cx : CE.Context; Bk, P : Natural) return Boolean
   is (for all B2 in Block_Index =>
         (for all P2 in Sel_Index =>
            (if B2 < Bk or else (B2 = Bk and then P2 < P) then
               Sel_At (Hs, B2, P2, Cx))))
   with Global => null, Pre => CE.Context_Ok (Cx);

   --  The selected elements below P plucked.
   function Pl_Upto (Hs : Hash_Recs; Cx : CE.Context; P : Natural)
     return Boolean
   is (for all P2 in Sel_Index =>
         (if P2 < P then
            Sel_Pluck_Ok (Hs.Pl (P2), Hs.Sl (Max_Blocks - 1, P2).S, Cx)))
   with Global => null, Pre => CE.Context_Ok (Cx);

   --  The assertions of the words below J, and of word J below Q.
   function Eq_Upto (Hs : Hash_Recs; Cx : CE.Context; J, Q : Natural)
     return Boolean
   is (for all J2 in State_Word =>
         (for all Q2 in Gadgets.Bit_Index =>
            (if J2 < J or else (J2 = J and then Q2 < Q) then
               E_Eq_Ok (Hs.Eq (J2, Q2), Hs.Pl, J2, Q2, Cx))))
   with Global => null, Pre => CE.Context_Ok (Cx);

   function Sb_Put (Hs : Hash_Recs; Bk : Block_Index; R : Sel_Bk_Rec)
     return Hash_Recs
   is ((Hs with delta Bk => (Hs.Bk with delta Bk => R)))
   with Global => null;

   function Sl_Put
     (Hs : Hash_Recs; Bk : Block_Index; P : Sel_Index; R : Sel_Rec)
      return Hash_Recs
   is ((Hs with delta Sl => Hs.Sl'Update ((Bk, P) => R)))
   with Global => null;

   function Pl_Put (Hs : Hash_Recs; P : Sel_Index; R : Sel_Pluck)
     return Hash_Recs
   is ((Hs with delta Pl => (Hs.Pl with delta P => R)))
   with Global => null;

   function Eq_Put
     (Hs : Hash_Recs; J : State_Word; Q : Gadgets.Bit_Index; R : E_Eq_Rec)
      return Hash_Recs
   is ((Hs with delta Eq => Hs.Eq'Update ((J, Q) => R)))
   with Global => null;

   --  Nothing is recorded yet.
   procedure Lemma_Hs_Start (Hs : Hash_Recs; Nb : Bit8; Cx : CE.Context)
   with Global => null,
        Pre  => CE.Context_Ok (Cx),
        Post => Sb_Upto (Hs, Nb, Cx, 0) and then Sl_Upto (Hs, Cx, 0, 0);

   --  The selector of block Bk added.
   procedure Lemma_Sb_Put
     (Hs : Hash_Recs; Nb : Bit8; Cx : CE.Context; Bk : Block_Index;
      R  : Sel_Bk_Rec)
   with Global => null,
        Pre  => CE.Context_Ok (Cx),
        Post => (if Sb_Upto (Hs, Nb, Cx, Bk)
                   and then Sel_Bk_Ok (R, Nb, Bk, Cx)
                 then Sb_Upto (Sb_Put (Hs, Bk, R), Nb, Cx, Bk + 1))
                and then
                (if Sl_Upto (Hs, Cx, Bk, 0)
                 then Sl_Upto (Sb_Put (Hs, Bk, R), Cx, Bk, 0));

   --  Element P of block Bk's sum added.
   procedure Lemma_Sl_Put
     (Hs : Hash_Recs; Nb : Bit8; Cx : CE.Context; Bk : Block_Index;
      P  : Sel_Index; R : Sel_Rec)
   with Global => null,
        Pre  => CE.Context_Ok (Cx),
        Post => (if Sl_Upto (Hs, Cx, Bk, P)
                   and then
                   Sel_Ok (R, Hs.Bk (Bk).Bt,
                           (if Bk = 0 then CVG.Zero_Value
                            else Hs.Sl (Bk - 1, P).S),
                           Bk, P, Cx)
                 then Sl_Upto (Sl_Put (Hs, Bk, P, R), Cx, Bk, P + 1))
                and then
                (if Sb_Upto (Hs, Nb, Cx, Bk + 1)
                 then Sb_Upto (Sl_Put (Hs, Bk, P, R), Nb, Cx, Bk + 1));

   --  The end of block Bk's sum is the start of the next.
   procedure Lemma_Sl_Next
     (Hs : Hash_Recs; Cx : CE.Context; Bk : Block_Index)
   with Global => null,
        Pre  => CE.Context_Ok (Cx),
        Post => (if Sl_Upto (Hs, Cx, Bk, 64) then Sl_Upto (Hs, Cx, Bk + 1, 0));

   --  Selected element P plucked, during word J.
   procedure Lemma_Pl_Put
     (Hs : Hash_Recs; Nb : Bit8; Cx : CE.Context; P : Sel_Index;
      J  : State_Word; R : Sel_Pluck)
   with Global => null,
        Pre  => CE.Context_Ok (Cx),
        Post => (if Pl_Upto (Hs, Cx, P)
                   and then
                   Sel_Pluck_Ok (R, Hs.Sl (Max_Blocks - 1, P).S, Cx)
                 then Pl_Upto (Pl_Put (Hs, P, R), Cx, P + 1))
                and then
                (if Eq_Upto (Hs, Cx, J, 0) and then P >= 8 * J
                 then Eq_Upto (Pl_Put (Hs, P, R), Cx, J, 0))
                and then
                (if Sb_Upto (Hs, Nb, Cx, Max_Blocks)
                   and then Sl_Upto (Hs, Cx, Max_Blocks, 0)
                 then Sb_Upto (Pl_Put (Hs, P, R), Nb, Cx, Max_Blocks)
                      and then
                      Sl_Upto (Pl_Put (Hs, P, R), Cx, Max_Blocks, 0));

   --  Bit Q of word J asserted.
   procedure Lemma_Eq_Put
     (Hs : Hash_Recs; Nb : Bit8; Cx : CE.Context; J : State_Word;
      Q  : Gadgets.Bit_Index; R : E_Eq_Rec)
   with Global => null,
        Pre  => CE.Context_Ok (Cx),
        Post => (if Eq_Upto (Hs, Cx, J, Q)
                   and then E_Eq_Ok (R, Hs.Pl, J, Q, Cx)
                 then Eq_Upto (Eq_Put (Hs, J, Q, R), Cx, J, Q + 1))
                and then
                (if Sb_Upto (Hs, Nb, Cx, Max_Blocks)
                   and then Sl_Upto (Hs, Cx, Max_Blocks, 0)
                 then Sb_Upto (Eq_Put (Hs, J, Q, R), Nb, Cx, Max_Blocks)
                      and then
                      Sl_Upto (Eq_Put (Hs, J, Q, R), Cx, Max_Blocks, 0))
                and then
                (for all P in 0 .. 8 * J + 8 =>
                   (if Pl_Upto (Hs, Cx, P)
                    then Pl_Upto (Eq_Put (Hs, J, Q, R), Cx, P)));

   --  The end of word J's assertions is the start of the next.
   procedure Lemma_Eq_Next
     (Hs : Hash_Recs; Cx : CE.Context; J : State_Word)
   with Global => null,
        Pre  => CE.Context_Ok (Cx),
        Post => (if Eq_Upto (Hs, Cx, J, 32) then Eq_Upto (Hs, Cx, J + 1, 0));

   -------------------------------------------------------------------
   --  Zero_Tail: assert_zero_padding
   -------------------------------------------------------------------

   function Zb_Upto
     (Zt : Zero_Recs; Nb : Bit8; Cx : CE.Context; N : Natural)
      return Boolean
   is (for all I in Block_Index =>
         (if I < N then
            Vleq_Ok (Zt.Bk (I).Q, Nb, Interfaces.Unsigned_64 (I),
                     Zt.Bk (I).Want, Cx)))
   with Global => null, Pre => CE.Context_Ok (Cx);

   function Pd_Upto (Zt : Zero_Recs; Cx : CE.Context; I, J : Natural)
     return Boolean
   is (for all I2 in Block_Index =>
         (for all J2 in Block_Byte =>
            (if I2 < I or else (I2 = I and then J2 < J) then
               Pad_Ok (Zt.Pd (I2, J2), Zt.Bk (I2).Want, I2, J2, Cx))))
   with Global => null, Pre => CE.Context_Ok (Cx);

   function Zb_Put (Zt : Zero_Recs; I : Block_Index; R : Pad_Bk_Rec)
     return Zero_Recs
   is ((Zt with delta Bk => (Zt.Bk with delta I => R)))
   with Global => null;

   function Pd_Put
     (Zt : Zero_Recs; I : Block_Index; J : Block_Byte; R : Pad_Rec)
      return Zero_Recs
   is ((Zt with delta Pd => Zt.Pd'Update ((I, J) => R)))
   with Global => null;

   procedure Lemma_Zt_Start (Zt : Zero_Recs; Nb : Bit8; Cx : CE.Context)
   with Global => null,
        Pre  => CE.Context_Ok (Cx),
        Post => Zb_Upto (Zt, Nb, Cx, 0) and then Pd_Upto (Zt, Cx, 0, 0);

   procedure Lemma_Zb_Put
     (Zt : Zero_Recs; Nb : Bit8; Cx : CE.Context; I : Block_Index;
      R  : Pad_Bk_Rec)
   with Global => null,
        Pre  => CE.Context_Ok (Cx),
        Post => (if Zb_Upto (Zt, Nb, Cx, I)
                   and then
                   Vleq_Ok (R.Q, Nb, Interfaces.Unsigned_64 (I), R.Want, Cx)
                 then Zb_Upto (Zb_Put (Zt, I, R), Nb, Cx, I + 1))
                and then
                (if Pd_Upto (Zt, Cx, I, 0)
                 then Pd_Upto (Zb_Put (Zt, I, R), Cx, I, 0));

   procedure Lemma_Pd_Put
     (Zt : Zero_Recs; Nb : Bit8; Cx : CE.Context; I : Block_Index;
      J  : Block_Byte; R : Pad_Rec)
   with Global => null,
        Pre  => CE.Context_Ok (Cx),
        Post => (if Pd_Upto (Zt, Cx, I, J)
                   and then Pad_Ok (R, Zt.Bk (I).Want, I, J, Cx)
                 then Pd_Upto (Pd_Put (Zt, I, J, R), Cx, I, J + 1))
                and then
                (if Zb_Upto (Zt, Nb, Cx, I + 1)
                 then Zb_Upto (Pd_Put (Zt, I, J, R), Nb, Cx, I + 1));

   procedure Lemma_Pd_Next
     (Zt : Zero_Recs; Cx : CE.Context; I : Block_Index)
   with Global => null,
        Pre  => CE.Context_Ok (Cx),
        Post => (if Pd_Upto (Zt, Cx, I, 64) then Pd_Upto (Zt, Cx, I + 1, 0));

   -------------------------------------------------------------------
   --  Length: find_len and extract_vind
   -------------------------------------------------------------------

   function Lb_Upto
     (Lg : Length_Recs; Nb : Bit8; Cx : CE.Context; N : Natural)
      return Boolean
   is (for all I in Block_Index =>
         (if I < N then
            Veq_Ok (Lg.Bk (I).Q, Nb, Interfaces.Unsigned_64 (I + 1),
                    Lg.Bk (I).Isblk, Cx)))
   with Global => null, Pre => CE.Context_Ok (Cx);

   function Ln_At
     (Lg : Length_Recs; I : Block_Index; J : Len_Bit; Cx : CE.Context)
      return Boolean
   is (Len_Ok (Lg.Ln (I, J), Lg.Bk (I).Isblk,
               (if I = 0 then CVG.Zero_Value else Lg.Ln (I - 1, J).S),
               I, J, Cx))
   with Global => null, Pre => CE.Context_Ok (Cx);

   function Ln_Upto (Lg : Length_Recs; Cx : CE.Context; I, J : Natural)
     return Boolean
   is (for all I2 in Block_Index =>
         (for all J2 in Len_Bit =>
            (if I2 < I or else (I2 = I and then J2 < J) then
               Ln_At (Lg, I2, J2, Cx))))
   with Global => null, Pre => CE.Context_Ok (Cx);

   function Vd_Upto (Lg : Length_Recs; Cx : CE.Context; J : Natural)
     return Boolean
   is (for all J2 in Len_Bit =>
         (if J2 < J and then (J2 < 3 or else J2 >= 15) then
            CVG.Same_Value (Lg.Vd (J2).X, Lg.Ln (Max_Blocks - 1, J2).S)
            and then CE.Done_Ok (Lg.Vd (J2).A, Lg.Vd (J2).X, Cx)))
   with Global => null, Pre => CE.Context_Ok (Cx);

   function Lb_Put (Lg : Length_Recs; I : Block_Index; R : Len_Bk_Rec)
     return Length_Recs
   is ((Lg with delta Bk => (Lg.Bk with delta I => R)))
   with Global => null;

   function Ln_Put
     (Lg : Length_Recs; I : Block_Index; J : Len_Bit; R : Len_Rec)
      return Length_Recs
   is ((Lg with delta Ln => Lg.Ln'Update ((I, J) => R)))
   with Global => null;

   function Vd_Put (Lg : Length_Recs; J : Len_Bit; R : Vind_Rec)
     return Length_Recs
   is ((Lg with delta Vd => (Lg.Vd with delta J => R)))
   with Global => null;

   procedure Lemma_Lg_Start (Lg : Length_Recs; Nb : Bit8; Cx : CE.Context)
   with Global => null,
        Pre  => CE.Context_Ok (Cx),
        Post => Lb_Upto (Lg, Nb, Cx, 0) and then Ln_Upto (Lg, Cx, 0, 0)
                and then Vd_Upto (Lg, Cx, 0);

   procedure Lemma_Lb_Put
     (Lg : Length_Recs; Nb : Bit8; Cx : CE.Context; I : Block_Index;
      R  : Len_Bk_Rec)
   with Global => null,
        Pre  => CE.Context_Ok (Cx),
        Post => (if Lb_Upto (Lg, Nb, Cx, I)
                   and then
                   Veq_Ok (R.Q, Nb, Interfaces.Unsigned_64 (I + 1), R.Isblk,
                           Cx)
                 then Lb_Upto (Lb_Put (Lg, I, R), Nb, Cx, I + 1))
                and then
                (if Ln_Upto (Lg, Cx, I, 0)
                 then Ln_Upto (Lb_Put (Lg, I, R), Cx, I, 0));

   procedure Lemma_Ln_Put
     (Lg : Length_Recs; Nb : Bit8; Cx : CE.Context; I : Block_Index;
      J  : Len_Bit; R : Len_Rec)
   with Global => null,
        Pre  => CE.Context_Ok (Cx),
        Post => (if Ln_Upto (Lg, Cx, I, J)
                   and then
                   Len_Ok (R, Lg.Bk (I).Isblk,
                           (if I = 0 then CVG.Zero_Value
                            else Lg.Ln (I - 1, J).S),
                           I, J, Cx)
                 then Ln_Upto (Ln_Put (Lg, I, J, R), Cx, I, J + 1))
                and then
                (if Lb_Upto (Lg, Nb, Cx, I + 1)
                 then Lb_Upto (Ln_Put (Lg, I, J, R), Nb, Cx, I + 1));

   procedure Lemma_Ln_Next
     (Lg : Length_Recs; Cx : CE.Context; I : Block_Index)
   with Global => null,
        Pre  => CE.Context_Ok (Cx),
        Post => (if Ln_Upto (Lg, Cx, I, 64) then Ln_Upto (Lg, Cx, I + 1, 0));

   --  Bit J of the length: asserted zero (R), or not asserted.
   procedure Lemma_Vd_Put
     (Lg : Length_Recs; Nb : Bit8; Cx : CE.Context; J : Len_Bit;
      R  : Vind_Rec)
   with Global => null,
        Pre  => CE.Context_Ok (Cx),
        Post => (if Vd_Upto (Lg, Cx, J)
                   and then (J < 3 or else J >= 15)
                   and then
                   CVG.Same_Value (R.X, Lg.Ln (Max_Blocks - 1, J).S)
                   and then CE.Done_Ok (R.A, R.X, Cx)
                 then Vd_Upto (Vd_Put (Lg, J, R), Cx, J + 1))
                and then
                (if Vd_Upto (Lg, Cx, J) and then J in 3 .. 14
                 then Vd_Upto (Lg, Cx, J + 1))
                and then
                (if Lb_Upto (Lg, Nb, Cx, Max_Blocks)
                   and then Ln_Upto (Lg, Cx, Max_Blocks, 0)
                 then Lb_Upto (Vd_Put (Lg, J, R), Nb, Cx, Max_Blocks)
                      and then
                      Ln_Upto (Vd_Put (Lg, J, R), Cx, Max_Blocks, 0));

   -------------------------------------------------------------------
   --  The records complete
   -------------------------------------------------------------------

   --  The records of the end of the run put into the records of the
   --  blocks give Run_Shape.
   procedure Lemma_Ends_Put
     (Sh : Shape_State; Nb : Bit8; Hs : Hash_Recs; Zt : Zero_Recs;
      Lg : Length_Recs; Cx : CE.Context)
   with Global => null,
        Pre  => CE.Context_Ok (Cx),
        Post => (if Shape_Bits (Sh, Cx) and then Shape_G1 (Sh, Cx)
                   and then Shape_Words (Sh, Cx)
                   and then Shape_Sched (Sh, Cx)
                   and then Shape_Rounds (Sh, Cx)
                   and then Shape_Final (Sh, Cx)
                   and then Nb_Ok (Nb)
                   and then Sb_Upto (Hs, Nb, Cx, Max_Blocks)
                   and then Sl_Upto (Hs, Cx, Max_Blocks, 0)
                   and then Pl_Upto (Hs, Cx, 64)
                   and then Eq_Upto (Hs, Cx, 8, 0)
                   and then Zb_Upto (Zt, Nb, Cx, Max_Blocks)
                   and then Pd_Upto (Zt, Cx, Max_Blocks, 0)
                   and then Lb_Upto (Lg, Nb, Cx, Max_Blocks)
                   and then Ln_Upto (Lg, Cx, Max_Blocks, 0)
                   and then Vd_Upto (Lg, Cx, 64)
                 then
                   Run_Shape
                     ((Sh with delta Nb => Nb, Hs => Hs, Zt => Zt,
                                     Lg => Lg),
                      Cx));

end Catalogue_Hash.Steps;
