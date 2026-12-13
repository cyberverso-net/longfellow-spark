pragma SPARK_Mode (On);

package body Catalogue_Hash.Steps is

   -------------------------------------------------------------------
   --  One record kept by an update
   -------------------------------------------------------------------

   --  Each lemma below states, for one element, that an update of
   --  another record leaves it as it was. The lemmas of the steps apply
   --  them element by element, so that no prover sees the quantifiers of
   --  Sl_Upto or Ln_Upto over the updated arrays at once.

   procedure Frame_Sb
     (Hs : Hash_Recs; Bk : Block_Index; R : Sel_Bk_Rec; B2 : Block_Index;
      P2 : Sel_Index; Cx : CE.Context)
   with Global => null,
        Pre  => CE.Context_Ok (Cx) and then B2 < Bk
                and then Sel_At (Hs, B2, P2, Cx),
        Post => Sel_At (Sb_Put (Hs, Bk, R), B2, P2, Cx);

   procedure Frame_Sb
     (Hs : Hash_Recs; Bk : Block_Index; R : Sel_Bk_Rec; B2 : Block_Index;
      P2 : Sel_Index; Cx : CE.Context)
   is null;

   procedure Frame_Sl
     (Hs : Hash_Recs; Bk : Block_Index; P : Sel_Index; R : Sel_Rec;
      B2 : Block_Index; P2 : Sel_Index; Cx : CE.Context)
   with Global => null,
        Pre  => CE.Context_Ok (Cx)
                and then (B2 < Bk or else (B2 = Bk and then P2 < P))
                and then Sel_At (Hs, B2, P2, Cx),
        Post => Sel_At (Sl_Put (Hs, Bk, P, R), B2, P2, Cx);

   procedure Frame_Sl
     (Hs : Hash_Recs; Bk : Block_Index; P : Sel_Index; R : Sel_Rec;
      B2 : Block_Index; P2 : Sel_Index; Cx : CE.Context)
   is null;

   --  The element added by Sl_Put.
   procedure New_Sl
     (Hs : Hash_Recs; Bk : Block_Index; P : Sel_Index; R : Sel_Rec;
      Cx : CE.Context)
   with Global => null,
        Pre  => CE.Context_Ok (Cx)
                and then
                Sel_Ok (R, Hs.Bk (Bk).Bt,
                        (if Bk = 0 then CVG.Zero_Value
                         else Hs.Sl (Bk - 1, P).S),
                        Bk, P, Cx),
        Post => Sel_At (Sl_Put (Hs, Bk, P, R), Bk, P, Cx);

   procedure New_Sl
     (Hs : Hash_Recs; Bk : Block_Index; P : Sel_Index; R : Sel_Rec;
      Cx : CE.Context)
   is null;

   procedure Frame_Pl
     (Hs : Hash_Recs; P : Sel_Index; R : Sel_Pluck; B2 : Block_Index;
      P2 : Sel_Index; Cx : CE.Context)
   with Global => null,
        Pre  => CE.Context_Ok (Cx) and then Sel_At (Hs, B2, P2, Cx),
        Post => Sel_At (Pl_Put (Hs, P, R), B2, P2, Cx);

   procedure Frame_Pl
     (Hs : Hash_Recs; P : Sel_Index; R : Sel_Pluck; B2 : Block_Index;
      P2 : Sel_Index; Cx : CE.Context)
   is null;

   procedure Frame_Eq
     (Hs : Hash_Recs; J : State_Word; Q : Gadgets.Bit_Index; R : E_Eq_Rec;
      B2 : Block_Index; P2 : Sel_Index; Cx : CE.Context)
   with Global => null,
        Pre  => CE.Context_Ok (Cx) and then Sel_At (Hs, B2, P2, Cx),
        Post => Sel_At (Eq_Put (Hs, J, Q, R), B2, P2, Cx);

   procedure Frame_Eq
     (Hs : Hash_Recs; J : State_Word; Q : Gadgets.Bit_Index; R : E_Eq_Rec;
      B2 : Block_Index; P2 : Sel_Index; Cx : CE.Context)
   is null;

   procedure Frame_Lb
     (Lg : Length_Recs; I : Block_Index; R : Len_Bk_Rec; I2 : Block_Index;
      J2 : Len_Bit; Cx : CE.Context)
   with Global => null,
        Pre  => CE.Context_Ok (Cx) and then I2 < I
                and then Ln_At (Lg, I2, J2, Cx),
        Post => Ln_At (Lb_Put (Lg, I, R), I2, J2, Cx);

   procedure Frame_Lb
     (Lg : Length_Recs; I : Block_Index; R : Len_Bk_Rec; I2 : Block_Index;
      J2 : Len_Bit; Cx : CE.Context)
   is null;

   procedure Frame_Ln
     (Lg : Length_Recs; I : Block_Index; J : Len_Bit; R : Len_Rec;
      I2 : Block_Index; J2 : Len_Bit; Cx : CE.Context)
   with Global => null,
        Pre  => CE.Context_Ok (Cx)
                and then (I2 < I or else (I2 = I and then J2 < J))
                and then Ln_At (Lg, I2, J2, Cx),
        Post => Ln_At (Ln_Put (Lg, I, J, R), I2, J2, Cx);

   procedure Frame_Ln
     (Lg : Length_Recs; I : Block_Index; J : Len_Bit; R : Len_Rec;
      I2 : Block_Index; J2 : Len_Bit; Cx : CE.Context)
   is null;

   --  The element added by Ln_Put.
   procedure New_Ln
     (Lg : Length_Recs; I : Block_Index; J : Len_Bit; R : Len_Rec;
      Cx : CE.Context)
   with Global => null,
        Pre  => CE.Context_Ok (Cx)
                and then
                Len_Ok (R, Lg.Bk (I).Isblk,
                        (if I = 0 then CVG.Zero_Value
                         else Lg.Ln (I - 1, J).S),
                        I, J, Cx),
        Post => Ln_At (Ln_Put (Lg, I, J, R), I, J, Cx);

   procedure New_Ln
     (Lg : Length_Recs; I : Block_Index; J : Len_Bit; R : Len_Rec;
      Cx : CE.Context)
   is null;

   procedure Frame_Vd
     (Lg : Length_Recs; J : Len_Bit; R : Vind_Rec; I2 : Block_Index;
      J2 : Len_Bit; Cx : CE.Context)
   with Global => null,
        Pre  => CE.Context_Ok (Cx) and then Ln_At (Lg, I2, J2, Cx),
        Post => Ln_At (Vd_Put (Lg, J, R), I2, J2, Cx);

   procedure Frame_Vd
     (Lg : Length_Recs; J : Len_Bit; R : Vind_Rec; I2 : Block_Index;
      J2 : Len_Bit; Cx : CE.Context)
   is null;

   --  One sum of the chain, and one bit of the length, from Sel_At and
   --  Ln_At, apart from the lemmas below, which hide Sel_Ok and Len_Ok.
   procedure Sel_Of_At
     (Hs : Hash_Recs; Bk : Block_Index; P : Sel_Index; Cx : CE.Context)
   with Global => null,
        Pre  => CE.Context_Ok (Cx) and then Sel_At (Hs, Bk, P, Cx),
        Post => Sel_Ok (Hs.Sl (Bk, P), Hs.Bk (Bk).Bt,
                        (if Bk = 0 then CVG.Zero_Value
                         else Hs.Sl (Bk - 1, P).S),
                        Bk, P, Cx);

   procedure Sel_Of_At
     (Hs : Hash_Recs; Bk : Block_Index; P : Sel_Index; Cx : CE.Context)
   is null;

   procedure Len_Of_At
     (Lg : Length_Recs; I : Block_Index; J : Len_Bit; Cx : CE.Context)
   with Global => null,
        Pre  => CE.Context_Ok (Cx) and then Ln_At (Lg, I, J, Cx),
        Post => Len_Ok (Lg.Ln (I, J), Lg.Bk (I).Isblk,
                        (if I = 0 then CVG.Zero_Value
                         else Lg.Ln (I - 1, J).S),
                        I, J, Cx);

   procedure Len_Of_At
     (Lg : Length_Recs; I : Block_Index; J : Len_Bit; Cx : CE.Context)
   is null;

   --  Shape_Chain, Shape_Zero and Shape_Length of a shape whose records
   --  of the end are complete. Each takes the shape as one value, so
   --  that its provers see only its own records.
   procedure Lemma_Chain_Put (S2 : Shape_State; Cx : CE.Context)
   with Global => null,
        Pre  => CE.Context_Ok (Cx) and then Nb_Ok (S2.Nb)
                and then Sb_Upto (S2.Hs, S2.Nb, Cx, Max_Blocks)
                and then Sl_Upto (S2.Hs, Cx, Max_Blocks, 0)
                and then Pl_Upto (S2.Hs, Cx, 64)
                and then Eq_Upto (S2.Hs, Cx, 8, 0),
        Post => Shape_Chain (S2, Cx);

   procedure Lemma_Chain_Put (S2 : Shape_State; Cx : CE.Context) is
      --  The records' predicates are compared as they are named.
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Sel_Bk_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Sel_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Sel_Pluck_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", E_Eq_Ok);
   begin
      pragma Assert
        (for all Bk in Block_Index =>
           Sel_Bk_Ok (S2.Hs.Bk (Bk), S2.Nb, Bk, Cx));
      pragma Assert
        (for all Bk in Block_Index =>
           (for all P in Sel_Index => Sel_At (S2.Hs, Bk, P, Cx)));
      for Bk in Block_Index loop
         for P in Sel_Index loop
            Sel_Of_At (S2.Hs, Bk, P, Cx);
            pragma Loop_Invariant
              (for all P3 in 0 .. P =>
                 Sel_Ok (S2.Hs.Sl (Bk, P3), S2.Hs.Bk (Bk).Bt,
                         (if Bk = 0 then CVG.Zero_Value
                          else S2.Hs.Sl (Bk - 1, P3).S),
                         Bk, P3, Cx));
         end loop;
         pragma Loop_Invariant
           (for all B3 in 0 .. Bk =>
              (for all P3 in Sel_Index =>
                 Sel_Ok (S2.Hs.Sl (B3, P3), S2.Hs.Bk (B3).Bt,
                         (if B3 = 0 then CVG.Zero_Value
                          else S2.Hs.Sl (B3 - 1, P3).S),
                         B3, P3, Cx)));
      end loop;
   end Lemma_Chain_Put;

   procedure Lemma_Zero_Put (S2 : Shape_State; Cx : CE.Context)
   with Global => null,
        Pre  => CE.Context_Ok (Cx) and then Nb_Ok (S2.Nb)
                and then Zb_Upto (S2.Zt, S2.Nb, Cx, Max_Blocks)
                and then Pd_Upto (S2.Zt, Cx, Max_Blocks, 0),
        Post => Shape_Zero (S2, Cx);

   procedure Lemma_Zero_Put (S2 : Shape_State; Cx : CE.Context) is null;

   procedure Lemma_Length_Put (S2 : Shape_State; Cx : CE.Context)
   with Global => null,
        Pre  => CE.Context_Ok (Cx) and then Nb_Ok (S2.Nb)
                and then Lb_Upto (S2.Lg, S2.Nb, Cx, Max_Blocks)
                and then Ln_Upto (S2.Lg, Cx, Max_Blocks, 0)
                and then Vd_Upto (S2.Lg, Cx, 64),
        Post => Shape_Length (S2, Cx);

   procedure Lemma_Length_Put (S2 : Shape_State; Cx : CE.Context) is
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Veq_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Len_Ok);
   begin
      pragma Assert
        (for all I in Block_Index =>
           (for all J in Len_Bit => Ln_At (S2.Lg, I, J, Cx)));
      for I in Block_Index loop
         for J in Len_Bit loop
            Len_Of_At (S2.Lg, I, J, Cx);
            pragma Loop_Invariant
              (for all J3 in 0 .. J =>
                 Len_Ok (S2.Lg.Ln (I, J3), S2.Lg.Bk (I).Isblk,
                         (if I = 0 then CVG.Zero_Value
                          else S2.Lg.Ln (I - 1, J3).S),
                         I, J3, Cx));
         end loop;
         pragma Loop_Invariant
           (for all I3 in 0 .. I =>
              (for all J3 in Len_Bit =>
                 Len_Ok (S2.Lg.Ln (I3, J3), S2.Lg.Bk (I3).Isblk,
                         (if I3 = 0 then CVG.Zero_Value
                          else S2.Lg.Ln (I3 - 1, J3).S),
                         I3, J3, Cx)));
      end loop;
   end Lemma_Length_Put;

   --------------------
   -- Lemma_Hs_Start --
   --------------------

   procedure Lemma_Hs_Start (Hs : Hash_Recs; Nb : Bit8; Cx : CE.Context)
   is null;

   ------------------
   -- Lemma_Sb_Put --
   ------------------

   procedure Lemma_Sb_Put
     (Hs : Hash_Recs; Nb : Bit8; Cx : CE.Context; Bk : Block_Index;
      R : Sel_Bk_Rec)
   is
   begin
      if Sl_Upto (Hs, Cx, Bk, 0) then
         for B2 in Block_Index loop
            for P2 in Sel_Index loop
               if B2 < Bk then
                  Frame_Sb (Hs, Bk, R, B2, P2, Cx);
               end if;
               pragma Loop_Invariant
                 (for all P3 in 0 .. P2 =>
                    (if B2 < Bk then
                       Sel_At (Sb_Put (Hs, Bk, R), B2, P3, Cx)));
            end loop;
            pragma Loop_Invariant
              (for all B3 in 0 .. B2 =>
                 (for all P3 in Sel_Index =>
                    (if B3 < Bk then
                       Sel_At (Sb_Put (Hs, Bk, R), B3, P3, Cx))));
         end loop;
      end if;
   end Lemma_Sb_Put;

   ------------------
   -- Lemma_Sl_Put --
   ------------------

   procedure Lemma_Sl_Put
     (Hs : Hash_Recs; Nb : Bit8; Cx : CE.Context; Bk : Block_Index;
      P : Sel_Index; R : Sel_Rec)
   is
   begin
      if Sl_Upto (Hs, Cx, Bk, P)
        and then
        Sel_Ok (R, Hs.Bk (Bk).Bt,
                (if Bk = 0 then CVG.Zero_Value else Hs.Sl (Bk - 1, P).S),
                Bk, P, Cx)
      then
         New_Sl (Hs, Bk, P, R, Cx);
         for B2 in Block_Index loop
            for P2 in Sel_Index loop
               if B2 < Bk or else (B2 = Bk and then P2 < P) then
                  Frame_Sl (Hs, Bk, P, R, B2, P2, Cx);
               end if;
               pragma Loop_Invariant
                 (for all P3 in 0 .. P2 =>
                    (if B2 < Bk or else (B2 = Bk and then P3 <= P) then
                       Sel_At (Sl_Put (Hs, Bk, P, R), B2, P3, Cx)));
            end loop;
            pragma Loop_Invariant
              (for all B3 in 0 .. B2 =>
                 (for all P3 in Sel_Index =>
                    (if B3 < Bk or else (B3 = Bk and then P3 <= P) then
                       Sel_At (Sl_Put (Hs, Bk, P, R), B3, P3, Cx))));
         end loop;
      end if;
   end Lemma_Sl_Put;

   -------------------
   -- Lemma_Sl_Next --
   -------------------

   procedure Lemma_Sl_Next
     (Hs : Hash_Recs; Cx : CE.Context; Bk : Block_Index)
   is null;

   ------------------
   -- Lemma_Pl_Put --
   ------------------

   procedure Lemma_Pl_Put
     (Hs : Hash_Recs; Nb : Bit8; Cx : CE.Context; P : Sel_Index;
      J : State_Word; R : Sel_Pluck)
   is
   begin
      if Sl_Upto (Hs, Cx, Max_Blocks, 0) then
         for B2 in Block_Index loop
            for P2 in Sel_Index loop
               Frame_Pl (Hs, P, R, B2, P2, Cx);
               pragma Loop_Invariant
                 (for all P3 in 0 .. P2 =>
                    Sel_At (Pl_Put (Hs, P, R), B2, P3, Cx));
            end loop;
            pragma Loop_Invariant
              (for all B3 in 0 .. B2 =>
                 (for all P3 in Sel_Index =>
                    Sel_At (Pl_Put (Hs, P, R), B3, P3, Cx)));
         end loop;
      end if;
   end Lemma_Pl_Put;

   ------------------
   -- Lemma_Eq_Put --
   ------------------

   procedure Lemma_Eq_Put
     (Hs : Hash_Recs; Nb : Bit8; Cx : CE.Context; J : State_Word;
      Q : Gadgets.Bit_Index; R : E_Eq_Rec)
   is
   begin
      if Sl_Upto (Hs, Cx, Max_Blocks, 0) then
         for B2 in Block_Index loop
            for P2 in Sel_Index loop
               Frame_Eq (Hs, J, Q, R, B2, P2, Cx);
               pragma Loop_Invariant
                 (for all P3 in 0 .. P2 =>
                    Sel_At (Eq_Put (Hs, J, Q, R), B2, P3, Cx));
            end loop;
            pragma Loop_Invariant
              (for all B3 in 0 .. B2 =>
                 (for all P3 in Sel_Index =>
                    Sel_At (Eq_Put (Hs, J, Q, R), B3, P3, Cx)));
         end loop;
      end if;
   end Lemma_Eq_Put;

   -------------------
   -- Lemma_Eq_Next --
   -------------------

   procedure Lemma_Eq_Next
     (Hs : Hash_Recs; Cx : CE.Context; J : State_Word)
   is null;

   --------------------
   -- Lemma_Zt_Start --
   --------------------

   procedure Lemma_Zt_Start (Zt : Zero_Recs; Nb : Bit8; Cx : CE.Context)
   is null;

   ------------------
   -- Lemma_Zb_Put --
   ------------------

   procedure Lemma_Zb_Put
     (Zt : Zero_Recs; Nb : Bit8; Cx : CE.Context; I : Block_Index;
      R : Pad_Bk_Rec)
   is null;

   ------------------
   -- Lemma_Pd_Put --
   ------------------

   procedure Lemma_Pd_Put
     (Zt : Zero_Recs; Nb : Bit8; Cx : CE.Context; I : Block_Index;
      J : Block_Byte; R : Pad_Rec)
   is null;

   -------------------
   -- Lemma_Pd_Next --
   -------------------

   procedure Lemma_Pd_Next
     (Zt : Zero_Recs; Cx : CE.Context; I : Block_Index)
   is null;

   --------------------
   -- Lemma_Lg_Start --
   --------------------

   procedure Lemma_Lg_Start (Lg : Length_Recs; Nb : Bit8; Cx : CE.Context)
   is null;

   ------------------
   -- Lemma_Lb_Put --
   ------------------

   procedure Lemma_Lb_Put
     (Lg : Length_Recs; Nb : Bit8; Cx : CE.Context; I : Block_Index;
      R : Len_Bk_Rec)
   is
   begin
      if Ln_Upto (Lg, Cx, I, 0) then
         for I2 in Block_Index loop
            for J2 in Len_Bit loop
               if I2 < I then
                  Frame_Lb (Lg, I, R, I2, J2, Cx);
               end if;
               pragma Loop_Invariant
                 (for all J3 in 0 .. J2 =>
                    (if I2 < I then Ln_At (Lb_Put (Lg, I, R), I2, J3, Cx)));
            end loop;
            pragma Loop_Invariant
              (for all I3 in 0 .. I2 =>
                 (for all J3 in Len_Bit =>
                    (if I3 < I then
                       Ln_At (Lb_Put (Lg, I, R), I3, J3, Cx))));
         end loop;
      end if;
   end Lemma_Lb_Put;

   ------------------
   -- Lemma_Ln_Put --
   ------------------

   procedure Lemma_Ln_Put
     (Lg : Length_Recs; Nb : Bit8; Cx : CE.Context; I : Block_Index;
      J : Len_Bit; R : Len_Rec)
   is
   begin
      if Ln_Upto (Lg, Cx, I, J)
        and then
        Len_Ok (R, Lg.Bk (I).Isblk,
                (if I = 0 then CVG.Zero_Value else Lg.Ln (I - 1, J).S),
                I, J, Cx)
      then
         New_Ln (Lg, I, J, R, Cx);
         for I2 in Block_Index loop
            for J2 in Len_Bit loop
               if I2 < I or else (I2 = I and then J2 < J) then
                  Frame_Ln (Lg, I, J, R, I2, J2, Cx);
               end if;
               pragma Loop_Invariant
                 (for all J3 in 0 .. J2 =>
                    (if I2 < I or else (I2 = I and then J3 <= J) then
                       Ln_At (Ln_Put (Lg, I, J, R), I2, J3, Cx)));
            end loop;
            pragma Loop_Invariant
              (for all I3 in 0 .. I2 =>
                 (for all J3 in Len_Bit =>
                    (if I3 < I or else (I3 = I and then J3 <= J) then
                       Ln_At (Ln_Put (Lg, I, J, R), I3, J3, Cx))));
         end loop;
      end if;
   end Lemma_Ln_Put;

   -------------------
   -- Lemma_Ln_Next --
   -------------------

   procedure Lemma_Ln_Next
     (Lg : Length_Recs; Cx : CE.Context; I : Block_Index)
   is null;

   ------------------
   -- Lemma_Vd_Put --
   ------------------

   procedure Lemma_Vd_Put
     (Lg : Length_Recs; Nb : Bit8; Cx : CE.Context; J : Len_Bit; R : Vind_Rec)
   is
   begin
      if Ln_Upto (Lg, Cx, Max_Blocks, 0) then
         for I2 in Block_Index loop
            for J2 in Len_Bit loop
               Frame_Vd (Lg, J, R, I2, J2, Cx);
               pragma Loop_Invariant
                 (for all J3 in 0 .. J2 =>
                    Ln_At (Vd_Put (Lg, J, R), I2, J3, Cx));
            end loop;
            pragma Loop_Invariant
              (for all I3 in 0 .. I2 =>
                 (for all J3 in Len_Bit =>
                    Ln_At (Vd_Put (Lg, J, R), I3, J3, Cx)));
         end loop;
      end if;
   end Lemma_Vd_Put;

   --------------------
   -- Lemma_Ends_Put --
   --------------------

   procedure Lemma_Ends_Put
     (Sh : Shape_State; Nb : Bit8; Hs : Hash_Recs; Zt : Zero_Recs;
      Lg : Length_Recs; Cx : CE.Context)
   is
   begin
      if Nb_Ok (Nb)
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
         Lemma_Chain_Put
           ((Sh with delta Nb => Nb, Hs => Hs, Zt => Zt, Lg => Lg), Cx);
         Lemma_Zero_Put
           ((Sh with delta Nb => Nb, Hs => Hs, Zt => Zt, Lg => Lg), Cx);
         Lemma_Length_Put
           ((Sh with delta Nb => Nb, Hs => Hs, Zt => Zt, Lg => Lg), Cx);
      end if;
   end Lemma_Ends_Put;

end Catalogue_Hash.Steps;
