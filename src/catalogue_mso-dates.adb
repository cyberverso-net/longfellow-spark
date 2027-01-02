pragma SPARK_Mode (On);

with Field_GF2_128.Laws;
with GF2_128;
with Catalogue_Mso.Clauses;

package body Catalogue_Mso.Dates is

   use type GF2_128.Element;

   --  No bit of 0 is set.
   procedure Lemma_Bit_Zero (T : Natural)
   with Global => null,
        Post => not CH.Bit_Set (0, T);

   procedure Lemma_Bit_Zero (T : Natural) is null;

   function SR (Value : U64; Amount : Natural) return U64
     renames Interfaces.Shift_Right;

   ------------------
   -- Lemma_Groups --
   ------------------

   procedure Lemma_Groups (N : U64) is
      G3 : constant U64 := SR (N, 9);
      G2 : constant U64 := SR (N, 6) and 7;
      G1 : constant U64 := SR (N, 3) and 7;
      G0 : constant U64 := N and 7;
   begin
      pragma Assert (G3 < 8);
      pragma Assert (N = 512 * G3 + 64 * G2 + 8 * G1 + G0);
      pragma Assert (CH.Bit_Set (G3, 0) = CH.Bit_Set (N, 9));
      pragma Assert (CH.Bit_Set (G3, 1) = CH.Bit_Set (N, 10));
      pragma Assert (CH.Bit_Set (G3, 2) = CH.Bit_Set (N, 11));
      pragma Assert (CH.Bit_Set (G2, 0) = CH.Bit_Set (N, 6));
      pragma Assert (CH.Bit_Set (G2, 1) = CH.Bit_Set (N, 7));
      pragma Assert (CH.Bit_Set (G2, 2) = CH.Bit_Set (N, 8));
      pragma Assert (CH.Bit_Set (G1, 0) = CH.Bit_Set (N, 3));
      pragma Assert (CH.Bit_Set (G1, 1) = CH.Bit_Set (N, 4));
      pragma Assert (CH.Bit_Set (G1, 2) = CH.Bit_Set (N, 5));
      pragma Assert (CH.Bit_Set (G0, 0) = CH.Bit_Set (N, 0));
      pragma Assert (CH.Bit_Set (G0, 1) = CH.Bit_Set (N, 1));
      pragma Assert (CH.Bit_Set (G0, 2) = CH.Bit_Set (N, 2));
      SC.Lemma_Value3
        (Natural (G3), CH.Bit_Set (N, 9), CH.Bit_Set (N, 10),
         CH.Bit_Set (N, 11));
      SC.Lemma_Value3
        (Natural (G2), CH.Bit_Set (N, 6), CH.Bit_Set (N, 7),
         CH.Bit_Set (N, 8));
      SC.Lemma_Value3
        (Natural (G1), CH.Bit_Set (N, 3), CH.Bit_Set (N, 4),
         CH.Bit_Set (N, 5));
      SC.Lemma_Value3
        (Natural (G0), CH.Bit_Set (N, 0), CH.Bit_Set (N, 1),
         CH.Bit_Set (N, 2));
   end Lemma_Groups;

   ------------------------
   -- Lemma_Amount_Index --
   ------------------------

   procedure Lemma_Amount_Index
     (Am : CH.Bit_Vector; R : Index_Rec; Pos : Natural;
      Hs : CH.Shape_State; Cx : CE.Context; V, X, W : SA.Element_Array)
   is
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", CH.Bit_Set);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Index_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Wlt_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", CE.Place_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", CH.A1_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", CH.Not_Ok);
      Idx : constant U64 := U64 (MH.Index_At (W, Pos));
   begin
      Clauses.Lemma_Index_Bits (R, Pos, Hs, Cx, V, W);
      Lemma_Index_Vars (R, Pos, Hs, Cx);
      pragma Assert
        (for all J in Ix_Bit =>
           CH.Is_B (CVG.EvalV (R.Ix (J), V))
           and then CH.B_Of (CVG.EvalV (R.Ix (J), V))
                    = CH.Bit_Set (Idx, J));
      for J in Ix_Bit loop
         CVG.Lemma_EvalV_Cong
           (Am (J), CVG.Var (CH.Public_Count + Pos + J), V);
         CVG.Lemma_EvalV_Cong
           (R.Ix (J), CVG.Var (CH.Public_Count + Pos + J), V);
         pragma Assert
           (CVG.EvalV (Am (J), V) = CVG.EvalV (R.Ix (J), V));
         pragma Loop_Invariant
           (for all J2 in 0 .. J =>
              CH.Is_B (CVG.EvalV (Am (J2), V))
              and then CH.B_Of (CVG.EvalV (Am (J2), V))
                       = CH.Bit_Set (Idx, J2));
      end loop;
      Lemma_Groups (Idx);
      pragma Assert (Natural (Idx) = MH.Index_At (W, Pos));
      pragma Assert (Shs.Amount_At (Am, V) = Natural (Idx));
   end Lemma_Amount_Index;

   --------------------
   -- Lemma_Mso_Bits --
   --------------------

   procedure Lemma_Mso_Bits (V, X, W : SA.Element_Array; Cx : CE.Context)
   is
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", CVG.EvalV);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", CH.Bit_Set);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", MH.Decode_Private);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Shs.In_Bit);

      --  One byte of the MSO.
      procedure Lemma_Mso_Byte (Y : Natural)
      with Pre  => Env_Ok (Cx, V, X, W) and then Y < Mso_Count,
           Post => (for all T in Byte_Bit =>
                      CH.Is_B
                        (CVG.EvalV (CVG.Var (Mso_First + 8 * Y + T), V))
                      and then
                      Shs.In_Bit (Mso_Count, Mso_First, Y, T, V)
                      = CH.Bit_Set
                          (U64 (MH.Decode_Private (W).Message (7 + Y)), T));

      procedure Lemma_Mso_Byte (Y : Natural) is
         pragma Annotate
           (GNATprove, Hide_Info, "Expression_Function_Body", CVG.EvalV);
         pragma Annotate
           (GNATprove, Hide_Info, "Expression_Function_Body", CH.Bit_Set);
      begin
         pragma Assert (C.W_At_V (W, V));
         pragma Assert (MH.Bits_In (W, MH.W_Message, 8 * MH.Message_Bytes));
         pragma Assert
           (MH.Preimage_Byte (MH.Decode_Private (W), 25 + Y)
            = MH.Decode_Private (W).Message (7 + Y));
         for T in Byte_Bit loop
            C.Lemma_Byte_Val_At (25 + Y, T, V, W);
            pragma Assert
              (CH.Is_B (CVG.EvalV (CVG.Var (Mso_First + 8 * Y + T), V))
               and then
               CH.B_Of (CVG.EvalV (CVG.Var (Mso_First + 8 * Y + T), V))
               = CH.Bit_Set
                   (U64 (MH.Decode_Private (W).Message (7 + Y)), T));
            pragma Loop_Invariant
              (for all T2 in 0 .. T =>
                 CH.Is_B
                   (CVG.EvalV (CVG.Var (Mso_First + 8 * Y + T2), V))
                 and then
                 Shs.In_Bit (Mso_Count, Mso_First, Y, T2, V)
                 = CH.Bit_Set
                     (U64 (MH.Decode_Private (W).Message (7 + Y)), T2));
         end loop;
      end Lemma_Mso_Byte;

   begin
      for Y in 0 .. Mso_Count - 1 loop
         Lemma_Mso_Byte (Y);
         pragma Loop_Invariant
           (for all Y2 in 0 .. Y =>
              (for all T2 in Byte_Bit =>
                 CH.Is_B
                   (CVG.EvalV (CVG.Var (Mso_First + 8 * Y2 + T2), V))
                 and then
                 Shs.In_Bit (Mso_Count, Mso_First, Y2, T2, V)
                 = CH.Bit_Set
                     (U64 (MH.Decode_Private (W).Message (7 + Y2)), T2)));
      end loop;
      pragma Assert (Shs.In_Bits (Mso_Count, Mso_First, V));
   end Lemma_Mso_Bits;

   --------------------
   -- Lemma_Bytes_At --
   --------------------

   procedure Lemma_Bytes_At
     (Ar : Ab_Recs; Tb : Sh_Table; From : Natural; Want : Byte_List;
      Cx : CE.Context; V : SA.Element_Array)
   is
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", CH.AEq_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", CVG.EvalV);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", CE.Place_Ok);

      --  One byte of the pattern.
      procedure Lemma_Byte (I : Natural)
      with Pre  => CE.Context_Ok (Cx) and then Want'First = 0
                   and then Want'Last in 0 .. 63
                   and then From <= Sh_Row'Last - Want'Last
                   and then Bytes_Ok (Ar, Tb, From, Want, Cx)
                   and then CH.Facts_At (Cx, V) and then CVG.Model_Fits
                   and then I <= Want'Last,
           Post => (for all T in Byte_Bit =>
                      CH.Is_B (CVG.EvalV (Tb (From + I) (T), V))
                      and then CH.B_Of (CVG.EvalV (Tb (From + I) (T), V))
                               = CH.Bit_Set (U64 (Want (I)), T));

      procedure Lemma_Byte (I : Natural) is
         pragma Annotate
           (GNATprove, Hide_Info, "Expression_Function_Body", CVG.EvalV);
         pragma Annotate
           (GNATprove, Hide_Info, "Expression_Function_Body", CH.AEq_Ok);
         pragma Annotate
           (GNATprove, Hide_Info, "Expression_Function_Body", CE.Place_Ok);
      begin
         Field_GF2_128.Laws.Lemma_Not_Same (SA.Zero, SA.One);
         pragma Assert (CVG.Is_Const (CVG.Const (SA.One)));
         pragma Assert (CVG.Const_Of (CVG.Const (SA.One)) = SA.One);
         CVG.Lemma_Const_Value (CVG.Const (SA.One), V);
         pragma Assert (CVG.Const (SA.Zero) = CVG.Zero_Value);
         CVG.Lemma_Const_Value (CVG.Zero_Value, V);
         for T in Byte_Bit loop
            CH.Lemma_AEq_At
              (Ar (I, T), Tb (From + I) (T), Pat_Bit (Want (I), T), Cx, V);
            if CH.Bit_Set (U64 (Want (I)), T) then
               pragma Assert
                 (SA.Same (CVG.EvalV (Pat_Bit (Want (I), T), V), SA.One));
            else
               pragma Assert
                 (SA.Same (CVG.EvalV (Pat_Bit (Want (I), T), V), SA.Zero));
            end if;
            pragma Loop_Invariant
              (for all T2 in 0 .. T =>
                 CH.Is_B (CVG.EvalV (Tb (From + I) (T2), V))
                 and then CH.B_Of (CVG.EvalV (Tb (From + I) (T2), V))
                          = CH.Bit_Set (U64 (Want (I)), T2));
         end loop;
      end Lemma_Byte;

   begin
      for I in 0 .. Want'Last loop
         Lemma_Byte (I);
         pragma Loop_Invariant
           (for all I2 in 0 .. I =>
              (for all T2 in Byte_Bit =>
                 CH.Is_B (CVG.EvalV (Tb (From + I2) (T2), V))
                 and then CH.B_Of (CVG.EvalV (Tb (From + I2) (T2), V))
                          = CH.Bit_Set (U64 (Want (I2)), T2)));
      end loop;
   end Lemma_Bytes_At;

   ------------------
   -- Lemma_Window --
   ------------------

   procedure Lemma_Window
     (Sm : Shape_State; S : Date_Site; Hs : CH.Shape_State;
      Cx : CE.Context; V, X, W : SA.Element_Array)
   is
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", CH.Bit_Set);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Index_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Shift_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Bytes_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Leq_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Wlt_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", CE.Place_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", CH.A1_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", CH.Not_Ok);
      K : constant Natural := MH.Index_At (W, Index_Pos (S));
   begin
      Lemma_Amount_Index
        (Sm.Dt (S).Am, Sm.Ix (S), Index_Pos (S), Hs, Cx, V, X, W);
      Lemma_Mso_Bits (V, X, W, Cx);
      Shs.Lemma_Shift_At
        (Sm.Dt (S).Sh, Sm.Dt (S).Am, Date_Count (S), Mso_Count, Mso_First,
         Cx, V);
      pragma Assert (Mso_Count = MH.Max_Mso_Len);
      pragma Assert (Shs.Amount_At (Sm.Dt (S).Am, V) = K);
      for I in 0 .. Date_Count (S) - 1 loop
         for T in Byte_Bit loop
            CVG.Lemma_EvalV_Cong
              (Sm.Dt (S).Cb (I) (T), Sm.Dt (S).Sh.Sn (4) (I) (T), V);
            if I + K < Mso_Count then
               pragma Assert
                 (MH.Mso_At (MH.Decode_Private (W), K, I)
                  = MH.Decode_Private (W).Message (7 + (I + K)));
            else
               Lemma_Bit_Zero (T);
               pragma Assert (MH.Mso_At (MH.Decode_Private (W), K, I) = 0);
               pragma Assert
                 (not Shs.In_Bit (Mso_Count, Mso_First, I + K, T, V));
            end if;
            pragma Assert
              (Shs.In_Bit (Mso_Count, Mso_First, I + K, T, V)
               = CH.Bit_Set
                   (U64 (MH.Mso_At (MH.Decode_Private (W), K, I)), T));
            pragma Loop_Invariant
              (for all T2 in 0 .. T =>
                 CH.Is_B (CVG.EvalV (Sm.Dt (S).Cb (I) (T2), V))
                 and then
                 CH.B_Of (CVG.EvalV (Sm.Dt (S).Cb (I) (T2), V))
                 = CH.Bit_Set
                     (U64 (MH.Mso_At (MH.Decode_Private (W), K, I)), T2));
         end loop;
         pragma Loop_Invariant
           (for all I2 in 0 .. I =>
              (for all T2 in Byte_Bit =>
                 CH.Is_B (CVG.EvalV (Sm.Dt (S).Cb (I2) (T2), V))
                 and then
                 CH.B_Of (CVG.EvalV (Sm.Dt (S).Cb (I2) (T2), V))
                 = CH.Bit_Set
                     (U64 (MH.Mso_At (MH.Decode_Private (W), K, I2)), T2)));
      end loop;
   end Lemma_Window;

   ------------------
   -- Lemma_Now_At --
   ------------------

   procedure Lemma_Now_At
     (Nw : Sh_Table; Cx : CE.Context; V, X, W : SA.Element_Array)
   is
   begin
      for I in 0 .. 19 loop
         declare
            Pos : constant Natural := X_Now + 8 * I;
            B   : constant Interfaces.Unsigned_8 := MH.Byte_At (X, Pos);
         begin
            pragma Assert (for all K in 0 .. 7 => MH.Is_Bit (X (Pos + K)));
            C.Lemma_Byte_Bits (X, Pos);
            pragma Assert (MH.Decode_Public (X).Now (I) = B);
            for T in Byte_Bit loop
               CVG.Lemma_Var (Pos + T, V);
               CVG.Lemma_EvalV_Cong (Nw (I) (T), CVG.Var (Pos + T), V);
               pragma Assert
                 (SA.Same (CVG.EvalV (Nw (I) (T), V), X (Pos + T)));
               if CH.Bit_Set (U64 (B), T) then
                  pragma Assert (X (Pos + T) = GF2_128.One);
                  Field_GF2_128.Laws.Lemma_Same (X (Pos + T), SA.One);
               else
                  pragma Assert (X (Pos + T) = GF2_128.Zero);
                  Field_GF2_128.Laws.Lemma_Same (X (Pos + T), SA.Zero);
                  Field_GF2_128.Laws.Lemma_Not_Same (SA.Zero, SA.One);
               end if;
               pragma Loop_Invariant
                 (for all T2 in 0 .. T =>
                    CH.Is_B (CVG.EvalV (Nw (I) (T2), V))
                    and then CH.B_Of (CVG.EvalV (Nw (I) (T2), V))
                             = CH.Bit_Set (U64 (B), T2));
            end loop;
         end;
         pragma Loop_Invariant
           (for all I2 in 0 .. I =>
              (for all T2 in Byte_Bit =>
                 CH.Is_B (CVG.EvalV (Nw (I2) (T2), V))
                 and then CH.B_Of (CVG.EvalV (Nw (I2) (T2), V))
                          = CH.Bit_Set
                              (U64 (MH.Decode_Public (X).Now (I2)), T2)));
      end loop;
   end Lemma_Now_At;

   ----------------------
   -- Lemma_Byte_Order --
   ----------------------

   procedure Lemma_Byte_Order
     (Ra, Rb : CH.Bit_Vector; Ab, Bb : MH.Date_Bytes; I : Natural;
      V : SA.Element_Array)
   is
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", CH.Bit_Set);
      M  : constant Natural := 8 * (19 - I);
      CA : constant U64 := U64 (Ab (I));
      NB : constant U64 := U64 (Bb (I));
   begin
      pragma Assert
        (for all P in M .. M + 7 =>
           P = 8 * (19 - I) + (P - M)
           and then CH.B_Of (CVG.EvalV (Ra (P), V)) = CH.Bit_Set (CA, P - M)
           and then CH.B_Of (CVG.EvalV (Rb (P), V))
                    = CH.Bit_Set (NB, P - M));
      pragma Assert
        (for all J in Byte_Bit =>
           Weq_Of (Rb, Ra, M + J + 1, M + 8, V)
           = (for all J2 in J + 1 .. 7 =>
                CH.Bit_Set (CA, J2) = CH.Bit_Set (NB, J2)));
      pragma Assert
        (for all J in Byte_Bit =>
           Wlt_At (Rb, Ra, M + J, M + 8, V)
           = (CH.Bit_Set (CA, J) and then not CH.Bit_Set (NB, J)
              and then
              (for all J2 in J + 1 .. 7 =>
                 CH.Bit_Set (CA, J2) = CH.Bit_Set (NB, J2))));
      pragma Assert
        (Wlt_Of (Rb, Ra, M, M + 8, V)
         = (for some J in Byte_Bit =>
              CH.Bit_Set (CA, J) and then not CH.Bit_Set (NB, J)
              and then
              (for all J2 in J + 1 .. 7 =>
                 CH.Bit_Set (CA, J2) = CH.Bit_Set (NB, J2))));
      C.Lemma_Bits_Above (CA, NB);
      pragma Assert
        (Weq_Of (Rb, Ra, M, M + 8, V)
         = (for all J in 0 .. 7 => CH.Bit_Set (CA, J) = CH.Bit_Set (NB, J)));
      C.Lemma_Bits_Eq (CA, NB);
   end Lemma_Byte_Order;

   ---------------------
   -- Lemma_Wlt_Bytes --
   ---------------------

   procedure Lemma_Wlt_Bytes
     (Ra, Rb : CH.Bit_Vector; Ab, Bb : MH.Date_Bytes; V : SA.Element_Array)
   is
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", CH.Bit_Set);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Wlt_Of);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Byte_At);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", CVG.EvalV);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Weq_Of);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Wlt_At);
   begin
      Lemma_Byte_Order (Ra, Rb, Ab, Bb, 0, V);
      for K in 1 .. 19 loop
         Lemma_Byte_Order (Ra, Rb, Ab, Bb, K, V);
         Lemma_Wlt_Split (Rb, Ra, 152 - 8 * K, 160 - 8 * K, 160, V);
         pragma Loop_Invariant
           (Wlt_Of (Rb, Ra, 152 - 8 * K, 160, V)
            = (for some I in 0 .. K =>
                 Bb (I) < Ab (I)
                 and then (for all J in 0 .. I - 1 => Bb (J) = Ab (J)))
            and then Weq_Of (Rb, Ra, 152 - 8 * K, 160, V)
                     = (for all I in 0 .. K => Bb (I) = Ab (I)));
      end loop;
   end Lemma_Wlt_Bytes;

   ----------------------
   -- Lemma_Not_Before --
   ----------------------

   procedure Lemma_Not_Before (Ab, Bb : MH.Date_Bytes) is
   begin
      for I in 0 .. 19 loop
         if Ab (I) /= Bb (I) then
            pragma Assert (not (Bb (I) < Ab (I)));
            pragma Assert (Ab (I) < Bb (I));
            return;
         end if;
         pragma Loop_Invariant (for all J in 0 .. I => Ab (J) = Bb (J));
      end loop;
   end Lemma_Not_Before;

   ------------------
   -- Lemma_Leq_At --
   ------------------

   procedure Lemma_Leq_At
     (Lr : Leq_Rec; Ta : Sh_Table; Fa : Natural; Tb : Sh_Table;
      Fb : Natural; Ab, Bb : MH.Date_Bytes; Cx : CE.Context;
      V : SA.Element_Array)
   is
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", CH.Bit_Set);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Wlt_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", CVG.EvalV);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", CE.Place_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", CH.A1_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", CH.Not_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Byte_At);

      --  One byte of each date: the arranged bits are the rows'.
      procedure Lemma_Row (I : Natural)
      with Pre  => I <= 19 and then CVG.Model_Fits
                   and then Fa <= Sh_Row'Last - 19
                   and then Fb <= Sh_Row'Last - 19
                   and then
                   (for all J in Byte_Bit =>
                      CVG.Same_Value
                        (Lr.Ra (8 * (19 - I) + J), Ta (Fa + I) (J))
                      and then
                      CVG.Same_Value
                        (Lr.Rb (8 * (19 - I) + J), Tb (Fb + I) (J))
                      and then CH.Is_B (CVG.EvalV (Ta (Fa + I) (J), V))
                      and then CH.B_Of (CVG.EvalV (Ta (Fa + I) (J), V))
                               = CH.Bit_Set (U64 (Ab (I)), J)
                      and then CH.Is_B (CVG.EvalV (Tb (Fb + I) (J), V))
                      and then CH.B_Of (CVG.EvalV (Tb (Fb + I) (J), V))
                               = CH.Bit_Set (U64 (Bb (I)), J)),
           Post => Byte_At (Lr.Ra, I, U64 (Ab (I)), V)
                   and then Byte_At (Lr.Rb, I, U64 (Bb (I)), V);

      --  One bit of a byte.
      procedure Lemma_Bit_At
        (R : CH.Bit_Vector; I : Natural; Byte : U64; J : Byte_Bit)
      with Pre  => CVG.Model_Fits and then R'First = 0
                   and then R'Last = 159 and then I <= 19
                   and then Byte_At (R, I, Byte, V),
           Post => CH.Is_B (CVG.EvalV (R (8 * (19 - I) + J), V));

      procedure Lemma_Bit_At
        (R : CH.Bit_Vector; I : Natural; Byte : U64; J : Byte_Bit)
      is
         pragma Annotate
           (GNATprove, Hide_Info, "Expression_Function_Body", CVG.EvalV);
         pragma Annotate
           (GNATprove, Hide_Info, "Expression_Function_Body", CH.Bit_Set);
      begin
         null;
      end Lemma_Bit_At;

      procedure Lemma_Row (I : Natural) is
         pragma Annotate
           (GNATprove, Hide_Info, "Expression_Function_Body", CVG.EvalV);
         pragma Annotate
           (GNATprove, Hide_Info, "Expression_Function_Body", CH.Bit_Set);
      begin
         for J in Byte_Bit loop
            CVG.Lemma_EvalV_Cong
              (Lr.Ra (8 * (19 - I) + J), Ta (Fa + I) (J), V);
            CVG.Lemma_EvalV_Cong
              (Lr.Rb (8 * (19 - I) + J), Tb (Fb + I) (J), V);
            pragma Loop_Invariant
              (for all J2 in 0 .. J =>
                 CH.Is_B (CVG.EvalV (Lr.Ra (8 * (19 - I) + J2), V))
                 and then CH.B_Of (CVG.EvalV (Lr.Ra (8 * (19 - I) + J2), V))
                          = CH.Bit_Set (U64 (Ab (I)), J2)
                 and then CH.Is_B (CVG.EvalV (Lr.Rb (8 * (19 - I) + J2), V))
                 and then CH.B_Of (CVG.EvalV (Lr.Rb (8 * (19 - I) + J2), V))
                          = CH.Bit_Set (U64 (Bb (I)), J2));
         end loop;
      end Lemma_Row;

   begin
      for I in 0 .. 19 loop
         pragma Assert
           (for all J in Byte_Bit =>
              CVG.Same_Value (Lr.Ra (8 * (19 - I) + J), Ta (Fa + I) (J))
              and then
              CVG.Same_Value (Lr.Rb (8 * (19 - I) + J), Tb (Fb + I) (J)));
         Lemma_Row (I);
         pragma Loop_Invariant
           (for all I2 in 0 .. I =>
              Byte_At (Lr.Ra, I2, U64 (Ab (I2)), V)
              and then Byte_At (Lr.Rb, I2, U64 (Bb (I2)), V));
      end loop;
      for P in Leq_Bit loop
         declare
            I : constant Natural := 19 - P / 8;
            J : constant Natural := P mod 8;
         begin
            pragma Assert (P = 8 * (19 - I) + J);
            Lemma_Bit_At (Lr.Ra, I, U64 (Ab (I)), J);
            Lemma_Bit_At (Lr.Rb, I, U64 (Bb (I)), J);
            pragma Assert
              (CH.Is_B (CVG.EvalV (Lr.Ra (8 * (19 - I) + J), V))
               and then CH.Is_B (CVG.EvalV (Lr.Rb (8 * (19 - I) + J), V)));
            pragma Assert
              (CH.Is_B (CVG.EvalV (Lr.Ra (P), V))
               and then CH.Is_B (CVG.EvalV (Lr.Rb (P), V)));
         end;
         pragma Loop_Invariant
           (for all P2 in 0 .. P =>
              CH.Is_B (CVG.EvalV (Lr.Ra (P2), V))
              and then CH.Is_B (CVG.EvalV (Lr.Rb (P2), V)));
      end loop;
      pragma Assert
        (Wbits_At (Lr.Ra, 0, 160, V) and then Wbits_At (Lr.Rb, 0, 160, V));
      Lemma_Wlt_At (Lr.Tb, 0, 160, Lr.Rb, Lr.Ra, Cx, V);
      CVG.Lemma_EvalV_Cong (Lr.Tb (160) (0).Lt, Lr.R, V);
      CH.Lemma_Not_At (Lr.Ng, Lr.R, Lr.N, V);
      CH.Lemma_A1_At (Lr.A1, Lr.N, Cx, V);
      pragma Assert (not Wlt_Of (Lr.Rb, Lr.Ra, 0, 160, V));
      Lemma_Wlt_Bytes (Lr.Ra, Lr.Rb, Ab, Bb, V);
      Lemma_Not_Before (Ab, Bb);
   end Lemma_Leq_At;

   ----------------------
   -- Lemma_Valid_From --
   ----------------------

   procedure Lemma_Valid_From
     (Sm : Shape_State; Hs : CH.Shape_State; Cx : CE.Context;
      V, X, W : SA.Element_Array)
   is
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", CH.Bit_Set);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Index_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Shift_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Bytes_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Leq_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Wlt_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", CE.Place_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", CH.A1_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", CH.Not_Ok);
      K : constant Natural := MH.Index_At (W, Index_Pos (0));
   begin
      pragma Assert (MH.Decode_Private (W).Valid_From = K);
      Clauses.Lemma_Index_Bound
        (Sm.Ix (0), Index_Pos (0), Hs, Cx, V, W);
      pragma Assert (Date_Ok (Sm.Dt (0), 0, Sm.Nw, Cx));
      Lemma_Window (Sm, 0, Hs, Cx, V, X, W);
      pragma Assert
        (Bytes_Ok (Sm.Dt (0).Ab, Sm.Dt (0).Cb, 0, Valid_From_Key, Cx));
      Lemma_Bytes_At
        (Sm.Dt (0).Ab, Sm.Dt (0).Cb, 0, Valid_From_Key, Cx, V);
      for I in 0 .. 11 loop
         C.Lemma_Bits_Eq
           (U64 (MH.Mso_At (MH.Decode_Private (W), K, I)),
            U64 (Valid_From_Key (I)));
         pragma Assert (Valid_From_Key (I) = MH.Valid_From_Key (I));
         pragma Loop_Invariant
           (for all I2 in 0 .. I =>
              MH.Mso_At (MH.Decode_Private (W), K, I2)
              = MH.Valid_From_Key (I2));
      end loop;
      Lemma_Now_At (Sm.Nw, Cx, V, X, W);
      pragma Assert
        (for all I in 0 .. 19 =>
           MH.Date_At (MH.Decode_Private (W), K, 12) (I)
           = MH.Mso_At (MH.Decode_Private (W), K, 12 + I));
      pragma Assert
        (Leq_Ok (Sm.Dt (0).Lq, Sm.Dt (0).Cb, 12, Sm.Nw, 0, Cx));
      Lemma_Leq_At
        (Sm.Dt (0).Lq, Sm.Dt (0).Cb, 12, Sm.Nw, 0,
         MH.Date_At (MH.Decode_Private (W), K, 12),
         MH.Decode_Public (X).Now, Cx, V);
   end Lemma_Valid_From;

   -----------------------
   -- Lemma_Valid_Until --
   -----------------------

   procedure Lemma_Valid_Until
     (Sm : Shape_State; Hs : CH.Shape_State; Cx : CE.Context;
      V, X, W : SA.Element_Array)
   is
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", CH.Bit_Set);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Index_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Shift_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Bytes_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Leq_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Wlt_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", CE.Place_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", CH.A1_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", CH.Not_Ok);
      K : constant Natural := MH.Index_At (W, Index_Pos (1));
   begin
      pragma Assert (MH.Decode_Private (W).Valid_Until = K);
      Clauses.Lemma_Index_Bound
        (Sm.Ix (1), Index_Pos (1), Hs, Cx, V, W);
      pragma Assert (Date_Ok (Sm.Dt (1), 1, Sm.Nw, Cx));
      Lemma_Window (Sm, 1, Hs, Cx, V, X, W);
      pragma Assert
        (Bytes_Ok (Sm.Dt (1).Ab, Sm.Dt (1).Cb, 0, Valid_Until_Key, Cx));
      Lemma_Bytes_At
        (Sm.Dt (1).Ab, Sm.Dt (1).Cb, 0, Valid_Until_Key, Cx, V);
      for I in 0 .. 12 loop
         C.Lemma_Bits_Eq
           (U64 (MH.Mso_At (MH.Decode_Private (W), K, I)),
            U64 (Valid_Until_Key (I)));
         pragma Assert (Valid_Until_Key (I) = MH.Valid_Until_Key (I));
         pragma Loop_Invariant
           (for all I2 in 0 .. I =>
              MH.Mso_At (MH.Decode_Private (W), K, I2)
              = MH.Valid_Until_Key (I2));
      end loop;
      Lemma_Now_At (Sm.Nw, Cx, V, X, W);
      pragma Assert
        (for all I in 0 .. 19 =>
           MH.Date_At (MH.Decode_Private (W), K, 13) (I)
           = MH.Mso_At (MH.Decode_Private (W), K, 13 + I));
      pragma Assert
        (Leq_Ok (Sm.Dt (1).Lq, Sm.Nw, 0, Sm.Dt (1).Cb, 13, Cx));
      Lemma_Leq_At
        (Sm.Dt (1).Lq, Sm.Nw, 0, Sm.Dt (1).Cb, 13,
         MH.Decode_Public (X).Now,
         MH.Date_At (MH.Decode_Private (W), K, 13), Cx, V);
   end Lemma_Valid_Until;

end Catalogue_Mso.Dates;
