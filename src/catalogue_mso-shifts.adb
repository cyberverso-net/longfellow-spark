pragma SPARK_Mode (On);

with Field_GF2_128.Laws;

package body Catalogue_Mso.Shifts is

   -------------------
   -- Lemma_Claim_0 --
   -------------------

   procedure Lemma_Claim_0
     (Tb : Sh_Table; Count, N, First : Natural; V : SA.Element_Array)
   is
      Rows : constant Natural := Sh_Rows (Count, N);
   begin
      Field_GF2_128.Laws.Lemma_Not_Same (SA.Zero, SA.One);
      CVG.Lemma_Const_Value (CVG.Zero_Value, V);
      for X in 0 .. Count + 4095 loop
         for W in Byte_Bit loop
            if X < Rows then
               CVG.Lemma_EvalV_Cong (Tb (X) (W), Sh_Init (N, First, X, W), V);
            end if;
            pragma Loop_Invariant
              (for all W2 in 0 .. W =>
                 CH.Is_B
                   (CVG.EvalV (Sh_Src (Tb, Rows, N, First, X, W2), V))
                 and then
                 CH.B_Of
                   (CVG.EvalV (Sh_Src (Tb, Rows, N, First, X, W2), V))
                 = In_Bit (N, First, X, W2, V));
         end loop;
         pragma Loop_Invariant
           (for all X2 in 0 .. X =>
              (for all W2 in Byte_Bit =>
                 CH.Is_B
                   (CVG.EvalV (Sh_Src (Tb, Rows, N, First, X2, W2), V))
                 and then
                 CH.B_Of
                   (CVG.EvalV (Sh_Src (Tb, Rows, N, First, X2, W2), V))
                 = In_Bit (N, First, X2, W2, V)));
      end loop;
   end Lemma_Claim_0;

   -----------------------
   -- Lemma_Round_Point --
   -----------------------

   procedure Lemma_Round_Point
     (Rd : Sh_Round_Rec; R : Sh_Round; Prev, Next : Sh_Table;
      Count, N, First, S : Natural; Cx : CE.Context;
      V : SA.Element_Array; X : Natural; W : Byte_Bit)
   is
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Round_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", In_Bit);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", CVG.EvalV);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Claim);
      A    : constant SC.Sel_Index := SC.Am_At (Rd.Am, V);
      Sh   : constant Positive := Sh_Of (R);
      Rows : constant Natural := Sh_Rows (Count, N);

      --  Past the input, the input's bit is not set.
      procedure Lemma_Past (M, F, Y : Natural; B : Byte_Bit)
      with Pre  => CVG.Model_Fits and then M <= 4096
                   and then F <= Natural'Last - 8 * 4096 and then Y >= M,
           Post => not In_Bit (M, F, Y, B, V);

      procedure Lemma_Past (M, F, Y : Natural; B : Byte_Bit) is
      begin
         null;
      end Lemma_Past;

      --  The previous round's claim at row Y, bit W.
      procedure Lemma_Claim_At (Y : Natural)
      with Pre  => CVG.Model_Fits and then Count in 1 .. 1024
                   and then N <= 4096 and then S <= 4095
                   and then First <= Natural'Last - 8 * 4096
                   and then Claim (Prev, R - 1, S, Count, N, First, V)
                   and then Y < Count + Sh_Of (R - 1),
           Post => CH.Is_B
                     (CVG.EvalV
                        (Sh_Src (Prev, Sh_Rows (Count, N), N, First, Y, W),
                         V))
                   and then
                   CH.B_Of
                     (CVG.EvalV
                        (Sh_Src (Prev, Sh_Rows (Count, N), N, First, Y, W),
                         V))
                   = In_Bit (N, First, Y + S, W, V);

      procedure Lemma_Claim_At (Y : Natural) is
         pragma Annotate
           (GNATprove, Hide_Info, "Expression_Function_Body", In_Bit);
         pragma Annotate
           (GNATprove, Hide_Info, "Expression_Function_Body", CVG.EvalV);
      begin
         null;
      end Lemma_Claim_At;
   begin
      pragma Assert (Sh_Of (R - 1) = 8 * Sh);
      pragma Assert (Sh_Lim (R, Count, N) <= Rows);
      if X < Rows then
         Lemma_Round_Elim (Rd, R, Prev, Next, Count, N, First, Cx, X, W);
      end if;
      if X < Sh_Lim (R, Count, N) then
         --  The eight sources are within the previous round's claim.
         pragma Assert
           (for all J in SC.Sel_Index =>
              X + J * Sh < Count + Sh_Of (R - 1));
         for J in SC.Sel_Index loop
            Lemma_Claim_At (X + J * Sh);
            pragma Loop_Invariant
              (for all J2 in 0 .. J =>
                 CH.Is_B
                   (CVG.EvalV
                      (Sh_Src (Prev, Rows, N, First, X + J2 * Sh, W), V))
                 and then
                 CH.B_Of
                   (CVG.EvalV
                      (Sh_Src (Prev, Rows, N, First, X + J2 * Sh, W), V))
                 = In_Bit (N, First, X + J2 * Sh + S, W, V));
         end loop;
         pragma Assert
           (for all J in SC.Sel_Index =>
              CH.Is_B
                (CVG.EvalV
                   (Sh_Srcs (Prev, Rows, N, First, Sh, X, W) (J), V)));
         pragma Assert
           (for all J in SC.Sel_Index =>
              CH.Is_B (CVG.EvalV (Sh_Sel_Values (Rd.Sel) (J), V))
              and then CH.B_Of (CVG.EvalV (Sh_Sel_Values (Rd.Sel) (J), V))
                       = (J = A));
         SC.Lemma_Cell_At
           (Rd.Cells (X, W), Sh_Sel_Values (Rd.Sel),
            Sh_Srcs (Prev, Rows, N, First, Sh, X, W), A, Cx, V);
         CVG.Lemma_EvalV_Cong (Next (X) (W), SC.Out_Of (Rd.Cells (X, W)), V);
         pragma Assert
           (CH.B_Of
              (CVG.EvalV (Sh_Srcs (Prev, Rows, N, First, Sh, X, W) (A), V))
            = In_Bit (N, First, X + A * Sh + S, W, V));
         pragma Assert
           (CH.Is_B (CVG.EvalV (Next (X) (W), V))
            and then CH.B_Of (CVG.EvalV (Next (X) (W), V))
                     = In_Bit (N, First, X + S + A * Sh, W, V));
      else
         pragma Assert (X >= N);
         Lemma_Past (N, First, X + S, W);
         Lemma_Past (N, First, X + S + A * Sh, W);
         if X < Rows then
            Lemma_Claim_At (X);
            pragma Assert
              (CH.Is_B (CVG.EvalV (Prev (X) (W), V))
               and then not CH.B_Of (CVG.EvalV (Prev (X) (W), V)));
            CVG.Lemma_EvalV_Cong (Next (X) (W), Prev (X) (W), V);
         else
            Field_GF2_128.Laws.Lemma_Not_Same (SA.Zero, SA.One);
            CVG.Lemma_Const_Value (CVG.Zero_Value, V);
         end if;
         pragma Assert
           (not In_Bit (N, First, X + S + A * Sh, W, V));
      end if;
   end Lemma_Round_Point;

   --------------------
   -- Lemma_Round_At --
   --------------------

   procedure Lemma_Round_At
     (Rd : Sh_Round_Rec; R : Sh_Round; Prev, Next : Sh_Table;
      Count, N, First, S : Natural; Cx : CE.Context;
      V : SA.Element_Array)
   is
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Round_Ok);
      Rows : constant Natural := Sh_Rows (Count, N);
      S2   : constant Natural := S + SC.Am_At (Rd.Am, V) * Sh_Of (R);
   begin
      Lemma_Round_Sels (Rd, R, Prev, Next, Count, N, First, Cx);
      for J in SC.Sel_Index loop
         SC.Lemma_Sel_At (Rd.Sel (J), J, Rd.Am, Cx, V);
         pragma Loop_Invariant
           (for all J2 in 0 .. J =>
              CH.Is_B (CVG.EvalV (SC.Sel_Out (Rd.Sel (J2)), V))
              and then CH.B_Of (CVG.EvalV (SC.Sel_Out (Rd.Sel (J2)), V))
                       = (J2 = SC.Am_At (Rd.Am, V)));
      end loop;
      for X in 0 .. Count + Sh_Of (R) - 1 loop
         for W in Byte_Bit loop
            Lemma_Round_Point
              (Rd, R, Prev, Next, Count, N, First, S, Cx, V, X, W);
            pragma Loop_Invariant
              (for all W2 in 0 .. W =>
                 CH.Is_B
                   (CVG.EvalV (Sh_Src (Next, Rows, N, First, X, W2), V))
                 and then
                 CH.B_Of
                   (CVG.EvalV (Sh_Src (Next, Rows, N, First, X, W2), V))
                 = In_Bit (N, First, X + S2, W2, V));
         end loop;
         pragma Loop_Invariant
           (for all X2 in 0 .. X =>
              (for all W2 in Byte_Bit =>
                 CH.Is_B
                   (CVG.EvalV (Sh_Src (Next, Rows, N, First, X2, W2), V))
                 and then
                 CH.B_Of
                   (CVG.EvalV (Sh_Src (Next, Rows, N, First, X2, W2), V))
                 = In_Bit (N, First, X2 + S2, W2, V)));
      end loop;
   end Lemma_Round_At;

   --------------------
   -- Lemma_Shift_At --
   --------------------

   procedure Lemma_Shift_At
     (Sr : Shift_Rec; Amount : CH.Bit_Vector; Count, N, First : Natural;
      Cx : CE.Context; V : SA.Element_Array)
   is
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Round_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", CVG.EvalV);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", In_Bit);
      Rows       : constant Natural := Sh_Rows (Count, N);
      A1, A2, A3 : Natural;

      --  The rows below Count of a table, read directly.
      procedure Lemma_Rows (Tb : Sh_Table; S : Natural)
      with Pre  => CVG.Model_Fits and then Count <= Rows
                   and then Rows <= 1536 and then N <= 4096
                   and then Count <= 1024 and then S <= 4095
                   and then First <= Natural'Last - 8 * 4096
                   and then
                   (for all X in 0 .. Count - 1 =>
                      (for all W in Byte_Bit =>
                         CH.Is_B
                           (CVG.EvalV (Sh_Src (Tb, Rows, N, First, X, W), V))
                         and then
                         CH.B_Of
                           (CVG.EvalV (Sh_Src (Tb, Rows, N, First, X, W), V))
                         = In_Bit (N, First, X + S, W, V))),
           Post => (for all X in 0 .. Count - 1 =>
                      (for all W in Byte_Bit =>
                         CH.Is_B (CVG.EvalV (Tb (X) (W), V))
                         and then CH.B_Of (CVG.EvalV (Tb (X) (W), V))
                                  = In_Bit (N, First, X + S, W, V)));

      procedure Lemma_Rows (Tb : Sh_Table; S : Natural) is
         pragma Annotate
           (GNATprove, Hide_Info, "Expression_Function_Body", CVG.EvalV);
         pragma Annotate
           (GNATprove, Hide_Info, "Expression_Function_Body", In_Bit);
      begin
         for X in 0 .. Count - 1 loop
            for W in Byte_Bit loop
               pragma Assert
                 (CH.Is_B (CVG.EvalV (Sh_Src (Tb, Rows, N, First, X, W), V))
                  and then
                  CH.B_Of
                    (CVG.EvalV (Sh_Src (Tb, Rows, N, First, X, W), V))
                  = In_Bit (N, First, X + S, W, V));
               pragma Assert
                 (CVG."=" (Sh_Src (Tb, Rows, N, First, X, W), Tb (X) (W)));
               pragma Loop_Invariant
                 (for all W2 in 0 .. W =>
                    CH.Is_B (CVG.EvalV (Tb (X) (W2), V))
                    and then CH.B_Of (CVG.EvalV (Tb (X) (W2), V))
                             = In_Bit (N, First, X + S, W2, V));
            end loop;
            pragma Loop_Invariant
              (for all X2 in 0 .. X =>
                 (for all W in Byte_Bit =>
                    CH.Is_B (CVG.EvalV (Tb (X2) (W), V))
                    and then CH.B_Of (CVG.EvalV (Tb (X2) (W), V))
                             = In_Bit (N, First, X2 + S, W, V)));
         end loop;
      end Lemma_Rows;
   begin
      --  Each round's bits are the amount's.
      for R in Sh_Round loop
         for I in 0 .. 2 loop
            CVG.Lemma_EvalV_Cong
              (Sr.Rd (R).Am (I), Amount (Sh_Lo (R) + I), V);
            pragma Loop_Invariant
              (for all I2 in 0 .. I =>
                 SA.Same (CVG.EvalV (Sr.Rd (R).Am (I2), V),
                          CVG.EvalV (Amount (Sh_Lo (R) + I2), V)));
         end loop;
         pragma Loop_Invariant
           (for all R2 in 1 .. R =>
              (for all I2 in 0 .. 2 =>
                 SA.Same (CVG.EvalV (Sr.Rd (R2).Am (I2), V),
                          CVG.EvalV (Amount (Sh_Lo (R2) + I2), V))));
      end loop;
      pragma Assert
        (for all R in Sh_Round =>
           (for all I in 0 .. 2 =>
              CH.Is_B (CVG.EvalV (Sr.Rd (R).Am (I), V))
              and then CH.B_Of (CVG.EvalV (Sr.Rd (R).Am (I), V))
                       = CH.B_Of (CVG.EvalV (Amount (Sh_Lo (R) + I), V))));

      Lemma_Claim_0 (Sr.Sn (0), Count, N, First, V);
      Lemma_Round_At
        (Sr.Rd (1), 1, Sr.Sn (0), Sr.Sn (1), Count, N, First, 0, Cx, V);
      A1 := SC.Am_At (Sr.Rd (1).Am, V) * 512;
      Lemma_Round_At
        (Sr.Rd (2), 2, Sr.Sn (1), Sr.Sn (2), Count, N, First, A1, Cx, V);
      A2 := A1 + SC.Am_At (Sr.Rd (2).Am, V) * 64;
      Lemma_Round_At
        (Sr.Rd (3), 3, Sr.Sn (2), Sr.Sn (3), Count, N, First, A2, Cx, V);
      A3 := A2 + SC.Am_At (Sr.Rd (3).Am, V) * 8;
      Lemma_Round_At
        (Sr.Rd (4), 4, Sr.Sn (3), Sr.Sn (4), Count, N, First, A3, Cx, V);
      pragma Assert (Count <= Rows and then Rows <= 1536);
      pragma Assert
        (A3 + SC.Am_At (Sr.Rd (4).Am, V) = Amount_At (Amount, V));
      pragma Assert
        (for all X in 0 .. Count - 1 =>
           (for all W in Byte_Bit =>
              CH.Is_B
                (CVG.EvalV (Sh_Src (Sr.Sn (4), Rows, N, First, X, W), V))
              and then
              CH.B_Of
                (CVG.EvalV (Sh_Src (Sr.Sn (4), Rows, N, First, X, W), V))
              = In_Bit (N, First, X + Amount_At (Amount, V), W, V)));
      pragma Assert (Amount_At (Amount, V) <= 4095);
      Lemma_Rows (Sr.Sn (4), Amount_At (Amount, V));
   end Lemma_Shift_At;

end Catalogue_Mso.Shifts;
