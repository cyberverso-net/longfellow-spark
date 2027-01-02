--  What the records of Routing::shift (routing.h 217 to 257, unroll
--  3) mean at an evaluation of the circuit whose facts hold: row X of
--  the result is input byte X + amount, or the zero byte past the
--  input (ADR 0099).
--
--  The proof goes round by round, from the amount's top bits. After
--  round R the rows below Count + Sh_Of (R) hold the input at the row
--  plus the amount's bits read so far; the next round reads no row
--  beyond that.
--
--  A child unit of Catalogue_Mso, proved apart from the unit that
--  runs the templates. Nothing here is trusted and nothing executes:
--  every subprogram is a ghost lemma.
--
--  Proof status: every lemma proved (Gold). Partition catalogue-mso.

pragma SPARK_Mode (On);

package Catalogue_Mso.Shifts
  with Ghost => Proof_Only
is

   --  Bit W of input byte Y at V; the bytes past the N bytes are zero.
   function In_Bit
     (N, First, Y : Natural; W : Byte_Bit; V : SA.Element_Array)
      return Boolean
   is (Y < N
       and then CH.B_Of (CVG.EvalV (CVG.Var (First + 8 * Y + W), V)))
   with Global => null,
        Pre => CVG.Model_Fits and then N <= 4096
               and then First <= Natural'Last - 8 * 4096;

   --  The input's bits are bits at V.
   function In_Bits
     (N, First : Natural; V : SA.Element_Array) return Boolean
   is (for all Y in 0 .. N - 1 =>
         (for all W in Byte_Bit =>
            CH.Is_B (CVG.EvalV (CVG.Var (First + 8 * Y + W), V))))
   with Global => null,
        Pre => CVG.Model_Fits and then N <= 4096
               and then First <= Natural'Last - 8 * 4096;

   --  After round R, S the amount's bits read so far: every row below
   --  Count + Sh_Of (R) is a byte of bits, the input's at the row plus
   --  S.
   function Claim
     (Tb : Sh_Table; R : Sh_Stage; S, Count, N, First : Natural;
      V : SA.Element_Array) return Boolean
   is (for all X in 0 .. Count + Sh_Of (R) - 1 =>
         (for all W in Byte_Bit =>
            CH.Is_B
              (CVG.EvalV
                 (Sh_Src (Tb, Sh_Rows (Count, N), N, First, X, W), V))
            and then
            CH.B_Of
              (CVG.EvalV
                 (Sh_Src (Tb, Sh_Rows (Count, N), N, First, X, W), V))
            = In_Bit (N, First, X + S, W, V)))
   with Global => null,
        Pre => CVG.Model_Fits and then Count in 1 .. 1024
               and then N <= 4096 and then S <= 4095
               and then First <= Natural'Last - 8 * 4096;

   --  Before the first round: the input itself.
   procedure Lemma_Claim_0
     (Tb : Sh_Table; Count, N, First : Natural; V : SA.Element_Array)
   with Global => null,
        Pre  => CVG.Model_Fits and then Count in 1 .. 1024
                and then N <= 4096
                and then First <= Natural'Last - 8 * 4096
                and then In_Bits (N, First, V)
                and then
                (for all I in 0 .. Sh_Rows (Count, N) - 1 =>
                   (for all W in Byte_Bit =>
                      CVG.Same_Value (Tb (I) (W), Sh_Init (N, First, I, W)))),
        Post => Claim (Tb, 0, 0, Count, N, First, V);

   --  The facts of round R that the step reads, for one row and bit.
   procedure Lemma_Round_Point
     (Rd : Sh_Round_Rec; R : Sh_Round; Prev, Next : Sh_Table;
      Count, N, First, S : Natural; Cx : CE.Context;
      V : SA.Element_Array; X : Natural; W : Byte_Bit)
   with Global => null,
        Pre  => CE.Context_Ok (Cx) and then Count in 1 .. 1024
                and then N <= 4096
                and then First <= Natural'Last - 8 * 4096
                and then Round_Ok (Rd, R, Prev, Next, Count, N, First, Cx)
                and then CH.Facts_At (Cx, V) and then CVG.Model_Fits
                and then S <= 4095 - 7 * Sh_Of (R)
                and then Claim (Prev, R - 1, S, Count, N, First, V)
                and then
                (for all J in SC.Sel_Index =>
                   CH.Is_B (CVG.EvalV (SC.Sel_Out (Rd.Sel (J)), V))
                   and then CH.B_Of (CVG.EvalV (SC.Sel_Out (Rd.Sel (J)), V))
                            = (J = SC.Am_At (Rd.Am, V)))
                and then X < Count + Sh_Of (R),
        Post => CH.Is_B
                  (CVG.EvalV
                     (Sh_Src (Next, Sh_Rows (Count, N), N, First, X, W), V))
                and then
                CH.B_Of
                  (CVG.EvalV
                     (Sh_Src (Next, Sh_Rows (Count, N), N, First, X, W), V))
                = In_Bit
                    (N, First, X + S + SC.Am_At (Rd.Am, V) * Sh_Of (R), W,
                     V);

   --  Round R moves the claim from S to S plus its three bits.
   procedure Lemma_Round_At
     (Rd : Sh_Round_Rec; R : Sh_Round; Prev, Next : Sh_Table;
      Count, N, First, S : Natural; Cx : CE.Context;
      V : SA.Element_Array)
   with Global => null,
        Pre  => CE.Context_Ok (Cx) and then Count in 1 .. 1024
                and then N <= 4096
                and then First <= Natural'Last - 8 * 4096
                and then Round_Ok (Rd, R, Prev, Next, Count, N, First, Cx)
                and then CH.Facts_At (Cx, V) and then CVG.Model_Fits
                and then (for all I in 0 .. 2 =>
                            CH.Is_B (CVG.EvalV (Rd.Am (I), V)))
                and then S <= 4095 - 7 * Sh_Of (R)
                and then Claim (Prev, R - 1, S, Count, N, First, V),
        Post => Claim
                  (Next, R, S + SC.Am_At (Rd.Am, V) * Sh_Of (R), Count, N,
                   First, V);

   --  The amount at V: four groups of three bits, from the top.
   function Amount_At
     (Amount : CH.Bit_Vector; V : SA.Element_Array) return Natural
   is (SC.Value3 (CH.B_Of (CVG.EvalV (Amount (9), V)),
                  CH.B_Of (CVG.EvalV (Amount (10), V)),
                  CH.B_Of (CVG.EvalV (Amount (11), V))) * 512
       + SC.Value3 (CH.B_Of (CVG.EvalV (Amount (6), V)),
                    CH.B_Of (CVG.EvalV (Amount (7), V)),
                    CH.B_Of (CVG.EvalV (Amount (8), V))) * 64
       + SC.Value3 (CH.B_Of (CVG.EvalV (Amount (3), V)),
                    CH.B_Of (CVG.EvalV (Amount (4), V)),
                    CH.B_Of (CVG.EvalV (Amount (5), V))) * 8
       + SC.Value3 (CH.B_Of (CVG.EvalV (Amount (0), V)),
                    CH.B_Of (CVG.EvalV (Amount (1), V)),
                    CH.B_Of (CVG.EvalV (Amount (2), V))))
   with Global => null,
        Pre => CVG.Model_Fits and then Amount'First = 0
               and then Amount'Last = 11;

   --  The shift at V: row X, below Count, is input byte X + amount.
   procedure Lemma_Shift_At
     (Sr : Shift_Rec; Amount : CH.Bit_Vector; Count, N, First : Natural;
      Cx : CE.Context; V : SA.Element_Array)
   with Global => null,
        Pre  => CE.Context_Ok (Cx) and then Count in 1 .. 1024
                and then N <= 4096
                and then First <= Natural'Last - 8 * 4096
                and then Amount'First = 0 and then Amount'Last = 11
                and then Shift_Ok (Sr, Amount, Count, N, First, Cx)
                and then CH.Facts_At (Cx, V) and then CVG.Model_Fits
                and then (for all I in 0 .. 11 =>
                            CH.Is_B (CVG.EvalV (Amount (I), V)))
                and then In_Bits (N, First, V),
        Post => (for all X in 0 .. Count - 1 =>
                   (for all W in Byte_Bit =>
                      CH.Is_B (CVG.EvalV (Sr.Sn (4) (X) (W), V))
                      and then CH.B_Of (CVG.EvalV (Sr.Sn (4) (X) (W), V))
                               = In_Bit (N, First, X + Amount_At (Amount, V),
                                         W, V)));

end Catalogue_Mso.Shifts;
