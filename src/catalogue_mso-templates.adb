pragma SPARK_Mode (On);

package body Catalogue_Mso.Templates is

   function Bit (B : Boolean) return Value is
     (CV.Const (if B then GF2_128.One else GF2_128.Zero))
   with Post => CV.Valid (Bit'Result);

   function Var (I : Natural) return Value is (CV.Var (I))
   with Post => CV.Valid (Var'Result);

   function Bit_Of (V : Unsigned_64; T : Natural) return Boolean is
     ((Shift_Right (V, Integer'Min (T, 63)) and 1) = 1);

   -----------
   -- Place --
   -----------

   procedure Place
     (Cx : CE.Context; K : CC.Certificate; X : in out Value)
   is
      X0 : constant Value := X with Ghost => Proof_Only;
   begin
      if E.St = CE.Running and then not CV.Is_Short (X) then
         CE.Point (E, Cx, K, X);
         if E.St = CE.Running then
            Last_Place :=
              (Made   => True, Pt => CE.Run.Points (CE.Run.NB),
               Before => X0, After => X);
         end if;
      else
         Last_Place :=
           (Made => False, Pt => CE.No_Point, Before => X, After => X);
      end if;
   end Place;

   ---------------
   -- Lt_Reduce --
   ---------------

   procedure Lt_Reduce
     (Cx : CE.Context; K : CC.Certificate;
      I0, I1 : Natural; A, B : Bit_Vector; Leaf : Boolean;
      Eq, Lt : out Value)
   is
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", CH.Xor_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", CH.Not_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", CH.And_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", CE.Place_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Wlt_Ok);
      Eq0, Lt0, Eq1, Lt1, T, AXB, NA : Value;
      Im : Natural;
      Lo : Wlt_Table := Last_Wlt with Ghost => Proof_Only;
      C  : Wlt_Cell := No_Wlt_Cell with Ghost => Proof_Only;
   begin
      if I1 - I0 > 1 then
         Im := I0 + (I1 - I0) / 2;
         Lt_Reduce (Cx, K, I0, Im, A, B, Leaf, Eq0, Lt0);
         Lo := Last_Wlt;
         Lt_Reduce (Cx, K, Im, I1, A, B, Leaf, Eq1, Lt1);
         Gd.Land (Cx, K, Eq1, Eq0, Eq);
         C.TE := CE.Last_Times;
         Gd.Land (Cx, K, Eq1, Lt0, T);
         C.TL := CE.Last_Times;
         Gd.Lor_Exclusive (Cx, K, Lt1, T, Lt);
         C.E0 := Eq0;
         C.L0 := Lt0;
         C.E1 := Eq1;
         C.L1 := Lt1;
         C.VT := T;
         C.Eq := Eq;
         C.Lt := Lt;
         pragma Assert
           (Proof_Only =>
              (if E.St = CE.Running then
                 Wlt_Ok (Lo, I0, Im, A, B, Cx)
                 and then Wlt_Ok (Last_Wlt, Im, I1, A, B, Cx)));
         pragma Assert
           (Proof_Only =>
              (if E.St = CE.Running then
                 Wlt_Node_Ok (C, Lo (Im) (I0), Last_Wlt (I1) (Im), Cx)));
         Lemma_Wlt_Node (Lo, Last_Wlt, I0, Im, I1, C, A, B, Cx);
         Last_Wlt := Wlt_Merge (Lo, Last_Wlt, I0, Im, I1, C);
         pragma Assert
           (Proof_Only =>
              CV.Same_Value (Last_Wlt (I1) (I0).Eq, Eq)
              and then CV.Same_Value (Last_Wlt (I1) (I0).Lt, Lt));
      else
         Gd.Lxor (Cx, K, A (I0), B (I0), AXB);
         C.VX := AXB;
         C.PL :=
           (Made => False, Pt => CE.No_Point, Before => AXB, After => AXB);
         --  A place: the leaf, where b (i) reads a declared variable.
         if Leaf and then E.St = CE.Running
           and then Declared (B (I0), Cx.First)
         then
            CE.Point (E, Cx, K, AXB);
            if E.St = CE.Running then
               C.PL :=
                 (Made   => True, Pt => CE.Run.Points (CE.Run.NB),
                  Before => C.VX, After => AXB);
            end if;
         end if;
         Lemma_Place_None (C.PL, Cx);
         Gd.Lnot (Cx, K, A (I0), NA);
         C.NA := Gd.Last_Not;
         C.VNA := NA;
         Gd.Lnot (Cx, K, AXB, Eq);
         C.NE := Gd.Last_Not;
         Gd.Land (Cx, K, NA, B (I0), Lt);
         C.TL := CE.Last_Times;
         C.Eq := Eq;
         C.Lt := Lt;
         pragma Assert
           (Proof_Only =>
              (if E.St = CE.Running then
                 Wlt_Leaf_Ok (C, A (I0), B (I0), Cx)));
         Lemma_Wlt_Leaf (Last_Wlt, I0, C, A, B, Cx);
         Last_Wlt := Wlt_Put (Last_Wlt, I0, I1, C);
         pragma Assert
           (Proof_Only =>
              CV.Same_Value (Last_Wlt (I1) (I0).Eq, Eq)
              and then CV.Same_Value (Last_Wlt (I1) (I0).Lt, Lt));
      end if;
   end Lt_Reduce;

   ---------
   -- Vlt --
   ---------

   procedure Vlt
     (Cx : CE.Context; K : CC.Certificate;
      A, B : Bit_Vector; Leaf : Boolean; R : out Value)
   is
      Eq : Value;
   begin
      if A'Length = 0 then
         R := Bit (False);
      else
         Lt_Reduce (Cx, K, 0, A'Last + 1, A, B, Leaf, Eq, R);
      end if;
   end Vlt;

   ---------
   -- Veq --
   ---------

   procedure Veq
     (Cx : CE.Context; K : CC.Certificate;
      A : Bit_Vector; V : Unsigned_64; R : out Value)
   is
      B : Bit_Vector (0 .. A'Last);
   begin
      Gd.Vbit (V, B);
      Gd.Eq_Reduce (Cx, K, 0, A'Last + 1, A, B, R);
   end Veq;

   ---------
   -- Eq0 --
   ---------

   procedure Eq0
     (Cx : CE.Context; K : CC.Certificate;
      I0, I1 : Natural; A : Bit_Vector; R : out Value)
   is
      L, H : Value;
      Im   : Natural;
   begin
      if I1 <= I0 then
         R := Bit (True);
      elsif I1 = I0 + 1 then
         Gd.Lnot (Cx, K, A (I0), R);
      else
         Im := I0 + (I1 - I0) / 2;
         Eq0 (Cx, K, I0, Im, A, L);
         Eq0 (Cx, K, Im, I1, A, H);
         Gd.Land (Cx, K, L, H, R);
      end if;
   end Eq0;

   -------------
   -- Veqmask --
   -------------

   procedure Veqmask
     (Cx : CE.Context; K : CC.Certificate;
      A : Bit_Vector; Mask, Val : Unsigned_64; R : out Value)
   is
      --  The bits under the mask, packed from 0 (pack, logic.h 1087).
      P : Bit_Vector (0 .. 7) := [others => CV.Zero_Value];
      M : Natural := 0;
      T : Value;
   begin
      for I in A'Range loop
         Gd.Lxor (Cx, K, A (I), Bit (Bit_Of (Val, I)), T);
         if Bit_Of (Mask, I) then
            P (M) := T;
            M := M + 1;
         end if;
         pragma Loop_Invariant
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then Kept (E.St'Loop_Entry)
              and then M <= I + 1 and then All_Valid (P));
      end loop;
      Eq0 (Cx, K, 0, M, P, R);
   end Veqmask;

   ---------
   -- Mux --
   ---------

   procedure Mux
     (Cx : CE.Context; K : CC.Certificate;
      C, T, F : Value; R : out Value)
   is
      Cif, NC, Ciff : Value;
   begin
      Gd.Land (Cx, K, C, T, Cif);
      Gd.Lnot (Cx, K, C, NC);
      Gd.Land (Cx, K, NC, F, Ciff);
      Gd.Lor_Exclusive (Cx, K, Cif, Ciff, R);
      --  A place: the routed value.
      Place (Cx, K, R);
   end Mux;

   ----------
   -- Vmux --
   ----------

   procedure Vmux
     (Cx : CE.Context; K : CC.Certificate;
      Sel : Value; V1, V0 : Len_Bits; R : out Len_Bits)
   is
   begin
      R := [others => CV.Zero_Value];
      for I in R'Range loop
         Mux (Cx, K, Sel, V1 (I), V0 (I), R (I));
         pragma Loop_Invariant
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then Kept (E.St'Loop_Entry)
              and then All_Valid (R));
      end loop;
   end Vmux;

   ----------
   -- Vadd --
   ----------

   procedure Vadd
     (Cx : CE.Context; K : CC.Certificate;
      A, B : Len_Bits; C : out Len_Bits)
   is
      G, P : Len_Bits := [others => CV.Zero_Value];
      T, U : Value;

      --  sklansky_scan, 1120 to 1130, with gp_reduce, 1105 to 1109.
      procedure Scan (I0, I1 : Natural)
      with Pre  =>
              (Proof_Only =>
                 Ok (Cx, K) and then Wit (Cx, K) and then All_Valid (G)
                 and then All_Valid (P) and then I0 <= I1
                 and then I1 <= 12),
           Post =>
              (Proof_Only =>
                 Ok (Cx, K) and then Wit (Cx, K) and then Kept (E.St'Old)
                 and then All_Valid (G) and then All_Valid (P)),
           Subprogram_Variant => (Decreases => I1 - I0)
      is
         Im   : Natural;
         V, W : Value;
      begin
         if I1 - I0 > 1 then
            Im := I0 + (I1 - I0) / 2;
            Scan (I0, Im);
            Scan (Im, I1);
            for I in Im .. I1 - 1 loop
               Gd.Land (Cx, K, G (Im - 1), P (I), V);
               Gd.Lor_Exclusive (Cx, K, G (I), V, W);
               G (I) := W;
               Gd.Land (Cx, K, P (Im - 1), P (I), V);
               P (I) := V;
               pragma Loop_Invariant
                 (Proof_Only =>
                    Ok (Cx, K) and then Wit (Cx, K)
                    and then Kept (E.St'Loop_Entry)
                    and then All_Valid (G) and then All_Valid (P));
            end loop;
         end if;
      end Scan;

   begin
      for I in Len_Bits'Range loop
         Gd.Land (Cx, K, A (I), B (I), G (I));
         Gd.Lxor (Cx, K, A (I), B (I), P (I));
         pragma Loop_Invariant
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then Kept (E.St'Loop_Entry)
              and then All_Valid (G) and then All_Valid (P));
      end loop;
      C := P;
      Scan (0, 12);
      for I in 1 .. 11 loop
         Gd.Lxor (Cx, K, C (I), G (I - 1), T);
         C (I) := T;
         pragma Loop_Invariant
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then Kept (E.St'Loop_Entry)
              and then All_Valid (C));
      end loop;
      --  A place: each bit of the sum.
      for I in Len_Bits'Range loop
         U := C (I);
         Place (Cx, K, U);
         C (I) := U;
         pragma Loop_Invariant
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then Kept (E.St'Loop_Entry)
              and then All_Valid (C));
      end loop;
   end Vadd;

   ----------------
   -- Assert_Sum --
   ----------------

   procedure Assert_Sum
     (Cx : CE.Context; K : CC.Certificate;
      C, A, B : Len_Bits)
   is
      G, P, Cy : Len_Bits := [others => CV.Zero_Value];
      T, U     : Value;
   begin
      for I in Len_Bits'Range loop
         Gd.Land (Cx, K, A (I), B (I), G (I));
         Gd.Lxor (Cx, K, A (I), B (I), P (I));
         pragma Loop_Invariant
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then Kept (E.St'Loop_Entry)
              and then All_Valid (G) and then All_Valid (P));
      end loop;
      Gd.Assert_Eq (Cx, K, C (0), P (0));
      for I in 1 .. 11 loop
         Gd.Lxor (Cx, K, C (I), P (I), Cy (I - 1));
         pragma Loop_Invariant
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then Kept (E.St'Loop_Entry)
              and then All_Valid (Cy));
      end loop;
      Gd.Assert_Eq (Cx, K, Cy (0), G (0));
      for I in 1 .. 10 loop
         Gd.Land (Cx, K, Cy (I - 1), P (I), T);
         Gd.Lor_Exclusive (Cx, K, G (I), T, U);
         Gd.Assert_Eq (Cx, K, Cy (I), U);
         pragma Loop_Invariant
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K)
              and then Kept (E.St'Loop_Entry));
      end loop;
   end Assert_Sum;

   -----------
   -- Shift --
   -----------

   procedure Shift
     (Cx : CE.Context; K : CC.Certificate;
      Amount : Len_Bits; Count : Positive; First, N : Natural;
      B : out Table_Ptr)
   is
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Round_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", CH.Xor_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", CH.And_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", CE.Place_Ok);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Sh_Srcs);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Sh_Sel_Values);
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", Cell_At);
      --  The rows the routing writes: those below Count + 512, the
      --  first round's reach, and below N.
      Rows : constant Positive := Sh_Rows (Count, N);
      Is_Amount : Bit_Vector (0 .. 7) := [others => CV.Zero_Value];
      Am, Cs    : Bit_Vector (0 .. 2);
      Lo        : Natural range 0 .. 9;
      Sh        : Natural range 1 .. 512;

      --  The records: the shift's, the round's, and those of the cell
      --  being computed (its products, their values, the sums, the
      --  sources).
      Sr  : Shift_Rec := No_Shift_Rec with Ghost => Proof_Only;
      Rd  : Sh_Round_Rec := No_Sh_Round_Rec with Ghost => Proof_Only;
      Cl  : Sh_Cell_Table := No_Sh_Round_Rec.Cells with Ghost => Proof_Only;
      Prev : Sh_Table := No_Shift_Rec.Sn (0) with Ghost => Proof_Only;
      Nc  : SC.Cell := No_Sh_Round_Rec.Cells (0, 0) with Ghost => Proof_Only;

      --  Byte I's bit W before this round: a row written, an input
      --  byte, or the zero byte past the end of A.
      function Src (I : Natural; W : Natural) return Value is
        (if I < Rows then B (I) (W)
         elsif I < N then Var (First + 8 * I + W)
         else CV.Zero_Value)
      with Pre  =>
             (Runtime    =>
                B /= null and then B'First = 0
                and then B'Last = Rows - 1
                and then W <= 7 and then I <= 4096 + 8 * 512
                and then N <= 4096
                and then First <= Natural'Last - 8 * 4096,
              Proof_Only => All_Valid (B.all)),
           Post => (Proof_Only => CV.Valid (Src'Result));

      --  One cell of a round: output I, bit W, the sum of the eight
      --  products of a selector and its source (really_shift, 408 to
      --  420). Its record is Nc.
      procedure Shift_Cell
        (I : Natural; W : Byte_Bit; Round : Sh_Round; Rs : out Value)
      with Pre  =>
             (Proof_Only =>
                Ok (Cx, K) and then Wit (Cx, K)
                and then All_Valid (Is_Amount)
                and then B /= null and then B'First = 0
                and then B'Last = Rows - 1 and then All_Valid (B.all)
                and then Count <= 1024 and then N <= 4096
                and then First <= Natural'Last - 8 * 4096
                and then Rows = Sh_Rows (Count, N) and then Rows <= 1536
                and then Sh = Sh_Of (Round)
                and then I < Natural'Min (N, Count + Sh)
                and then
                (for all X in I + 1 .. Rows - 1 =>
                   (for all W2 in Byte_Bit =>
                      CV.Same_Value
                        (B (X) (W2), Sr.Sn (Round - 1) (X) (W2))))
                and then
                (for all W2 in W .. 7 =>
                   CV.Same_Value
                     (B (I) (W2), Sr.Sn (Round - 1) (I) (W2)))
                and then
                (if E.St = CE.Running then
                   (for all J in SC.Sel_Index =>
                      SC.Sel_Ok (Rd.Sel (J), J, Rd.Am, Cx)
                      and then CV.Same_Value
                                 (Is_Amount (J), SC.Sel_Out (Rd.Sel (J)))))),
           Post =>
             (Proof_Only =>
                Ok (Cx, K) and then Wit (Cx, K)
                and then Kept (E.St'Old) and then CV.Valid (Rs)
                and then
                (if E.St = CE.Running then
                   Cell_At
                     (Nc, Rd.Sel, Sr.Sn (Round - 1), Rows, N, First, Sh, I,
                      W, Cx)
                   and then CV.Same_Value (Rs, SC.Out_Of (Nc))));

      procedure Shift_Cell
        (I : Natural; W : Byte_Bit; Round : Sh_Round; Rs : out Value)
      is
         pragma Annotate
           (GNATprove, Hide_Info, "Expression_Function_Body", Round_Ok);
         pragma Annotate
           (GNATprove, Hide_Info, "Expression_Function_Body", CH.Xor_Ok);
         pragma Annotate
           (GNATprove, Hide_Info, "Expression_Function_Body", CH.And_Ok);
         pragma Annotate
           (GNATprove, Hide_Info, "Expression_Function_Body", CE.Place_Ok);
         pragma Annotate
           (GNATprove, Hide_Info, "Expression_Function_Body", Sh_Srcs);
         pragma Annotate
           (GNATprove, Hide_Info, "Expression_Function_Body", Sh_Sel_Values);
         Pr, S : Value;
         Prs : SC.Prods := [others => CE.No_Times] with Ghost => Proof_Only;
         Pvs : SC.Sel_Values := [others => CV.Zero_Value]
         with Ghost => Proof_Only;
         Xs  : SC.Sel_Values := [others => CV.Zero_Value]
         with Ghost => Proof_Only;
         Sms : SC.Sums := [others => CV.Zero_Value] with Ghost => Proof_Only;
      begin
         Rs := CV.Zero_Value;
         for J in 0 .. 7 loop
            Xs (J) := Src (I + J * Sh, W);
            Lemma_Same_Value_Refl (Xs (J));
            pragma Assert
              (Proof_Only =>
                 CV.Same_Value
                   (Xs (J),
                    Sh_Src (Sr.Sn (Round - 1), Rows, N, First,
                            I + J * Sh, W)));
            Gd.Times (Cx, K, Is_Amount (J), Src (I + J * Sh, W), Pr);
            Prs (J) := CE.Last_Times;
            Pvs (J) := Pr;
            if E.St = CE.Running then
               Lemma_And_Intro
                 (Prs (J), Is_Amount (J), Xs (J), Pvs (J), Cx);
            end if;
            Sms (J) := Rs;
            Gd.Lor_Exclusive (Cx, K, Rs, Pr, S);
            Rs := S;
            pragma Loop_Invariant
              (Proof_Only =>
                 Ok (Cx, K) and then Wit (Cx, K)
                 and then Kept (E.St'Loop_Entry)
                 and then CV.Valid (Rs));
            pragma Loop_Invariant
              (Proof_Only =>
                 B /= null and then B'First = 0
                 and then B'Last = Rows - 1
                 and then All_Valid (B.all));
            pragma Loop_Invariant
              (Proof_Only =>
                 CV.Same_Value (Sms (0), CV.Zero_Value)
                 and then
                 (for all J2 in 0 .. J =>
                    CV.Same_Value
                      (Xs (J2),
                       Sh_Src (Sr.Sn (Round - 1), Rows, N, First,
                               I + J2 * Sh, W))));
            pragma Loop_Invariant
              (Proof_Only =>
                 (if E.St = CE.Running then
                    (for all J2 in 0 .. J =>
                       CH.And_Ok (Prs (J2), Is_Amount (J2), Xs (J2),
                                  Pvs (J2), Cx))
                    and then
                    (for all J2 in 0 .. J - 1 =>
                       CH.Xor_Ok (Sms (J2), Pvs (J2), Sms (J2 + 1)))
                    and then CH.Xor_Ok (Sms (J), Pvs (J), Rs)));
         end loop;
         Sms (8) := Rs;
         Nc := SC.Make_Cell (Prs, Pvs, Sms);
         if E.St = CE.Running then
            SC.Lemma_Make_Cell
              (Prs, Pvs, Sms, SC.Sel_Values (Is_Amount), Xs, Cx);
            Lemma_Sels_Same (SC.Sel_Values (Is_Amount), Rd.Sel);
            Lemma_Srcs_Same
              (Xs, Sr.Sn (Round - 1), Rows, N, First, Sh, I, W);
            SC.Lemma_Cell_Cong
              (Nc, SC.Sel_Values (Is_Amount), Xs,
               Sh_Sel_Values (Rd.Sel),
               Sh_Srcs (Sr.Sn (Round - 1), Rows, N, First, Sh, I, W),
               Cx);
         end if;
      end Shift_Cell;

      --  The rows of a round: the cells below Count + Sh and N (really_shift,
      --  408 to 420). The rows above are kept.
      procedure Shift_Rows (Round : Sh_Round)
      with Pre  =>
             (Proof_Only =>
                Ok (Cx, K) and then Wit (Cx, K)
                and then All_Valid (Is_Amount)
                and then B /= null and then B'First = 0
                and then B'Last = Rows - 1 and then All_Valid (B.all)
                and then Count <= 1024 and then N <= 4096
                and then First <= Natural'Last - 8 * 4096
                and then Rows = Sh_Rows (Count, N) and then Rows <= 1536
                and then Sh = Sh_Of (Round)
                and then
                (for all X in 0 .. Rows - 1 =>
                   (for all W2 in Byte_Bit =>
                      CV.Same_Value
                        (B (X) (W2), Sr.Sn (Round - 1) (X) (W2))))
                and then
                (if E.St = CE.Running then
                   (for all J in SC.Sel_Index =>
                      SC.Sel_Ok (Rd.Sel (J), J, Rd.Am, Cx)
                      and then CV.Same_Value
                                 (Is_Amount (J), SC.Sel_Out (Rd.Sel (J)))))),
           Post =>
             (Proof_Only =>
                Ok (Cx, K) and then Wit (Cx, K)
                and then Kept (E.St'Old)
                and then B /= null and then B'First = 0
                and then B'Last = Rows - 1 and then All_Valid (B.all)
                and then
                (for all X in Natural'Min (N, Count + Sh) .. Rows - 1 =>
                   (for all W2 in Byte_Bit =>
                      CV.Same_Value
                        (B (X) (W2), Sr.Sn (Round - 1) (X) (W2))))
                and then
                (if E.St = CE.Running then
                   (for all I2 in 0 .. Natural'Min (N, Count + Sh) - 1 =>
                      (for all W2 in Byte_Bit =>
                         Cell_At
                           (Cl (I2, W2), Rd.Sel, Sr.Sn (Round - 1), Rows, N,
                            First, Sh, I2, W2, Cx)))
                   and then
                   (for all I2 in 0 .. Natural'Min (N, Count + Sh) - 1 =>
                      (for all W2 in Byte_Bit =>
                         CV.Same_Value
                           (B (I2) (W2), SC.Out_Of (Cl (I2, W2)))))));

      procedure Shift_Rows (Round : Sh_Round) is
         pragma Annotate
           (GNATprove, Hide_Info, "Expression_Function_Body", Round_Ok);
         pragma Annotate
           (GNATprove, Hide_Info, "Expression_Function_Body", CH.Xor_Ok);
         pragma Annotate
           (GNATprove, Hide_Info, "Expression_Function_Body", CH.And_Ok);
         pragma Annotate
           (GNATprove, Hide_Info, "Expression_Function_Body", CE.Place_Ok);
         pragma Annotate
           (GNATprove, Hide_Info, "Expression_Function_Body", Sh_Srcs);
         pragma Annotate
           (GNATprove, Hide_Info, "Expression_Function_Body", Sh_Sel_Values);
         pragma Annotate
           (GNATprove, Hide_Info, "Expression_Function_Body", Cell_At);
         pragma Annotate
           (GNATprove, Hide_Info, "Expression_Function_Body", CV.Same_Value);
         R : Value;
      begin
         for I in 0 .. Natural'Min (N, Count + Sh) - 1 loop
            for W in Byte_Bits'Range loop
               Shift_Cell (I, W, Round, R);
               Cl (I, W) := Nc;
               B (I) (W) := R;
               pragma Loop_Invariant
                 (Proof_Only =>
                    Ok (Cx, K) and then Wit (Cx, K)
                    and then Kept (E.St'Loop_Entry));
               pragma Loop_Invariant
                 (Proof_Only =>
                    B /= null and then B'First = 0 and then B'Last = Rows - 1
                    and then All_Valid (B.all));
               pragma Loop_Invariant
                 (Proof_Only =>
                    (for all X in I + 1 .. Rows - 1 =>
                       (for all W2 in Byte_Bit =>
                          CV.Same_Value
                            (B (X) (W2), Sr.Sn (Round - 1) (X) (W2))))
                    and then
                    (for all W2 in W + 1 .. 7 =>
                       CV.Same_Value
                         (B (I) (W2), Sr.Sn (Round - 1) (I) (W2))));
               pragma Loop_Invariant
                 (Proof_Only =>
                    (if E.St = CE.Running then
                       (for all J in SC.Sel_Index =>
                          SC.Sel_Ok (Rd.Sel (J), J, Rd.Am, Cx)
                          and then CV.Same_Value
                                     (Is_Amount (J), SC.Sel_Out (Rd.Sel (J))))
                       and then
                       (for all I2 in 0 .. I - 1 =>
                          (for all W2 in Byte_Bit =>
                             Cell_At
                               (Cl (I2, W2), Rd.Sel, Sr.Sn (Round - 1), Rows,
                                N, First, Sh, I2, W2, Cx)
                             and then CV.Same_Value
                                        (B (I2) (W2),
                                         SC.Out_Of (Cl (I2, W2)))))
                       and then
                       (for all W2 in 0 .. W =>
                          Cell_At
                            (Cl (I, W2), Rd.Sel, Sr.Sn (Round - 1), Rows, N,
                             First, Sh, I, W2, Cx)
                          and then CV.Same_Value
                                     (B (I) (W2),
                                      SC.Out_Of (Cl (I, W2))))));
            end loop;
            pragma Loop_Invariant
              (Proof_Only =>
                 Ok (Cx, K) and then Wit (Cx, K)
                 and then Kept (E.St'Loop_Entry));
            pragma Loop_Invariant
              (Proof_Only =>
                 B /= null and then B'First = 0 and then B'Last = Rows - 1
                 and then All_Valid (B.all));
            pragma Loop_Invariant
              (Proof_Only =>
                 (for all X in I + 1 .. Rows - 1 =>
                    (for all W2 in Byte_Bit =>
                       CV.Same_Value
                         (B (X) (W2), Sr.Sn (Round - 1) (X) (W2)))));
            pragma Loop_Invariant
              (Proof_Only =>
                 (if E.St = CE.Running then
                    (for all J in SC.Sel_Index =>
                       SC.Sel_Ok (Rd.Sel (J), J, Rd.Am, Cx)
                       and then CV.Same_Value
                                  (Is_Amount (J), SC.Sel_Out (Rd.Sel (J))))
                    and then
                    (for all I2 in 0 .. I =>
                       (for all W2 in Byte_Bit =>
                          Cell_At
                            (Cl (I2, W2), Rd.Sel, Sr.Sn (Round - 1), Rows,
                             N, First, Sh, I2, W2, Cx)
                          and then CV.Same_Value
                                     (B (I2) (W2),
                                      SC.Out_Of (Cl (I2, W2)))))));
         end loop;
      end Shift_Rows;

      --  The round's record from what Shift_Rows gives, in a context of
      --  its own: the cells in Cl, the table in B, then in Sr.Sn (Round).
      procedure Round_Intro (Round : Sh_Round; Prev : Sh_Table)
      with Ghost => Proof_Only,
           Pre  =>
             CE.Context_Ok (Cx) and then Count <= 1024 and then N <= 4096
             and then First <= Natural'Last - 8 * 4096
             and then Rows = Sh_Rows (Count, N) and then Rows <= 1536
             and then Sh = Sh_Of (Round)
             and then Natural'Min (N, Count + Sh) = Sh_Lim (Round, Count, N)
             and then B /= null and then B'First = 0
             and then B'Last = Rows - 1
             and then Rd.Cells = Cl
             and then
             (for all J in SC.Sel_Index =>
                SC.Sel_Ok (Rd.Sel (J), J, Rd.Am, Cx))
             and then
             (for all X in 0 .. Rows - 1 =>
                (for all W2 in Byte_Bit =>
                   CV."=" (Sr.Sn (Round) (X) (W2), B (X) (W2))))
             and then
             (for all I2 in 0 .. Natural'Min (N, Count + Sh) - 1 =>
                (for all W2 in Byte_Bit =>
                   Cell_At
                     (Cl (I2, W2), Rd.Sel, Prev, Rows, N,
                      First, Sh, I2, W2, Cx)))
             and then
             (for all I2 in 0 .. Natural'Min (N, Count + Sh) - 1 =>
                (for all W2 in Byte_Bit =>
                   CV.Same_Value
                     (B (I2) (W2), SC.Out_Of (Cl (I2, W2)))))
             and then
             (for all X in Natural'Min (N, Count + Sh) .. Rows - 1 =>
                (for all W2 in Byte_Bit =>
                   CV.Same_Value (B (X) (W2), Prev (X) (W2)))),
           Post =>
             Round_Ok
               (Rd, Round, Prev, Sr.Sn (Round), Count, N, First,
                Cx);

      procedure Round_Intro (Round : Sh_Round; Prev : Sh_Table) is
         pragma Annotate
           (GNATprove, Hide_Info, "Expression_Function_Body", Round_Ok);
         pragma Annotate
           (GNATprove, Hide_Info, "Expression_Function_Body", Sh_Srcs);
         pragma Annotate
           (GNATprove, Hide_Info, "Expression_Function_Body", Sh_Sel_Values);
         pragma Annotate
           (GNATprove, Hide_Info, "Expression_Function_Body", Cell_At);
         pragma Annotate
           (GNATprove, Hide_Info, "Expression_Function_Body", CV.Same_Value);
         Lim : constant Natural := Sh_Lim (Round, Count, N);
      begin
         pragma Assert
           (for all I2 in 0 .. Lim - 1 =>
              (for all W2 in Byte_Bit =>
                 Cell_At
                   (Rd.Cells (I2, W2), Rd.Sel, Prev,
                    Sh_Rows (Count, N), N, First, Sh_Of (Round), I2, W2,
                    Cx)));
         --  The rows the round writes: the table's bit is the cell's
         --  output, through B.
         for I2 in 0 .. Lim - 1 loop
            for W2 in Byte_Bit loop
               Lemma_Same_Value_Eq (Sr.Sn (Round) (I2) (W2), B (I2) (W2));
               CV.Lemma_Same_Value_Trans
                 (Sr.Sn (Round) (I2) (W2), B (I2) (W2),
                  SC.Out_Of (Cl (I2, W2)));
               pragma Loop_Invariant
                 (for all W3 in 0 .. W2 =>
                    CV.Same_Value
                      (Sr.Sn (Round) (I2) (W3), SC.Out_Of (Cl (I2, W3))));
            end loop;
            pragma Loop_Invariant
              (for all I3 in 0 .. I2 =>
                 (for all W3 in Byte_Bit =>
                    CV.Same_Value
                      (Sr.Sn (Round) (I3) (W3), SC.Out_Of (Cl (I3, W3)))));
         end loop;
         pragma Assert
           (for all I2 in 0 .. Lim - 1 =>
              (for all W2 in Byte_Bit =>
                 CV.Same_Value
                   (Sr.Sn (Round) (I2) (W2), SC.Out_Of (Rd.Cells (I2, W2)))));
         --  The rows it keeps.
         for I2 in Lim .. Rows - 1 loop
            for W2 in Byte_Bit loop
               Lemma_Same_Value_Eq (Sr.Sn (Round) (I2) (W2), B (I2) (W2));
               CV.Lemma_Same_Value_Trans
                 (Sr.Sn (Round) (I2) (W2), B (I2) (W2),
                  Prev (I2) (W2));
               pragma Loop_Invariant
                 (for all W3 in 0 .. W2 =>
                    CV.Same_Value
                      (Sr.Sn (Round) (I2) (W3), Prev (I2) (W3)));
            end loop;
            pragma Loop_Invariant
              (for all I3 in Lim .. I2 =>
                 (for all W3 in Byte_Bit =>
                    CV.Same_Value
                      (Sr.Sn (Round) (I3) (W3),
                       Prev (I3) (W3))));
         end loop;
         Lemma_Round_Intro
           (Rd, Round, Prev, Sr.Sn (Round), Count, N, First, Cx);
      end Round_Intro;


   begin
      B := new Byte_Table'
        (for I in 0 .. Rows - 1 =>
           [for W in Byte_Bits'Range => Sh_Init (N, First, I, W)]);
      pragma Assert
        (Proof_Only =>
           (for all I in 0 .. Rows - 1 =>
              (for all W in Byte_Bits'Range =>
                 CV.Valid (Sh_Init (N, First, I, W)))));
      Sr.Sn (0) := To_Sh (B.all);
      Lemma_Sh_Refl (Sr.Sn (0), Rows);
      --  ceil (12 / 4) = 3 bits a round, from the top: the amount's
      --  bits Lo to Lo + 2, a shift of 2 ** Lo (238 to 246).
      for Round in 1 .. 4 loop
         Lo := 12 - 3 * Round;
         Sh := (case Round is
                   when 1 => 2 ** 9, when 2 => 2 ** 6,
                   when 3 => 2 ** 3, when 4 => 2 ** 0);
         pragma Assert (Proof_Only => Lo = Sh_Lo (Round)
                                      and then Sh = Sh_Of (Round));
         Am := [for J in 0 .. 2 => Amount (Lo + J)];
         Rd := No_Sh_Round_Rec;
         Rd.Am := Am;
         for J in 0 .. 2 loop
            Lemma_Same_Value_Refl (Am (J));
            pragma Loop_Invariant
              (Proof_Only =>
                 (for all J2 in 0 .. J =>
                    CV.Same_Value (Rd.Am (J2), Amount (Lo + J2))));
         end loop;
         --  shift_step, 310 to 315: whether those bits are J.
         for J in 0 .. 7 loop
            Gd.Vbit (Unsigned_64 (J), Cs);
            Gd.Eq_Reduce (Cx, K, 0, 3, Cs, Am, Is_Amount (J));
            Rd.Sel (J) := SC.Make_Sel (Cs, Gd.Last_Eq, Is_Amount (J));
            if E.St = CE.Running then
               SC.Lemma_Make_Sel
                 (Cs, Gd.Last_Eq, Is_Amount (J), J, Rd.Am, Cx);
            end if;
            pragma Loop_Invariant
              (Proof_Only =>
                 Ok (Cx, K) and then Wit (Cx, K)
                 and then Kept (E.St'Loop_Entry)
                 and then All_Valid (Is_Amount) and then All_Valid (Am));
            pragma Loop_Invariant
              (Proof_Only =>
                 B /= null and then B'First = 0 and then B'Last = Rows - 1
                 and then All_Valid (B.all));
            pragma Loop_Invariant
              (Proof_Only =>
                 (for all J2 in 0 .. 2 =>
                    CV.Same_Value (Rd.Am (J2), Amount (Lo + J2))));
            pragma Loop_Invariant
              (Proof_Only =>
                 (if E.St = CE.Running then
                    (for all J2 in 0 .. J =>
                       SC.Sel_Ok (Rd.Sel (J2), J2, Rd.Am, Cx)
                       and then CV.Same_Value
                                  (Is_Amount (J2),
                                   SC.Sel_Out (Rd.Sel (J2))))));
         end loop;
         --  really_shift, 408 to 420. Prev is the table before the
         --  round, named so that the facts of Shift_Rows reach
         --  Round_Intro as they are stated.
         Prev := Sr.Sn (Round - 1);
         Shift_Rows (Round);
         Sr.Sn (Round) := To_Sh (B.all);
         Lemma_Sh_Refl (Sr.Sn (Round), Rows);
         Rd.Cells := Cl;
         pragma Assert
           (Proof_Only =>
              Rows = Sh_Rows (Count, N) and then Sh = Sh_Of (Round)
              and then Natural'Min (N, Count + Sh) = Sh_Lim (Round, Count, N));
         if E.St = CE.Running then
            Round_Intro (Round, Prev);
         end if;
         Sr.Rd (Round) := Rd;
         pragma Loop_Invariant
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K)
              and then Kept (E.St'Loop_Entry)
              and then All_Valid (Is_Amount));
         pragma Loop_Invariant
           (Proof_Only =>
              B /= null and then B'First = 0 and then B'Last = Rows - 1
              and then All_Valid (B.all));
         pragma Loop_Invariant
           (Proof_Only =>
              (for all X in 0 .. Rows - 1 =>
                 (for all W in Byte_Bit =>
                    CV.Same_Value (B (X) (W), Sr.Sn (Round) (X) (W))))
              and then
              (for all I in 0 .. Rows - 1 =>
                 (for all W in Byte_Bit =>
                    CV.Same_Value
                      (Sr.Sn (0) (I) (W), Sh_Init (N, First, I, W)))));
         pragma Loop_Invariant
           (Proof_Only =>
              (for all R2 in 1 .. Round =>
                 (for all J in 0 .. 2 =>
                    CV.Same_Value
                      (Sr.Rd (R2).Am (J), Amount (Sh_Lo (R2) + J)))));
         pragma Loop_Invariant
           (Proof_Only =>
              (if E.St = CE.Running then
                 (for all R2 in 1 .. Round =>
                    Round_Ok (Sr.Rd (R2), R2, Sr.Sn (R2 - 1), Sr.Sn (R2),
                              Count, N, First, Cx))));
      end loop;
      Last_Shift := Sr;
   end Shift;

   ---------------------
   -- Assert_Bytes_At --
   ---------------------

   procedure Assert_Bytes_At
     (Cx : CE.Context; K : CC.Certificate;
      B : Byte_Table; From : Natural; Want : Byte_List)
   is
      pragma Annotate
        (GNATprove, Hide_Info, "Expression_Function_Body", CH.AEq_Ok);
      Ar : Ab_Recs := No_Ab_Recs with Ghost => Proof_Only;
   begin
      for I in Want'Range loop
         for T in Byte_Bits'Range loop
            Gd.Assert_Eq (Cx, K, B (From + I) (T), Pat_Bit (Want (I), T));
            Ar (I, T) := Gd.Last_AEq;
            pragma Loop_Invariant
              (Proof_Only =>
                 Ok (Cx, K) and then Wit (Cx, K)
                 and then Kept (E.St'Loop_Entry));
            pragma Loop_Invariant
              (Proof_Only =>
                 (if E.St = CE.Running then
                    (for all I2 in 0 .. I - 1 =>
                       (for all T2 in Byte_Bit =>
                          CH.AEq_Ok (Ar (I2, T2), B (From + I2) (T2),
                                     Pat_Bit (Want (I2), T2), Cx)))
                    and then
                    (for all T2 in 0 .. T =>
                       CH.AEq_Ok (Ar (I, T2), B (From + I) (T2),
                                  Pat_Bit (Want (I), T2), Cx))));
         end loop;
         pragma Loop_Invariant
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K)
              and then Kept (E.St'Loop_Entry));
         pragma Loop_Invariant
           (Proof_Only =>
              (if E.St = CE.Running then
                 (for all I2 in 0 .. I =>
                    (for all T2 in Byte_Bit =>
                       CH.AEq_Ok (Ar (I2, T2), B (From + I2) (T2),
                                  Pat_Bit (Want (I2), T2), Cx)))));
      end loop;
      Last_Bytes := Ar;
   end Assert_Bytes_At;

   -------------------
   -- Decode_One_V8 --
   -------------------

   procedure Decode_One_V8
     (Cx : CE.Context; K : CC.Certificate;
      V : Byte_Bits; F : out Cbor_Fields)
   is
      Count : constant Bit_Vector (0 .. 4) := V (0 .. 4);
      Typ   : constant Bit_Vector (0 .. 2) := [for J in 0 .. 2 => V (5 + J)];
      Atomp, Stringp, Itemsp, Specialp, Tagp : Value;
      Count0_23, Count24_27, Count20_23, Simple_Specialp : Value;
      Count0_24, Atom_Or_Tag, Good_Count, Invalid_Special : Value;
      T, U : Value;
   begin
      for J in Byte_Bits'Range loop
         Gd.Assert_Is_Bit (Cx, K, V (J));
      end loop;
      Veqmask (Cx, K, Typ, 2#110#, 2#000#, Atomp);
      Veqmask (Cx, K, Typ, 2#110#, 2#010#, Stringp);
      Veqmask (Cx, K, Typ, 2#110#, 2#100#, Itemsp);
      Veq (Cx, K, Typ, 7, Specialp);
      Veq (Cx, K, Typ, 6, Tagp);
      Veqmask (Cx, K, Count, 2#11000#, 2#11000#, T);
      Gd.Lnot (Cx, K, T, Count0_23);
      Veqmask (Cx, K, Count, 2#11100#, 2#11000#, Count24_27);
      Veq (Cx, K, Count, 24, F.Count24);
      Veq (Cx, K, Count, 25, F.Count25);
      Veq (Cx, K, Count, 26, F.Count26);
      Veq (Cx, K, Count, 27, F.Count27);
      Veqmask (Cx, K, Count, 2#11100#, 2#10100#, Count20_23);
      Gd.Land (Cx, K, Specialp, Count20_23, Simple_Specialp);
      Veqmask (Cx, K, V, 2#1101_1111#, 2#0101_1000#, F.Length_Plus_Next);
      Gd.Lor_Exclusive (Cx, K, F.Count24, Count0_23, Count0_24);
      Gd.Lor_Exclusive (Cx, K, Atomp, Tagp, Atom_Or_Tag);
      Gd.Land (Cx, K, Atom_Or_Tag, Count24_27, T);
      Gd.Lor (Cx, K, Count0_24, T, Good_Count);
      Place (Cx, K, Good_Count);
      Gd.Lnot (Cx, K, Simple_Specialp, T);
      Gd.Land (Cx, K, Specialp, T, Invalid_Special);
      Gd.Lnot (Cx, K, Good_Count, U);
      Gd.Lor (Cx, K, Invalid_Special, U, F.Invalid);
      Place (Cx, K, F.Invalid);
   end Decode_One_V8;

   -----------------------
   -- Check_Cbor_Length --
   -----------------------

   procedure Check_Cbor_Length
     (Cx : CE.Context; K : CC.Certificate;
      B : in out Byte_Table; Len : in out Len_Bits; H : Natural;
      Atom : Boolean)
   is
      F          : Cbor_Fields;
      L1, L2, Kl : Len_Bits := [others => CV.Zero_Value];
      V1, V2, Vl : Len_Bits;
      T          : Value;
   begin
      --  A place: the bits of the head and of the byte after it, and
      --  the field's length, where the function takes them.
      for Q in H .. H + 1 loop
         for J in Byte_Bits'Range loop
            T := B (Q) (J);
            Place (Cx, K, T);
            B (Q) (J) := T;
            pragma Loop_Invariant
              (Proof_Only =>
                 Ok (Cx, K) and then Wit (Cx, K)
                 and then Kept (E.St'Loop_Entry)
                 and then All_Valid (B));
         end loop;
         pragma Loop_Invariant
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K)
              and then Kept (E.St'Loop_Entry)
              and then All_Valid (B));
      end loop;
      for J in Len_Bits'Range loop
         T := Len (J);
         Place (Cx, K, T);
         Len (J) := T;
         pragma Loop_Invariant
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K)
              and then Kept (E.St'Loop_Entry)
              and then All_Valid (Len));
      end loop;
      Decode_One_V8 (Cx, K, B (H), F);
      Gd.Assert0 (Cx, K, F.Invalid);
      if not Atom then
         for J in 0 .. 7 loop
            Mux (Cx, K, F.Length_Plus_Next, B (H + 1) (J),
                 (if J < 5 then B (H) (J) else Bit (False)), L1 (J));
            pragma Loop_Invariant
              (Proof_Only =>
                 Ok (Cx, K) and then Wit (Cx, K)
                 and then Kept (E.St'Loop_Entry)
                 and then All_Valid (L1));
         end loop;
         Gd.Vbit (2, V2);
         Gd.Vbit (1, V1);
         Vmux (Cx, K, F.Length_Plus_Next, V2, V1, L2);
      else
         Gd.Assert0 (Cx, K, F.Count27);
         L2 (2) := F.Count26;
         Gd.Lor (Cx, K, F.Count24, F.Count25, T);
         Place (Cx, K, T);
         L2 (1) := T;
         Gd.Lnot (Cx, K, F.Count24, L2 (0));
      end if;
      Gd.Vbit (Unsigned_64 (H), Kl);
      Vadd (Cx, K, L1, L2, Vl);
      Assert_Sum (Cx, K, Len, Kl, Vl);
   end Check_Cbor_Length;

   ----------------
   -- Verify_Mac --
   ----------------

   procedure Verify_Mac
     (Cx : CE.Context; K : CC.Certificate;
      Mac0, Mac1, Av, Pad0, Pad1 : Value; First : Natural)
   is
      Mm, S, T, Key, Got : Value;
      Pw : GF2_128.Element;
   begin
      for I in 0 .. 1 loop
         --  pack, 178 to 186: the sum of x ** J times bit J.
         Mm := CV.Zero_Value;
         Pw := GF2_128.One;
         for J in 0 .. 127 loop
            Gd.Scale (Cx, K, Pw, Var (First + 128 * I + J), S);
            Gd.Add (Cx, K, Mm, S, T);
            Mm := T;
            Pw := GF2_128.Xtime (Pw);
            pragma Loop_Invariant
              (Proof_Only =>
                 Ok (Cx, K) and then Wit (Cx, K)
                 and then Kept (E.St'Loop_Entry)
                 and then CV.Valid (Mm));
         end loop;
         Gd.Add (Cx, K, Av, (if I = 0 then Pad0 else Pad1), Key);
         Gd.Times (Cx, K, Key, Mm, Got);
         Gd.Assert_Eq (Cx, K, (if I = 0 then Mac0 else Mac1), Got);
         pragma Loop_Invariant
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K)
              and then Kept (E.St'Loop_Entry));
      end loop;
   end Verify_Mac;

end Catalogue_Mso.Templates;
