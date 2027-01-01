--  Sig_Templates_KAT_Cases: the cases of Sig_Templates_KAT (see there).
--  A unit of its own so that its values, 82 KB each, live on the stack
--  of Sig_Templates_KAT's task rather than on the main stack.

pragma SPARK_Mode (Off);

with Ada.Command_Line;
with Ada.Unchecked_Deallocation;
with Ada.Exceptions;
with Ada.Text_IO;
with Interfaces;    use Interfaces;
with Bytes;         use Bytes;
with P256_Field;
with Circuit_Status;
with Circuit_Certificates;
with Circuit_Reader_P256;
with Sumcheck_Algebra_P256;
with Catalogue_Forms_P256;
with Catalogue_Unfolding_P256;
with Catalogue_Engine_P256;
with Catalogue_Values_P256;
with Catalogue_Values_P256_Narrow;
with Catalogue_Sig;
with Catalogue_Sig.Templates;

procedure Sig_Templates_KAT_Cases is

   package TIO renames Ada.Text_IO;
   package SA renames Sumcheck_Algebra_P256;
   package CR renames Circuit_Reader_P256;
   package CC renames Circuit_Certificates;
   package CF renames Catalogue_Forms_P256;
   package CE renames Catalogue_Engine_P256;
   package CV renames Catalogue_Values_P256;
   package CN renames Catalogue_Values_P256_Narrow;
   package CS renames Catalogue_Sig;

   use type Circuit_Status.Status;
   use type CC.Status;
   use type CF.Forms_Status;
   use type CE.Status;

   Default_Path : constant String := "tests/vectors/sig_templates.txt";

   Passed : Natural := 0;
   Failed : Natural := 0;

   procedure Check (Ok : Boolean; Msg : String) is
   begin
      if Ok then
         Passed := Passed + 1;
      else
         Failed := Failed + 1;
         TIO.Put_Line ("FAIL: " & Msg);
      end if;
   end Check;

   -------------------------------------------------------------------
   --  Field elements
   -------------------------------------------------------------------

   subtype Element is SA.Element;

   function "+" (A, B : Element) return Element renames SA."+";
   function "*" (A, B : Element) return Element renames SA."*";

   function Int (N : Integer) return Element is
     (if N >= 0 then P256_Field.Of_Natural (N)
      else SA.Neg (P256_Field.Of_Natural (-N)));

   --  N / D in the field.
   function Frac (N : Integer; D : Positive) return Element is
     (Int (N) * P256_Field.Inv (Int (D)));

   --  Equal values: compared in canonical form, as the library requires
   --  (P256_Field: never through the limbs).
   function Same (A, B : Element) return Boolean is
     (P256_Field."=" (P256_Field.To_Canonical (A),
                      P256_Field.To_Canonical (B)));

   -------------------------------------------------------------------
   --  Reading the vector file
   -------------------------------------------------------------------

   function From_Hex (S : String) return Byte_Array is
      function Digit (C : Character) return Unsigned_8 is
        (case C is
            when '0' .. '9' => Character'Pos (C) - Character'Pos ('0'),
            when 'a' .. 'f' => Character'Pos (C) - Character'Pos ('a') + 10,
            when others     => raise Program_Error with "bad hex digit");
      R : Byte_Array (0 .. S'Length / 2 - 1);
   begin
      for I in R'Range loop
         R (I) := Shift_Left (Digit (S (S'First + 2 * I)), 4)
                  or Digit (S (S'First + 2 * I + 1));
      end loop;
      return R;
   end From_Hex;

   --  Word N (from 1) of the blank-separated line L, "" when it has fewer.
   function Word (L : String; N : Positive) return String is
      I : Natural := L'First;
      K : Natural := 0;
      J : Natural;
   begin
      loop
         while I <= L'Last and then L (I) = ' ' loop
            I := I + 1;
         end loop;
         exit when I > L'Last;
         J := I;
         while J <= L'Last and then L (J) /= ' ' loop
            J := J + 1;
         end loop;
         K := K + 1;
         if K = N then
            return L (I .. J - 1);
         end if;
         I := J;
      end loop;
      return "";
   end Word;

   P      : CR.Packed_Access;
   Honest : CC.Cert_Access;

   type Binding_List is array (Positive range <>) of CC.Binding;
   type Term_List is array (Positive range <>) of CC.Term_Ref;

   --  The honest certificate's walk with the section given.
   function With_Section
     (B : Binding_List; T : Term_List) return CC.Certificate
   is
      K : CC.Certificate
        (NL => Honest.NL, NW => Honest.NW, NB => B'Length, NA => T'Length);
   begin
      K.Circuit_Id := Honest.Circuit_Id;
      K.Layers := Honest.Layers;
      K.Counts := Honest.Counts;
      for I in B'Range loop
         K.Bindings (I - B'First + 1) := B (I);
      end loop;
      for I in T'Range loop
         K.Asserts (I - T'First + 1) := T (I);
      end loop;
      return K;
   end With_Section;

   -------------------------------------------------------------------
   --  The values of the variables, from the walk's forms
   -------------------------------------------------------------------

   Max_Var : constant := 4_096;
   type Var_Values is array (0 .. Max_Var) of Element;

   --  The inputs x1 .. x28 (variables 1 .. 28).
   type Input_Values is array (1 .. 28) of Element;

   --  Every variable's value: one, the inputs, then each declared
   --  variable First + K, the sum of its slots (A, B, C) as C A B, 0
   --  standing for one (Catalogue_Unfolding: Start (K) .. Start (K + 1)
   --  - 1 are its slots, offsets into Pool from 0).
   procedure Eval_Vars
     (Cx : CE.Context; X : Input_Values; V : out Var_Values)
   is
      S : Element;
   begin
      V := [others => SA.Zero];
      V (0) := SA.One;
      for I in X'Range loop
         V (I) := X (I);
      end loop;
      for K in Cx.Start'First .. Cx.Start'Last - 1 loop
         S := SA.Zero;
         for J in Cx.Start (K) .. Cx.Start (K + 1) - 1 loop
            declare
               Sl : constant CS.CP.Slot := Cx.Pool (J + 1);
            begin
               if Sl.A > Max_Var or else Sl.B > Max_Var
                 or else Sl.A >= Cx.First + K or else Sl.B >= Cx.First + K
               then
                  raise Program_Error with "a slot beyond its variable";
               end if;
               S := S + Sl.C * V (Sl.A) * V (Sl.B);
            end;
         end loop;
         if Cx.First + K > Max_Var then
            raise Program_Error with "more variables than Max_Var";
         end if;
         V (Cx.First + K) := S;
      end loop;
   end Eval_Vars;

   function Eval (A : CV.Value; V : Var_Values) return Element is
      S, M : Element := SA.Zero;
   begin
      for I in 1 .. A.N loop
         M := A.T (I).C;
         for J in 1 .. A.T (I).M.D loop
            M := M * V (A.T (I).M.V (J));
         end loop;
         S := S + M;
      end loop;
      return S;
   end Eval;

   function Eval (A : CN.Value; V : Var_Values) return Element is
     (Eval (CS.Widen (A), V));

   function Bit (B : Boolean) return Element is
     (if B then SA.One else SA.Zero);

   --  A deterministic sample of assignments for the larger cases.
   Seed : Unsigned_32 := 12345;
   function Next_Bits return Unsigned_32 is
   begin
      Seed := Seed * 1_103_515_245 + 12_345;
      return Shift_Right (Seed, 8);
   end Next_Bits;

   -------------------------------------------------------------------
   --  The scenarios: the same sequences as the generator's
   -------------------------------------------------------------------

   --  The plucker's coefficients over P-256 (bit_plucker.h, points -3,
   --  -1, 1, 3): P0 = 1/2 - 7/12 x + 1/12 x^3,
   --  P1 = 1/2 + 13/24 x - 1/24 x^3.
   function Pluck_Coefs return CS.Pluck_Table is
     ([0 => [Frac (1, 2), Frac (-7, 12), SA.Zero, Frac (1, 12)],
       1 => [Frac (1, 2), Frac (13, 24), SA.Zero, Frac (-1, 24)]]);

   --  The tables Build allocates, freed after each scenario: a pool of
   --  forms over P-256 is about 20 MB.
   procedure Free is new Ada.Unchecked_Deallocation
     (Catalogue_Unfolding_P256.Slot_Pool, CF.Pool_Access);
   procedure Free is new Ada.Unchecked_Deallocation
     (Catalogue_Unfolding_P256.Start_Array, CF.Start_Access);
   procedure Free is new Ada.Unchecked_Deallocation
     (CF.Assert_Table, CF.Assert_Access);

   --  Runs scenario Name on certificate K; St and Read as the engine
   --  gives them. When the run passes, checks its results (Msg names
   --  the case).
   procedure Scenario
     (Name : String; K : CC.Certificate; Msg : String;
      St : out CE.Status; Read : out Boolean)
   is
      Pool    : CF.Pool_Access;
      Start   : CF.Start_Access;
      Asserts : CF.Assert_Access;
      FSt     : CF.Forms_Status;
      E       : CE.Engine;
   begin
      Read := False;
      CF.Build (P.all, K, Pool, Start, Asserts, FSt);
      if FSt /= CF.Built then
         raise Program_Error with "s1: the build of its forms";
      end if;
      declare
         Cx : constant CE.Context :=
           (Pool => Pool, Start => Start, Asserts => Asserts,
            First => P.Ninput);
         package T is new Catalogue_Sig.Templates (E);

         function X (I : Positive) return CV.Value is (CV.Var (I));
         function XN (I : Positive) return CN.Value is (CN.Var (I));

         Xs : Input_Values := [others => SA.Zero];
         V  : Var_Values;

         procedure Logic is
            R1, R2, R3, R4 : CV.Value;
            A, B : Boolean;
         begin
            T.Lxor (Cx, K, X (1), X (2), R1);
            T.Land (Cx, K, X (1), X (2), R2);
            T.Lnot (Cx, K, X (1), R3);
            T.Lor_Exclusive (Cx, K, X (1), X (2), R4);
            if E.St /= CE.Running then
               return;
            end if;
            for I in 0 .. 3 loop
               A := I mod 2 = 1;
               B := I / 2 = 1;
               Xs (1) := Bit (A);
               Xs (2) := Bit (B);
               Eval_Vars (Cx, Xs, V);
               Check (Same (Eval (R1, V), Bit (A xor B)),
                      Msg & ": lxor at" & I'Image);
               Check (Same (Eval (R2, V), Bit (A and B)),
                      Msg & ": land at" & I'Image);
               Check (Same (Eval (R3, V), Bit (not A)),
                      Msg & ": lnot at" & I'Image);
               Check (Same (Eval (R4, V), Bit (A) + Bit (B)),
                      Msg & ": lor_exclusive at" & I'Image);
            end loop;
         end Logic;

         procedure Asserting is
         begin
            T.Assert_Eq_Bit (Cx, K, X (1), X (2));
            T.Assert1 (Cx, K, X (3));
            T.Assert_Eq (Cx, K, X (4), X (5));
            T.Assert_Is_Bit (Cx, K, X (6));
         end Asserting;

         procedure Vlt (N : Natural) is
            A, B : CS.Bit_Vector (0 .. N - 1);
            R    : CN.Value;
            Av, Bv : Unsigned_32;
            Tries  : constant Natural :=
              (if N <= 5 then 2 ** (2 * N) else 512);
         begin
            for I in 0 .. N - 1 loop
               A (I) := XN (I + 1);
               B (I) := XN (N + I + 1);
            end loop;
            T.Vlt (Cx, K, A, B, R);
            if E.St /= CE.Running then
               return;
            end if;
            for C in 0 .. Tries - 1 loop
               if N <= 5 then
                  Av := Unsigned_32 (C) mod 2 ** N;
                  Bv := Unsigned_32 (C) / 2 ** N;
               else
                  Av := Next_Bits mod 2 ** N;
                  Bv := Next_Bits mod 2 ** N;
               end if;
               for I in 0 .. N - 1 loop
                  Xs (I + 1) := Bit ((Shift_Right (Av, I) and 1) = 1);
                  Xs (N + I + 1) := Bit ((Shift_Right (Bv, I) and 1) = 1);
               end loop;
               Eval_Vars (Cx, Xs, V);
               Check (Same (Eval (R, V), Bit (Av < Bv)),
                      Msg & ":" & Av'Image & " <" & Bv'Image);
            end loop;
         end Vlt;

         procedure Parity (N : Natural) is
            A : CS.Bit_Vector (0 .. N - 1);
            R : CN.Value;
            Av : Unsigned_32;
            Odd : Boolean;
         begin
            for I in 0 .. N - 1 loop
               A (I) := XN (I + 1);
            end loop;
            T.Parity (Cx, K, A, R);
            if E.St /= CE.Running then
               return;
            end if;
            for C in 0 .. 2 ** N - 1 loop
               Av := Unsigned_32 (C);
               Odd := False;
               for I in 0 .. N - 1 loop
                  Xs (I + 1) := Bit ((Shift_Right (Av, I) and 1) = 1);
                  Odd := Odd xor ((Shift_Right (Av, I) and 1) = 1);
               end loop;
               Eval_Vars (Cx, Xs, V);
               Check (Same (Eval (R, V), Bit (Odd)),
                      Msg & ": parity of" & Av'Image);
            end loop;
         end Parity;

         procedure Pluck is
            B0, B1 : CN.Value;
         begin
            T.Pluck (Cx, K, Pluck_Coefs, X (1), B0, B1);
            if E.St /= CE.Running then
               return;
            end if;
            --  The point of bits (b0, b1) is 2 i - 3, i = b0 + 2 b1.
            for I in 0 .. 3 loop
               Xs (1) := Int (2 * I - 3);
               Eval_Vars (Cx, Xs, V);
               Check (Same (Eval (B0, V), Bit (I mod 2 = 1)),
                      Msg & ": bit 0 at" & Integer'Image (2 * I - 3));
               Check (Same (Eval (B1, V), Bit (I / 2 = 1)),
                      Msg & ": bit 1 at" & Integer'Image (2 * I - 3));
            end loop;
         end Pluck;

         procedure Narrow (N : Positive) is
            S, W : CV.Value := CV.Zero_Value;
            R : CN.Value;
            Want : Element := SA.Zero;
         begin
            for I in 1 .. N loop
               T.Add (Cx, K, S, X (I), W);
               S := W;
            end loop;
            T.Narrow (Cx, K, S, R);
            if E.St /= CE.Running then
               return;
            end if;
            Check (R.N = N, Msg & ": the narrow value's terms");
            for I in 1 .. N loop
               Xs (I) := Int (I * I + 3);
               Want := Want + Xs (I);
            end loop;
            Eval_Vars (Cx, Xs, V);
            Check (Same (Eval (R, V), Want), Msg & ": the narrow value");
         end Narrow;

         function Tail (Prefix : String) return Natural is
           (Natural'Value (Name (Name'First + Prefix'Length .. Name'Last)));

         function Starts (Prefix : String) return Boolean is
           (Name'Length > Prefix'Length
            and then Name (Name'First .. Name'First + Prefix'Length - 1)
                     = Prefix);
      begin
         CE.Start_Run (E);
         if Name = "logic" then
            Logic;
         elsif Name = "asserts" then
            Asserting;
         elsif Name = "pluck" then
            Pluck;
         elsif Starts ("vlt") then
            Vlt (Tail ("vlt"));
         elsif Starts ("parity") then
            Parity (Tail ("parity"));
         elsif Starts ("narrow") then
            Narrow (Tail ("narrow"));
         else
            raise Program_Error with "unknown scenario " & Name;
         end if;
         St := E.St;
         Read := CE.Section_Read (E, K);
         CE.End_Run (E);
      end;
      Free (Pool);
      Free (Start);
      Free (Asserts);
   end Scenario;

   -------------------------------------------------------------------
   --  The cases
   -------------------------------------------------------------------

   --  The statuses by name ('Image gives their positions: the library
   --  discards the names).
   function Name_Of (St : CE.Status) return String is
     (case St is
         when CE.Running                => "running",
         when CE.Claim_Too_Large        => "claim_too_large",
         when CE.Claim_Too_Deep         => "claim_too_deep",
         when CE.Too_Many_Substitutions => "too_many_substitutions",
         when CE.Claim_Mismatch         => "claim_mismatch",
         when CE.Bad_Binding            => "bad_binding",
         when CE.Not_An_Assertion       => "not_an_assertion",
         when CE.Bindings_Short         => "bindings_short");

   function Name_Of (St : CC.Status) return String is
     (if St = CC.Ok then "ok"
      elsif St = CC.Truncated then "truncated"
      else "other:" & St'Image);

   --  case <name> <scenario> <mode> <status> <read> <n> <b>... <m> <t>...
   procedure Run_Case (L : String) is
      Name : constant String := Word (L, 2);
      Scen : constant String := Word (L, 3);
      Want : constant String := Word (L, 5);
      Rd   : constant String := Word (L, 6);
      NB   : constant Natural := Natural'Value (Word (L, 7));
      NA   : constant Natural := Natural'Value (Word (L, 8 + NB));
      B    : Binding_List (1 .. NB);
      Tm   : Term_List (1 .. NA);
      St   : CE.Status;
      Read : Boolean;
   begin
      for I in 1 .. NB loop
         declare
            W : constant String := Word (L, 7 + I);
         begin
            B (I) := (if W = "-" then 0 else CC.Binding'Value (W));
         end;
      end loop;
      for I in 1 .. NA loop
         Tm (I) := CC.Term_Ref'Value (Word (L, 8 + NB + I));
      end loop;
      Scenario (Scen, With_Section (B, Tm), Name, St, Read);
      Check (Name_Of (St) = Want
             and then (Rd = "-"
                       or else (Rd = "read") = Read),
             Name & ": expected " & Want & " " & Rd & ", got "
             & Name_Of (St)
             & (if Read then " read" else " left"));
   end Run_Case;

   --  raw <name> <status> <lfck hex>
   procedure Run_Raw (L : String) is
      K  : CC.Cert_Access;
      St : CC.Status;
   begin
      CC.Read (From_Hex (Word (L, 4)), K, St);
      Check (Name_Of (St) = Word (L, 3),
             Word (L, 2) & ": the reader, expected " & Word (L, 3)
             & ", got " & Name_Of (St));
   end Run_Raw;

   --  The harness shows first that it can fail (#295). Two wrong cases,
   --  run on s1 before the file's cases: the scenario logic with a
   --  section that gives it what it needs, expected to be refused with
   --  Bad_Binding; and its first result, lxor, compared with land at
   --  the inputs 1, 1. Each must be counted as a failure (the first at
   --  least once: a defect of the templates adds the failures of its
   --  values). If either is not, no case could fail either, and the run
   --  stops. The counts are then set back.
   Cannot_Fail : exception;

   procedure Control is
      Failed_Before : constant Natural := Failed;
      Passed_Before : constant Natural := Passed;
      Counted : Boolean;
   begin
      TIO.Put_Line ("sig_templates_kat: the known wrong cases, which must be"
                    & " counted as failures:");
      Run_Case ("case control_status logic none bad_binding - 2 - - 0");
      Counted := Failed > Failed_Before;
      declare
         Between : constant Natural := Failed;
      begin
         Check (Same (Bit (True xor True), Bit (True and True)),
                "control_value: lxor (1, 1) compared with land (1, 1)");
         Counted := Counted and then Failed = Between + 1;
      end;
      Failed := Failed_Before;
      Passed := Passed_Before;
      if not Counted then
         raise Cannot_Fail with "a known wrong case was not counted as a"
           & " failure: the harness cannot fail, and its cases are not run";
      end if;
      TIO.Put_Line ("sig_templates_kat: ok, the known wrong cases were"
                    & " counted as failures; the cases follow");
   end Control;

   procedure Cases (Path : String) is
      F   : TIO.File_Type;
      H   : CR.Header;
      CSt : Circuit_Status.Status;
      KSt : CC.Status;
      No_Pin : constant Bytes_32 := [others => 0];
      Ncases : Natural := 0;
   begin
      TIO.Open (F, TIO.In_File, Path);
      while not TIO.End_Of_File (F) loop
         declare
            L : constant String := TIO.Get_Line (F);
            W : constant String := Word (L, 1);
         begin
            if W = "field" then
               if Word (L, 2) /= "p256" then
                  raise Program_Error with "not a file over P-256";
               end if;
            elsif W = "circuit" then
               CR.Read_Packed (From_Hex (Word (L, 3)), False, No_Pin,
                               P, H, CSt);
               if CSt /= Circuit_Status.Ok then
                  raise Program_Error with "s1 refused: " & CSt'Image;
               end if;
            elsif W = "cert" then
               CC.Read (From_Hex (Word (L, 3)), Honest, KSt);
               if KSt /= CC.Ok then
                  raise Program_Error with "s1's certificate refused: "
                    & KSt'Image;
               end if;
            elsif W = "case" then
               if Ncases = 0 then
                  Control;
               end if;
               Run_Case (L);
               Ncases := Ncases + 1;
            elsif W = "raw" then
               Run_Raw (L);
               Ncases := Ncases + 1;
            end if;
         end;
      end loop;
      TIO.Close (F);
      TIO.Put_Line ("sig_templates_kat:" & Ncases'Image & " cases");
   end Cases;

begin
   begin
      Cases (if Ada.Command_Line.Argument_Count >= 1
             then Ada.Command_Line.Argument (1) else Default_Path);
   exception
      when X : others =>
         TIO.Put_Line ("sig_templates_kat: "
                       & Ada.Exceptions.Exception_Information (X));
         Failed := Failed + 1;
   end;
   TIO.Put_Line ("sig_templates_kat:" & Passed'Image & " passed,"
                 & Failed'Image & " failed");
   if Failed > 0 or else Passed = 0 then
      Ada.Command_Line.Set_Exit_Status (Ada.Command_Line.Failure);
   end if;
end Sig_Templates_KAT_Cases;
