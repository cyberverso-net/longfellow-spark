--  Catalogue_KAT_Cases: the cases of Catalogue_KAT (see there). A unit
--  of its own so that its instances, whose claim buffers and contracts'
--  copies of a claim are 3 MB each, elaborate on the stack of
--  Catalogue_KAT's task rather than on the main stack.

pragma SPARK_Mode (Off);

with Ada.Command_Line;
with Ada.Exceptions;
with Ada.Text_IO;
with Interfaces;    use Interfaces;
with Bytes;         use Bytes;
with GF2_128;
with Gadgets.Bits;
with Circuit_Status;
with Circuit_Certificates;
with Sumcheck_Algebra_GF2_128;
with Packed_Circuits_GF2_128;
with Circuit_Reader_GF2_128;
with Circuit_Checker;
with Catalogue_Polynomials_GF2_128;
with Catalogue_Unfolding_GF2_128;
with Catalogue_KAT_CU_Many;
with Catalogue_KAT_CU_Large;
with Catalogue_KAT_CP_Deep;
with Catalogue_KAT_CU_Deep;
with Catalogue_Forms;
with Catalogue_Values;
with Catalogue_Values_GF2_128;
with Catalogue_Engine;
with Catalogue_Hash;

procedure Catalogue_KAT_Cases is

   package TIO renames Ada.Text_IO;
   package SA renames Sumcheck_Algebra_GF2_128;
   package PC renames Packed_Circuits_GF2_128;
   package CR renames Circuit_Reader_GF2_128;
   package CC renames Circuit_Certificates;

   use type Circuit_Status.Status;
   use type CC.Status;

   Default_Path : constant String := "tests/vectors/checker.txt";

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
   --  The instances. The walk's capacities are small, so that a build
   --  of the forms holds a few slots; each catalogue instance has the
   --  registered limits but one.
   -------------------------------------------------------------------

   package CK is new Circuit_Checker
     (SA, PC, Max_Form => 3, Max_Terms_Per_Wire => 128, Max_Slots => 128,
      Max_Layer_Slots => 64, Max_Vars => 64);

   package CP renames Catalogue_Polynomials_GF2_128;
   package CV renames Catalogue_Values_GF2_128;

   --  The unfoldings: the registered limits, then one limit low each.
   --  Library units (catalogue_kat_cu_*.ads).
   package CU renames Catalogue_Unfolding_GF2_128;
   package CU_Many renames Catalogue_KAT_CU_Many;
   package CU_Large renames Catalogue_KAT_CU_Large;
   package CP_Deep renames Catalogue_KAT_CP_Deep;
   package CU_Deep renames Catalogue_KAT_CU_Deep;
   package CV_Deep is new Catalogue_Values
     (CP_Deep, Max_Value_Terms => 64, Max_Form => 3);

   package CF is new Catalogue_Forms (CK, CP, CU, Max_Form_Pool => 64);
   package CF_Many is new Catalogue_Forms
     (CK, CP, CU_Many, Max_Form_Pool => 64);
   package CF_Large is new Catalogue_Forms
     (CK, CP, CU_Large, Max_Form_Pool => 64);
   package CF_Deep is new Catalogue_Forms
     (CK, CP_Deep, CU_Deep, Max_Form_Pool => 64);
   --  Two slots for the forms: c1 needs eleven.
   package CF_Small is new Catalogue_Forms (CK, CP, CU, Max_Form_Pool => 2);

   package CE is new Catalogue_Engine (CK, CP, CU, CF, CV);
   package CE_Many is new Catalogue_Engine (CK, CP, CU_Many, CF_Many, CV);
   package CE_Large is new Catalogue_Engine
     (CK, CP, CU_Large, CF_Large, CV);
   package CE_Deep is new Catalogue_Engine
     (CK, CP_Deep, CU_Deep, CF_Deep, CV_Deep);

   -------------------------------------------------------------------
   --  The circuit and the certificate
   -------------------------------------------------------------------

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

   No_Terms : constant Term_List (1 .. 0) := [others => 1];
   No_Bindings : constant Binding_List (1 .. 0) := [others => 0];

   -------------------------------------------------------------------
   --  The template, on any engine
   -------------------------------------------------------------------

   --  Output_First: the cube's value (variable 5, output o0 of c1)
   --  asserted; Output_Last: output o1 of c1, 6 x1 + x2 + 3 x3 + 5,
   --  built without a product and asserted (ADR 0099).
   type Step is (Product, Cube, Assertion, Output_First, Output_Last);
   type Steps is array (Positive range <>) of Step;
   All_Steps : constant Steps := [Product, Cube, Assertion];

   --  6 x1 + x2 is Scale (Six, x1) + x2: 1 + 7 is 6 in GF(2^128).
   Six : constant SA.Element := (Limbs => [0 => 6, 1 => 0]);
   Three : constant SA.Element := (Limbs => [0 => 3, 1 => 0]);
   Five  : constant SA.Element := (Limbs => [0 => 5, 1 => 0]);

   --  The template on engine CE (the same text for each engine: GNAT
   --  16.1 does not instantiate a generic whose formal package is a
   --  Catalogue_Engine, as it does not instantiate Catalogue_Unfolding
   --  inside another unit).
   package T is
      procedure Run
        (K : CC.Certificate; S : Steps;
         St : out CE.Status; Read : out Boolean; Built : out Boolean);
      function Assertion_Term return CC.Term_Ref;
   end T;

   package body T is

      package V renames CV;
      use type CF.Forms_Status;

      procedure Run
        (K : CC.Certificate; S : Steps;
         St : out CE.Status; Read : out Boolean; Built : out Boolean)
      is
         Pool    : CF.Pool_Access;
         Start   : CF.Start_Access;
         Asserts : CF.Assert_Access;
         FSt     : CF.Forms_Status;
         E       : CE.Engine;
         X1      : constant V.Value := V.Var (1);
         X2      : constant V.Value := V.Var (2);
         X3      : constant V.Value := V.Var (3);
         R, W2, A, X12 : V.Value;
      begin
         CF.Build (P.all, K, Pool, Start, Asserts, FSt);
         Built := FSt = CF.Built;
         St := CE.Running;
         Read := False;
         if not Built then
            return;
         end if;
         declare
            Cx : constant CE.Context :=
              (Pool => Pool, Start => Start, Asserts => Asserts,
               First => P.Ninput);
         begin
            CE.Start_Run (E);
            for I in S'Range loop
               case S (I) is
                  when Product =>
                     CE.Times (E, Cx, K, X1, X2, R);
                  when Cube =>
                     CE.Times (E, Cx, K, X1, X2, X12,
                                Points => [False, False, False]);
                     CE.Scale (E, Six, X1, A);
                     CE.Add (E, A, X2, W2);
                     CE.Times (E, Cx, K, X12, W2, R,
                                Points => [False, False, True]);
                  when Assertion =>
                     CE.Times (E, Cx, K, X1, X3, R);
                     CE.Assert0 (E, Cx, K, R);
                  when Output_First =>
                     CE.Times (E, Cx, K, X1, X2, X12,
                                Points => [False, False, False]);
                     CE.Scale (E, Six, X1, A);
                     CE.Add (E, A, X2, W2);
                     CE.Times (E, Cx, K, X12, W2, R,
                                Points => [False, False, True]);
                     CE.Assert0 (E, Cx, K, R);
                  when Output_Last =>
                     CE.Scale (E, Six, X1, A);
                     CE.Add (E, A, X2, W2);
                     CE.Scale (E, Three, X3, A);
                     CE.Add (E, W2, A, R);
                     CE.Add (E, R, V.Const (Five), W2);
                     CE.Assert0 (E, Cx, K, W2);
               end case;
            end loop;
            St := E.St;
            Read := CE.Section_Read (E, K);
            CE.End_Run (E);
         end;
      end Run;

      function Assertion_Term return CC.Term_Ref is
         Pool    : CF.Pool_Access;
         Start   : CF.Start_Access;
         Asserts : CF.Assert_Access;
         FSt     : CF.Forms_Status;
      begin
         CF.Build (P.all, Honest.all, Pool, Start, Asserts, FSt);
         if FSt /= CF.Built or else Asserts'Length /= 3 then
            raise Program_Error with "c1: the build of its forms";
         end if;
         return Asserts (1).Term;
      end Assertion_Term;

   end T;

   --  The template on engine CE_Many (the same text for each engine: GNAT
   --  16.1 does not instantiate a generic whose formal package is a
   --  Catalogue_Engine, as it does not instantiate Catalogue_Unfolding
   --  inside another unit).
   package T_Many is
      procedure Run
        (K : CC.Certificate; S : Steps;
         St : out CE_Many.Status; Read : out Boolean; Built : out Boolean);
      function Assertion_Term return CC.Term_Ref;
   end T_Many;

   package body T_Many is

      package V renames CV;
      use type CF_Many.Forms_Status;

      procedure Run
        (K : CC.Certificate; S : Steps;
         St : out CE_Many.Status; Read : out Boolean; Built : out Boolean)
      is
         Pool    : CF_Many.Pool_Access;
         Start   : CF_Many.Start_Access;
         Asserts : CF_Many.Assert_Access;
         FSt     : CF_Many.Forms_Status;
         E       : CE_Many.Engine;
         X1      : constant V.Value := V.Var (1);
         X2      : constant V.Value := V.Var (2);
         X3      : constant V.Value := V.Var (3);
         R, W2, A, X12 : V.Value;
      begin
         CF_Many.Build (P.all, K, Pool, Start, Asserts, FSt);
         Built := FSt = CF_Many.Built;
         St := CE_Many.Running;
         Read := False;
         if not Built then
            return;
         end if;
         declare
            Cx : constant CE_Many.Context :=
              (Pool => Pool, Start => Start, Asserts => Asserts,
               First => P.Ninput);
         begin
            CE_Many.Start_Run (E);
            for I in S'Range loop
               case S (I) is
                  when Product =>
                     CE_Many.Times (E, Cx, K, X1, X2, R);
                  when Cube =>
                     CE_Many.Times (E, Cx, K, X1, X2, X12,
                                Points => [False, False, False]);
                     CE_Many.Scale (E, Six, X1, A);
                     CE_Many.Add (E, A, X2, W2);
                     CE_Many.Times (E, Cx, K, X12, W2, R,
                                Points => [False, False, True]);
                  when Assertion =>
                     CE_Many.Times (E, Cx, K, X1, X3, R);
                     CE_Many.Assert0 (E, Cx, K, R);
                  when Output_First | Output_Last =>
                     null;
               end case;
            end loop;
            St := E.St;
            Read := CE_Many.Section_Read (E, K);
            CE_Many.End_Run (E);
         end;
      end Run;

      function Assertion_Term return CC.Term_Ref is
         Pool    : CF_Many.Pool_Access;
         Start   : CF_Many.Start_Access;
         Asserts : CF_Many.Assert_Access;
         FSt     : CF_Many.Forms_Status;
      begin
         CF_Many.Build (P.all, Honest.all, Pool, Start, Asserts, FSt);
         if FSt /= CF_Many.Built or else Asserts'Length /= 3 then
            raise Program_Error with "c1: the build of its forms";
         end if;
         return Asserts (1).Term;
      end Assertion_Term;

   end T_Many;

   --  The template on engine CE_Large (the same text for each engine: GNAT
   --  16.1 does not instantiate a generic whose formal package is a
   --  Catalogue_Engine, as it does not instantiate Catalogue_Unfolding
   --  inside another unit).
   package T_Large is
      procedure Run
        (K : CC.Certificate; S : Steps;
         St : out CE_Large.Status; Read : out Boolean; Built : out Boolean);
      function Assertion_Term return CC.Term_Ref;
   end T_Large;

   package body T_Large is

      package V renames CV;
      use type CF_Large.Forms_Status;

      procedure Run
        (K : CC.Certificate; S : Steps;
         St : out CE_Large.Status; Read : out Boolean; Built : out Boolean)
      is
         Pool    : CF_Large.Pool_Access;
         Start   : CF_Large.Start_Access;
         Asserts : CF_Large.Assert_Access;
         FSt     : CF_Large.Forms_Status;
         E       : CE_Large.Engine;
         X1      : constant V.Value := V.Var (1);
         X2      : constant V.Value := V.Var (2);
         X3      : constant V.Value := V.Var (3);
         R, W2, A, X12 : V.Value;
      begin
         CF_Large.Build (P.all, K, Pool, Start, Asserts, FSt);
         Built := FSt = CF_Large.Built;
         St := CE_Large.Running;
         Read := False;
         if not Built then
            return;
         end if;
         declare
            Cx : constant CE_Large.Context :=
              (Pool => Pool, Start => Start, Asserts => Asserts,
               First => P.Ninput);
         begin
            CE_Large.Start_Run (E);
            for I in S'Range loop
               case S (I) is
                  when Product =>
                     CE_Large.Times (E, Cx, K, X1, X2, R);
                  when Cube =>
                     CE_Large.Times (E, Cx, K, X1, X2, X12,
                                Points => [False, False, False]);
                     CE_Large.Scale (E, Six, X1, A);
                     CE_Large.Add (E, A, X2, W2);
                     CE_Large.Times (E, Cx, K, X12, W2, R,
                                Points => [False, False, True]);
                  when Assertion =>
                     CE_Large.Times (E, Cx, K, X1, X3, R);
                     CE_Large.Assert0 (E, Cx, K, R);
                  when Output_First | Output_Last =>
                     null;
               end case;
            end loop;
            St := E.St;
            Read := CE_Large.Section_Read (E, K);
            CE_Large.End_Run (E);
         end;
      end Run;

      function Assertion_Term return CC.Term_Ref is
         Pool    : CF_Large.Pool_Access;
         Start   : CF_Large.Start_Access;
         Asserts : CF_Large.Assert_Access;
         FSt     : CF_Large.Forms_Status;
      begin
         CF_Large.Build (P.all, Honest.all, Pool, Start, Asserts, FSt);
         if FSt /= CF_Large.Built or else Asserts'Length /= 3 then
            raise Program_Error with "c1: the build of its forms";
         end if;
         return Asserts (1).Term;
      end Assertion_Term;

   end T_Large;

   --  The template on engine CE_Deep (the same text for each engine: GNAT
   --  16.1 does not instantiate a generic whose formal package is a
   --  Catalogue_Engine, as it does not instantiate Catalogue_Unfolding
   --  inside another unit).
   package T_Deep is
      procedure Run
        (K : CC.Certificate; S : Steps;
         St : out CE_Deep.Status; Read : out Boolean; Built : out Boolean);
      function Assertion_Term return CC.Term_Ref;
   end T_Deep;

   package body T_Deep is

      package V renames CV_Deep;
      use type CF_Deep.Forms_Status;

      procedure Run
        (K : CC.Certificate; S : Steps;
         St : out CE_Deep.Status; Read : out Boolean; Built : out Boolean)
      is
         Pool    : CF_Deep.Pool_Access;
         Start   : CF_Deep.Start_Access;
         Asserts : CF_Deep.Assert_Access;
         FSt     : CF_Deep.Forms_Status;
         E       : CE_Deep.Engine;
         X1      : constant V.Value := V.Var (1);
         X2      : constant V.Value := V.Var (2);
         X3      : constant V.Value := V.Var (3);
         R, W2, A, X12 : V.Value;
      begin
         CF_Deep.Build (P.all, K, Pool, Start, Asserts, FSt);
         Built := FSt = CF_Deep.Built;
         St := CE_Deep.Running;
         Read := False;
         if not Built then
            return;
         end if;
         declare
            Cx : constant CE_Deep.Context :=
              (Pool => Pool, Start => Start, Asserts => Asserts,
               First => P.Ninput);
         begin
            CE_Deep.Start_Run (E);
            for I in S'Range loop
               case S (I) is
                  when Product =>
                     CE_Deep.Times (E, Cx, K, X1, X2, R);
                  when Cube =>
                     CE_Deep.Times (E, Cx, K, X1, X2, X12,
                                Points => [False, False, False]);
                     CE_Deep.Scale (E, Six, X1, A);
                     CE_Deep.Add (E, A, X2, W2);
                     CE_Deep.Times (E, Cx, K, X12, W2, R,
                                Points => [False, False, True]);
                  when Assertion =>
                     CE_Deep.Times (E, Cx, K, X1, X3, R);
                     CE_Deep.Assert0 (E, Cx, K, R);
                  when Output_First | Output_Last =>
                     null;
               end case;
            end loop;
            St := E.St;
            Read := CE_Deep.Section_Read (E, K);
            CE_Deep.End_Run (E);
         end;
      end Run;

      function Assertion_Term return CC.Term_Ref is
         Pool    : CF_Deep.Pool_Access;
         Start   : CF_Deep.Start_Access;
         Asserts : CF_Deep.Assert_Access;
         FSt     : CF_Deep.Forms_Status;
      begin
         CF_Deep.Build (P.all, Honest.all, Pool, Start, Asserts, FSt);
         if FSt /= CF_Deep.Built or else Asserts'Length /= 3 then
            raise Program_Error with "c1: the build of its forms";
         end if;
         return Asserts (1).Term;
      end Assertion_Term;

   end T_Deep;

   -------------------------------------------------------------------
   --  Reading c1, or c2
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

   --  The circuit Circ of the file and its certificate named Cert, into
   --  P and Honest.
   procedure Load
     (Path : String; Circ : String := "c1"; Cert : String := "honest")
   is
      Circuit_Hex, Cert_Hex : access String;
      H   : CR.Header;
      CSt : Circuit_Status.Status;
      KSt : CC.Status;
      No_Pin : constant Bytes_32 := [others => 0];
      F    : TIO.File_Type;
   begin
      TIO.Open (F, TIO.In_File, Path);
      while not TIO.End_Of_File (F) loop
         declare
            L : constant String := TIO.Get_Line (F);
         begin
            if Word (L, 1) = "circuit" and then Word (L, 2) = Circ then
               Circuit_Hex := new String'(Word (L, 3));
            elsif Word (L, 1) = "cert" and then Word (L, 2) = Cert then
               Cert_Hex := new String'(Word (L, 7));
            end if;
         end;
      end loop;
      TIO.Close (F);
      if Circuit_Hex = null or else Cert_Hex = null then
         raise Program_Error with Circ & " or its certificate not found";
      end if;
      CR.Read_Packed (From_Hex (Circuit_Hex.all), False,
                      No_Pin, P, H, CSt);
      if CSt /= Circuit_Status.Ok then
         raise Program_Error with Circ & " refused: " & CSt'Image;
      end if;
      CC.Read (From_Hex (Cert_Hex.all), Honest, KSt);
      if KSt /= CC.Ok then
         raise Program_Error with Circ & "'s certificate refused: "
           & KSt'Image;
      end if;
   end Load;

   -------------------------------------------------------------------
   --  The cases
   -------------------------------------------------------------------

   generic
      type Status_T is (<>);
      Running : Status_T;
      with procedure Run
        (K : CC.Certificate; S : Steps;
         St : out Status_T; Read : out Boolean; Built : out Boolean);
   procedure Expect
     (Name : String; K : CC.Certificate; S : Steps;
      Status : Status_T; Read : Boolean := True);

   procedure Expect
     (Name : String; K : CC.Certificate; S : Steps;
      Status : Status_T; Read : Boolean := True)
   is
      Got   : Status_T;
      Got_R : Boolean;
      Built : Boolean;
   begin
      Run (K, S, Got, Got_R, Built);
      Check (Built and then Got = Status
             and then (Status /= Running or else Got_R = Read),
             Name & ": expected " & Status'Image
             & (if Status = Running
                then (if Read then ", read" else ", not read") else "")
             & ", got " & Got'Image
             & (if Got_R then ", read" else ", not read")
             & (if Built then "" else ", forms not built"));
   end Expect;

   procedure Expect_R is new Expect (CE.Status, CE.Running, T.Run);
   procedure Expect_Many is new Expect
     (CE_Many.Status, CE_Many.Running, T_Many.Run);
   procedure Expect_Large is new Expect
     (CE_Large.Status, CE_Large.Running, T_Large.Run);
   procedure Expect_Deep is new Expect
     (CE_Deep.Status, CE_Deep.Running, T_Deep.Run);

   procedure Cases is
   begin
      Load (if Ada.Command_Line.Argument_Count >= 1
            then Ada.Command_Line.Argument (1) else Default_Path);

      declare
         A  : constant CC.Term_Ref := T.Assertion_Term;
         Ok_B : constant Binding_List := [4, 5, 0];
         Ok_T : constant Term_List := [1 => A];
      begin
         --  The honest run.
         Expect_R ("honest", With_Section (Ok_B, Ok_T), All_Steps, CE.Running);

         --  Bindings_Short: the section ends before the run.
         Expect_R ("bindings_short", With_Section ([4, 5], Ok_T), All_Steps,
                   CE.Bindings_Short);
         Expect_R ("terms_short", With_Section (Ok_B, No_Terms), All_Steps,
                   CE.Bindings_Short);

         --  Bindings_Left: a binding, then a term, left unread.
         Expect_R ("bindings_left", With_Section ([4, 5, 0, 4], Ok_T),
                   All_Steps, CE.Running, Read => False);
         Expect_R ("terms_left", With_Section (Ok_B, [A, A]),
                   All_Steps, CE.Running, Read => False);

         --  Bad_Binding: an input, and a variable beyond the last.
         Expect_R ("binding_input", With_Section ([2, 5, 0], Ok_T), All_Steps,
                   CE.Bad_Binding);
         Expect_R ("binding_beyond", With_Section ([4, 99, 0], Ok_T),
                   All_Steps, CE.Bad_Binding);

         --  Claim_Mismatch: variable 5 bound to x1 x2, which is variable 4.
         Expect_R ("claim_mismatch", With_Section ([5, 5, 0], Ok_T),
                   All_Steps, CE.Claim_Mismatch);

         --  Not_An_Assertion: term 1, the constant wire's.
         Expect_R ("not_an_assertion",
                   With_Section (Ok_B, [1 => (if A = 1 then 2 else 1)]),
                   All_Steps, CE.Not_An_Assertion);

         --  Too_Many_Substitutions: variable 5 needs two (5, then 4).
         Expect_Many ("too_many_substitutions", With_Section (Ok_B, Ok_T),
                      All_Steps, CE_Many.Too_Many_Substitutions);
         Expect_Many ("one_substitution", With_Section ([4], No_Terms),
                      [1 => Product], CE_Many.Running);

         --  Claim_Too_Large: the claim of variable 5 has three terms, and
         --  four after its first substitution.
         Expect_Large ("claim_too_large", With_Section ([5], No_Terms),
                       [1 => Cube], CE_Large.Claim_Too_Large);

         --  Claim_Too_Deep: x1 x2 (6 x1 + x2) has degree three.
         Expect_Deep ("claim_too_deep", With_Section ([5], No_Terms),
                      [1 => Cube], CE_Deep.Claim_Too_Deep);
         Expect_Deep ("degree_two", With_Section ([4], No_Terms),
                      [1 => Product], CE_Deep.Running);

         --  The outputs as entries (ADR 0099). c1's terms are 1 to 7 on
         --  layer 1 and 8 to 11 on layer 0, none of the four an
         --  assertion; output o0 is term 12 and o1 term 13. The first
         --  output, then the last, each named by its term; the term of
         --  an output replaced with the other's, and a number beyond the
         --  last output, each refused.
         Expect_R ("output_first", With_Section ([1 => 5], [1 => 12]),
                   [1 => Output_First], CE.Running);
         Expect_R ("output_last", With_Section (No_Bindings, [1 => 13]),
                   [1 => Output_Last], CE.Running);
         Expect_R ("output_first_replaced",
                   With_Section ([1 => 5], [1 => 13]),
                   [1 => Output_First], CE.Claim_Mismatch);
         Expect_R ("output_last_replaced",
                   With_Section (No_Bindings, [1 => 12]),
                   [1 => Output_Last], CE.Claim_Mismatch);
         Expect_R ("output_beyond", With_Section (No_Bindings, [1 => 14]),
                   [1 => Output_Last], CE.Not_An_Assertion);
      end;

      --  The table of assertions of c1: its one assertion term, then its
      --  two outputs, each on layer 0 after its four terms, with the
      --  constant one as the second meaning (ADR 0099).
      declare
         use type CF.Forms_Status;
         Pool    : CF.Pool_Access;
         Start   : CF.Start_Access;
         Asserts : CF.Assert_Access;
         FSt     : CF.Forms_Status;
      begin
         CF.Build (P.all, Honest.all, Pool, Start, Asserts, FSt);
         Check (FSt = CF.Built and then Asserts'Length = 3,
                "outputs_built: expected three entries");
         if FSt = CF.Built and then Asserts'Length = 3 then
            Check (Asserts (1).Term = 7 and then Asserts (1).Layer = 1,
                   "outputs_built: the assertion term first");
            for I in 2 .. 3 loop
               Check (Asserts (I).Term = 10 + I
                      and then Asserts (I).Layer = 0
                      and then Asserts (I).Index = 3 + I
                      and then Asserts (I).A.S.N >= 1
                      and then Asserts (I).B.S.N = 1
                      and then Asserts (I).B.S.V (1) = 0
                      and then Asserts (I).B.C (1).Limbs (0) = 1
                      and then Asserts (I).B.C (1).Limbs (1) = 0,
                      "outputs_built: entry" & I'Image);
            end loop;
            Check (Asserts (2).A.S.N = 1 and then Asserts (3).A.S.N = 4,
                   "outputs_built: o0 declared, o1 linear in four entries");
         end if;
      end;

      --  Forms_Too_Large: two slots for c1's eleven.
      declare
         use type CF_Small.Forms_Status;
         Pool    : CF_Small.Pool_Access;
         Start   : CF_Small.Start_Access;
         Asserts : CF_Small.Assert_Access;
         FSt     : CF_Small.Forms_Status;
      begin
         CF_Small.Build (P.all, Honest.all, Pool, Start, Asserts, FSt);
         Check (FSt = CF_Small.Forms_Too_Large,
                "forms_too_large: expected FORMS_TOO_LARGE, got " & FSt'Image);
      end;

      --  Bad_Plucker: upstream's table passes; a constant term 0 or 1 fails.
      declare
         Coef : constant Gadgets.Bits.Coefficients :=
           Gadgets.Bits.Interpolate;
         Bad  : Gadgets.Bits.Coefficients := Coef;
      begin
         Check (Catalogue_Hash.Plucker_Ok (Coef),
                "plucker: upstream's table refused");
         Bad (2, 0) := GF2_128.Zero;
         Check (not Catalogue_Hash.Plucker_Ok (Bad),
                "bad_plucker: a constant term 0 accepted");
         Bad (2, 0) := Coef (2, 0);
         Bad (0, 0) := GF2_128.One;
         Check (not Catalogue_Hash.Plucker_Ok (Bad),
                "bad_plucker: a constant term 1 accepted");
      end;

      --  Max_Value_Terms of the registered instance, 129 (ADR 0099): a
      --  sum of 129 variables is a value; a 130th is refused (Ok False).
      declare
         R, S : CV.Value := CV.Var (1);
         Ok   : Boolean := True;
      begin
         for X in 2 .. 129 loop
            CV.Add (R, CV.Var (X), S, Ok);
            exit when not Ok;
            R := S;
         end loop;
         Check (Ok and then R.N = 129, "value_terms: 129 terms refused");
         CV.Add (R, CV.Var (130), S, Ok);
         Check (not Ok, "value_terms: a 130th term accepted");
      end;

      --  A zero output (ADR 0099): c2 is c1 with o1 = 0 * w0 * w0, no
      --  slot and an empty meaning, between its two outputs. Its terms
      --  are 1 to 7 on layer 1 and 8 to 12 on layer 0; o0 is term 13,
      --  the zero output 14, the last output 15. A term of coefficient
      --  zero is an assertion term, so o1's term, 9, is an entry too,
      --  after w4's. The table keeps the zero output's entry, and the
      --  last output is still found by its number.
      Load ((if Ada.Command_Line.Argument_Count >= 1
             then Ada.Command_Line.Argument (1) else Default_Path),
            "c2", "honest_c2");
      Expect_R ("c2_output_first", With_Section ([1 => 5], [1 => 13]),
                [1 => Output_First], CE.Running);
      Expect_R ("c2_output_last", With_Section (No_Bindings, [1 => 15]),
                [1 => Output_Last], CE.Running);
      Expect_R ("c2_output_zero_named",
                With_Section (No_Bindings, [1 => 14]),
                [1 => Output_Last], CE.Claim_Mismatch);
      Expect_R ("c2_output_beyond", With_Section (No_Bindings, [1 => 16]),
                [1 => Output_Last], CE.Not_An_Assertion);
      declare
         use type CF.Forms_Status;
         Pool    : CF.Pool_Access;
         Start   : CF.Start_Access;
         Asserts : CF.Assert_Access;
         FSt     : CF.Forms_Status;
      begin
         CF.Build (P.all, Honest.all, Pool, Start, Asserts, FSt);
         Check (FSt = CF.Built and then Asserts'Length = 5,
                "c2_outputs_built: expected five entries");
         if FSt = CF.Built and then Asserts'Length = 5 then
            Check (Asserts (1).Term = 7 and then Asserts (2).Term = 9,
                   "c2_outputs_built: the two assertion terms first");
            for I in 3 .. 5 loop
               Check (Asserts (I).Term = 10 + I
                      and then Asserts (I).Layer = 0
                      and then Asserts (I).Index = 3 + I
                      and then Asserts (I).B.S.N = 1,
                      "c2_outputs_built: entry" & I'Image);
            end loop;
            Check (Asserts (3).A.S.N = 1 and then Asserts (4).A.S.N = 0
                   and then Asserts (5).A.S.N = 4,
                   "c2_outputs_built: o1 with an empty meaning");
         end if;
      end;

   end Cases;

begin
   begin
      Cases;
   exception
      when X : others =>
         TIO.Put_Line ("catalogue_kat: "
                       & Ada.Exceptions.Exception_Information (X));
         Failed := Failed + 1;
   end;
   TIO.Put_Line ("catalogue_kat:" & Passed'Image & " passed,"
                 & Failed'Image & " failed");
   if Failed > 0 or else Passed = 0 then
      Ada.Command_Line.Set_Exit_Status (Ada.Command_Line.Failure);
   end if;
end Catalogue_KAT_Cases;
