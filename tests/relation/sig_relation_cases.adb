--  sig_relation_cases: the relation of the signature circuit
--  (Mdoc_Relation.Sig) against the registered circuit's evaluator, case
--  by case (ADR 0091, ADR 0100, docs/guide/10-certified-circuits.md,
--  Section 7). Test code.
--
--  For each case the program evaluates the circuit on the inputs and
--  the relation on the same inputs, and compares the two verdicts. The
--  circuit accepting while the relation is false is a defect of the
--  relation, the direction the checker of block 6 must prove: the
--  program fails on it. The circuit refusing while the relation holds
--  is allowed and listed.
--
--  The cases, from the list of relation_cases (tests/vectors/
--  relation_cases.txt), each document once, with its issuer key:
--
--    honest    the witness and the inputs this project's builder and
--              encoder make for the document; the relation and the
--              circuit must both hold, whatever the request, since the
--              signature circuit does not read the attribute. On each
--              the program also runs the lemmas of the decoding.
--    mutation  on the documents marked "mutate": one change per
--              clause, aimed so that the named clause fails; the
--              circuit must refuse, and the named clause must be among
--              those the relation finds false.
--
--  First, a control: the program shows that it can fail. On the first
--  document of the list it takes the mutation of the clause Tags for
--  an honest case, a case known to be wrong. It must be counted as a
--  failure, with Tags among the clauses found false; the control is
--  then taken out of the counts. If it is not, the harness cannot be
--  trusted to report a failure, and the program stops with an error.
--
--  Usage: sig_relation_cases <signature circuit .lfc2> <cases file>
--         <testcases dir>
--  Exit status 0 when every case agrees, 1 otherwise, 2 on a usage
--  error or when the control is not counted as a failure.

with Ada.Assertions;
with Ada.Command_Line;          use Ada.Command_Line;
with Ada.Exceptions;
with Ada.Streams.Stream_IO;
with Ada.Strings.Fixed;         use Ada.Strings.Fixed;
with Ada.Strings.Unbounded;     use Ada.Strings.Unbounded;
with Ada.Text_IO;               use Ada.Text_IO;
with Ada.Unchecked_Deallocation;
with Interfaces;                use Interfaces;
with Bytes;                     use Bytes;
with GF2_128;
with P256_Field;
with Cbor_Parse;
with Mdoc_Parse;
with Mdoc_Witness;
with Mdoc_Inputs;
with Mdoc_Mac;
with Device_Auth;
with Circuit_Status;
with Circuit_Reader_P256;
with Packed_Eval_P256;
with Sumcheck_Algebra_P256;
with Mdoc_Relation.Sig;

procedure Sig_Relation_Cases is

   package CR renames Circuit_Reader_P256;
   package PE renames Packed_Eval_P256;
   package SA renames Sumcheck_Algebra_P256;
   package F  renames P256_Field;
   package R  renames Mdoc_Relation.Sig;

   use type F.Element;
   use type Circuit_Status.Status;
   use type Mdoc_Parse.Status;
   use type Mdoc_Witness.Status;

   --  The layout, the harness's own copy: the package is ghost, and
   --  executable code cannot name it. Layout_Agrees checks each against
   --  the package's, inside an assertion.
   Public_Count  : constant := 900;
   Private_Count : constant := 2_839;
   X_Tags        : constant := 4;
   X_E2          : constant := 3;
   W_E           : constant := 0;
   W_Dpk_X       : constant := 1;
   W_Issuer_Sig  : constant := 3;
   W_Device_Sig  : constant := 1_037;
   W_Macs        : constant := 2_071;
   O_Point_10    : constant := 13 + 4 * 10 + 1;

   function Layout_Agrees return Boolean is
   begin
      pragma Assert
        (Public_Count = R.Public_Count
         and then Private_Count = R.Private_Count
         and then Public_Count = Mdoc_Inputs.Sig_Count
         and then Private_Count = Mdoc_Witness.Sig_Count
         and then X_Tags = R.X_Tags and then X_E2 = R.X_E2
         and then W_E = R.W_E and then W_Dpk_X = R.W_Dpk_X
         and then W_Issuer_Sig = R.W_Issuer_Sig
         and then W_Device_Sig = R.W_Device_Sig
         and then W_Macs = R.W_Macs
         and then O_Point_10 = R.O_Point (10));
      return True;
   exception
      when Ada.Assertions.Assertion_Error => return False;
   end Layout_Agrees;

   subtype X_Array is SA.Element_Array (0 .. Public_Count - 1);
   subtype W_Array is SA.Element_Array (0 .. Private_Count - 1);
   subtype All_Array is SA.Element_Array (0 .. Public_Count + Private_Count - 1);
   type X_Access is access X_Array;
   type W_Access is access W_Array;
   type All_Access is access All_Array;
   type Byte_Access is access Byte_Array;
   procedure Free is new Ada.Unchecked_Deallocation (Byte_Array, Byte_Access);
   procedure Free is new Ada.Unchecked_Deallocation (X_Array, X_Access);
   procedure Free is new Ada.Unchecked_Deallocation (W_Array, W_Access);

   Usage          : exception;
   Control_Failed : exception;

   Cases    : Natural := 0;
   Failures : Natural := 0;
   Weaker   : Natural := 0;

   ----------------------------------------------------------------------
   --  Files and requests
   ----------------------------------------------------------------------

   function Read_File (Path : String) return Byte_Access is
      use Ada.Streams.Stream_IO;
      File : Ada.Streams.Stream_IO.File_Type;
   begin
      Open (File, In_File, Path);
      declare
         N : constant Natural := Natural (Size (File));
         B : constant Byte_Access := new Byte_Array (0 .. N - 1);
         S : constant Stream_Access := Stream (File);
      begin
         Byte_Array'Read (S, B.all);
         Close (File);
         return B;
      end;
   end Read_File;

   function To_Bytes (S : String) return Byte_Array is
     ([for I in 0 .. S'Length - 1 => Character'Pos (S (S'First + I))]);

   function Request_Field (Path, Key : String) return String is
      F_In : Ada.Text_IO.File_Type;
   begin
      Open (F_In, In_File, Path);
      while not End_Of_File (F_In) loop
         declare
            L : constant String := Get_Line (F_In);
         begin
            if L'Length > Key'Length
              and then L (L'First .. L'First + Key'Length - 1) = Key
              and then L (L'First + Key'Length) = ' '
            then
               Close (F_In);
               return Trim (L (L'First + Key'Length + 1 .. L'Last),
                            Ada.Strings.Both);
            end if;
         end;
      end loop;
      Close (F_In);
      return "";
   end Request_Field;

   function Hex_Digit (C : Character) return Unsigned_64 is
     (case C is
        when '0' .. '9' => Character'Pos (C) - Character'Pos ('0'),
        when 'a' .. 'f' => Character'Pos (C) - Character'Pos ('a') + 10,
        when 'A' .. 'F' => Character'Pos (C) - Character'Pos ('A') + 10,
        when others     => raise Constraint_Error with "hex digit " & C);

   --  A coordinate in hex, 0x first or not, as mdoc_cli reads it.
   function Coordinate (S : String) return F.Element is
      Start : Natural := S'First;
      L     : F.Limb_Array := [others => 0];
   begin
      if S'Length >= 2 and then S (S'First) = '0'
        and then (S (S'First + 1) = 'x' or else S (S'First + 1) = 'X')
      then
         Start := S'First + 2;
      end if;
      for K in 0 .. S'Last - Start loop
         L (F.Limb_Index (K / 16)) := L (F.Limb_Index (K / 16)) or
           Shift_Left (Hex_Digit (S (S'Last - K)), 4 * (K mod 16));
      end loop;
      return F.From_Canonical (L);
   end Coordinate;

   function Reversed (D : Bytes_32) return Bytes_32 is
     ([for I in D'Range => D (D'Last - I + D'First)]);

   ----------------------------------------------------------------------
   --  The two verdicts
   ----------------------------------------------------------------------

   Circuit : CR.Packed_Access;

   function Circuit_Accepts (X : X_Array; W : W_Array) return Boolean is
      procedure Free is new Ada.Unchecked_Deallocation (All_Array, All_Access);
      All_In : All_Access := new All_Array;
      Segs   : SA.Seg_Array_Access;
      Ok     : Boolean;
   begin
      All_In (0 .. Public_Count - 1) := X;
      All_In (Public_Count .. All_In'Last) := W;
      SA.Allocate_Segs (PE.Shape_Of (Circuit.all), Segs);
      PE.Eval_Circuit (Circuit.all, All_In.all, Segs.all, Ok);
      SA.Release_Segs (Segs);
      Free (All_In);
      return Ok;
   end Circuit_Accepts;

   type Clause is
     (C_Public_Bits, C_Packed_Bits, C_Issuer_Ecdsa, C_Device_Ecdsa,
      C_Messages_Ok, C_Tags);

   function Clause_Holds (C : Clause; X : X_Array; W : W_Array)
     return Boolean is
   begin
      case C is
         when C_Public_Bits  => pragma Assert (R.Public_Bits (X));
         when C_Packed_Bits  => pragma Assert (R.Packed_Bits (W));
         when C_Issuer_Ecdsa => pragma Assert (R.Issuer_Ecdsa (X, W));
         when C_Device_Ecdsa => pragma Assert (R.Device_Ecdsa (X, W));
         when C_Messages_Ok  => pragma Assert (R.Messages_Ok (W));
         when C_Tags         => pragma Assert (R.Tags (X, W));
      end case;
      return True;
   exception
      when Ada.Assertions.Assertion_Error => return False;
   end Clause_Holds;

   function Relation_Holds (X : X_Array; W : W_Array) return Boolean is
   begin
      pragma Assert (R.Sig_Relation (X, W));
      return True;
   exception
      when Ada.Assertions.Assertion_Error => return False;
   end Relation_Holds;

   --  Append is named in full here and below: with Bytes in use, its
   --  ghost function Append (level SPARKlib_Full, off in this build) is
   --  visible too, and GNAT 16.1 then drops the call to the procedure
   --  of Ada.Strings.Unbounded as if it were ghost code.
   function Failing (X : X_Array; W : W_Array) return String is
      S : Unbounded_String;
   begin
      for C in Clause loop
         if not Clause_Holds (C, X, W) then
            Ada.Strings.Unbounded.Append (S, " " & C'Image);
         end if;
      end loop;
      return To_String (S);
   end Failing;

   procedure Report (Label : String; Ok : Boolean) is
   begin
      Cases := Cases + 1;
      if Ok then
         Put_Line ("ok   " & Label);
      else
         Failures := Failures + 1;
         Put_Line ("FAIL " & Label);
      end if;
   end Report;

   --  Expect_Holds: the honest case, the relation and the circuit both
   --  accept. Otherwise a mutation aimed at Aim: the circuit refuses,
   --  and Aim is among the clauses found false.
   procedure Check
     (Label : String; X : X_Array; W : W_Array;
      Expect_Holds : Boolean; Aim : Clause := C_Public_Bits)
   is
      C_Ok : constant Boolean := Circuit_Accepts (X, W);
      R_Ok : constant Boolean := Relation_Holds (X, W);
      Fail : constant String := (if R_Ok then "" else Failing (X, W));
   begin
      if C_Ok and then not R_Ok then
         Report (Label & ": the circuit accepts and the relation is false:"
                 & Fail, False);
      elsif Expect_Holds then
         Report (Label & ": circuit " & C_Ok'Image & ", relation "
                 & R_Ok'Image & Fail, C_Ok and then R_Ok);
      else
         if R_Ok then
            Weaker := Weaker + 1;
         end if;
         Report (Label & ": circuit " & C_Ok'Image & ", false:" & Fail,
                 not C_Ok and then Index (Fail, " " & Aim'Image) > 0);
      end if;
   end Check;

   ----------------------------------------------------------------------
   --  One document
   ----------------------------------------------------------------------

   --  Fixed pads and challenge, as in relation_cases.
   Ap : constant Mdoc_Mac.Pads :=
     [for I in Mdoc_Mac.Message_Index =>
        [for H in Mdoc_Mac.Half_Index =>
           (Limbs => [0 => Unsigned_64 (16#1000# + 2 * I + H),
                      1 => 16#A5A5_5A5A_0F0F_F0F0#])]];
   Av : constant GF2_128.Element :=
     (Limbs => [0 => 16#0123_4567_89AB_CDEF#, 1 => 16#FEDC_BA98_7654_3210#]);

   --  The inputs this project's builder and encoder make for the
   --  document, and its tags. Refused names why when Ok is False.
   procedure Prepare
     (Dir, Doc_Name : String; X0 : out X_Array; W0 : out W_Array;
      T : out Mdoc_Mac.Tags; Ok : out Boolean; Refused : out Unbounded_String)
   is
      D      : constant String := Dir & "/" & Doc_Name;
      Doc    : Byte_Access := Read_File (D & "/mdoc.bin");
      Tr     : Byte_Access := Read_File (D & "/transcript.bin");
      Type_S : constant String := Request_Field (D & "/request.txt", "doc_type");
      Pk_X   : constant F.Element :=
        Coordinate (Request_Field (D & "/request.txt", "pkx"));
      Pk_Y   : constant F.Element :=
        Coordinate (Request_Field (D & "/request.txt", "pky"));
      P      : Mdoc_Parse.Parsed_Mdoc;
      St     : Mdoc_Parse.Status;
      Cst    : Cbor_Parse.Status;
      WS     : Mdoc_Witness.Status;
      E2     : F.Element;
   begin
      X0 := [others => F.Zero];
      W0 := [others => F.Zero];
      T  := [others => GF2_128.Zero];
      Ok := False;
      Refused := Null_Unbounded_String;
      Mdoc_Parse.Parse (Doc.all, Tr.all, To_Bytes (Type_S), 7, P, St, Cst);
      if St /= Mdoc_Parse.Ok then
         Refused := To_Unbounded_String ("the parse refuses it, " & St'Image);
      else
         Mdoc_Witness.Sig_Witness (Doc.all, P, Pk_X, Pk_Y, Ap, W0, WS);
         if WS /= Mdoc_Witness.Ok then
            Refused :=
              To_Unbounded_String ("the builder refuses it, " & WS'Image);
         else
            T  := Mdoc_Mac.Legacy_Tags (Av, Ap, Mdoc_Witness.Messages (P));
            E2 := F.From_Canonical
              (F.Limbs_Of_Bytes
                 (Reversed (Device_Auth.Digest (Tr.all, To_Bytes (Type_S)))));
            Mdoc_Inputs.Sig_Inputs (Pk_X, Pk_Y, E2, T, Av, X0);
            Ok := True;
         end if;
      end if;
      Free (Doc);
      Free (Tr);
   end Prepare;

   --  The mutation of the clause Tags: one bit of the first tag
   --  flipped, still a bit.
   procedure Flip_Tag (X : in out X_Array) is
   begin
      X (X_Tags) := (if X (X_Tags) = F.Zero then F.One else F.Zero);
   end Flip_Tag;

   --  The control: the mutation of Tags checked as if it were honest.
   --  It must be counted as a failure with Tags found false; it is then
   --  taken out of the counts, and Control_Failed raised otherwise.
   procedure Control (Dir, Doc_Name : String) is
      X0      : X_Access := new X_Array;
      W0      : W_Access := new W_Array;
      T       : Mdoc_Mac.Tags;
      Ok      : Boolean;
      Refused : Unbounded_String;
      Before  : constant Natural := Failures;
      Counted : Boolean;
   begin
      Prepare (Dir, Doc_Name, X0.all, W0.all, T, Ok, Refused);
      if not Ok then
         Put_Line ("control " & Doc_Name & ": " & To_String (Refused));
         raise Control_Failed;
      end if;
      Flip_Tag (X0.all);
      Check ("control " & Doc_Name & " (a wrong case, to be counted as a"
             & " failure)", X0.all, W0.all, Expect_Holds => True);
      Counted := Failures = Before + 1
        and then Index (Failing (X0.all, W0.all), " " & C_Tags'Image) > 0;
      Free (X0);
      Free (W0);
      if not Counted then
         Put_Line ("control " & Doc_Name & ": not counted as a failure;"
                   & " the harness cannot report one");
         raise Control_Failed;
      end if;
      Failures := Before;
      Cases := Cases - 1;
      Put_Line ("ok   control " & Doc_Name & ": counted as a failure, then"
                & " taken out of the counts");
   end Control;

   procedure Run_Document (Dir, Doc_Name : String; Mutate : Boolean) is
      X0      : X_Access := new X_Array;
      W0      : W_Access := new W_Array;
      X       : X_Access := new X_Array;
      W       : W_Access := new W_Array;
      T       : Mdoc_Mac.Tags;
      Ok      : Boolean;
      Refused : Unbounded_String;
   begin
      Prepare (Dir, Doc_Name, X0.all, W0.all, T, Ok, Refused);
      if not Ok then
         Report (Doc_Name & ": " & To_String (Refused), False);
         Free (X0);
         Free (W0);
         Free (X);
         Free (W);
         return;
      end if;

      --  The tags and av decode as the encoder wrote them, and the
      --  lemma of the decoding applies to them.
      begin
         for J in Mdoc_Mac.Tag_Index loop
            pragma Assert (R.Bits_Layout (X0.all, X_Tags + 128 * J,
                                          T (J).Limbs (0)));
            R.Lemma_Gf_At (X0.all, X_Tags + 128 * J, T (J));
         end loop;
         R.Lemma_Gf_At (X0.all, X_Tags + 128 * 6, Av);
         pragma Assert (GF2_128."=" (R.Decode_Public (X0.all).Av, Av));
         Report ("public " & Doc_Name & ": Decode_Public is the encoder's",
                 True);
      exception
         when E : Ada.Assertions.Assertion_Error =>
            Report ("public " & Doc_Name & ": "
                    & Ada.Exceptions.Exception_Message (E), False);
      end;

      Check ("honest " & Doc_Name, X0.all, W0.all, Expect_Holds => True);

      if Mutate then
         --  Public_Bits: a tag's element that is no bit.
         X.all := X0.all;
         W.all := W0.all;
         X (X_Tags) := F.Of_Natural (2);
         Check ("mutation public_bits " & Doc_Name, X.all, W.all, False,
                C_Public_Bits);

         --  Packed_Bits: a pad's packed element off the four points.
         X.all := X0.all;
         W.all := W0.all;
         W (W_Macs) := F.Of_Natural (5);
         Check ("mutation packed_bits " & Doc_Name, X.all, W.all, False,
                C_Packed_Bits);

         --  Issuer_Ecdsa: an intermediate point of the issuer's loop.
         X.all := X0.all;
         W.all := W0.all;
         W (W_Issuer_Sig + O_Point_10) :=
           F.Add (W (W_Issuer_Sig + O_Point_10), F.One);
         Check ("mutation issuer_ecdsa " & Doc_Name, X.all, W.all, False,
                C_Issuer_Ecdsa);

         --  Device_Ecdsa: e2 off by one.
         X.all := X0.all;
         W.all := W0.all;
         X (X_E2) := F.Add (X (X_E2), F.One);
         Check ("mutation device_ecdsa " & Doc_Name, X.all, W.all, False,
                C_Device_Ecdsa);

         --  Messages_Ok: e off by one, which its MAC's message no
         --  longer equals (the issuer's check fails with it).
         X.all := X0.all;
         W.all := W0.all;
         W (W_E) := F.Add (W (W_E), F.One);
         Check ("mutation messages_ok " & Doc_Name, X.all, W.all, False,
                C_Messages_Ok);

         --  Tags: one bit of the first tag flipped, still a bit.
         X.all := X0.all;
         W.all := W0.all;
         Flip_Tag (X.all);
         Check ("mutation tags " & Doc_Name, X.all, W.all, False, C_Tags);
      end if;

      Free (X0);
      Free (W0);
      Free (X);
      Free (W);
   end Run_Document;

   ----------------------------------------------------------------------
   --  The list
   ----------------------------------------------------------------------

   Hdr  : CR.Header;
   CSt  : Circuit_Status.Status;
   F_In : Ada.Text_IO.File_Type;
   Seen : Unbounded_String;
   Controlled : Boolean := False;
begin
   if Argument_Count /= 3 then
      raise Usage;
   end if;
   Report ("the harness's layout is the package's", Layout_Agrees);
   declare
      B : Byte_Access := Read_File (Argument (1));
   begin
      CR.Read_Packed (B.all, False, [others => 0], Circuit, Hdr, CSt);
      Free (B);
   end;
   if CSt /= Circuit_Status.Ok then
      Put_Line ("FAIL the circuit: " & CSt'Image);
      Set_Exit_Status (1);
      return;
   end if;
   Open (F_In, In_File, Argument (2));
   while not End_Of_File (F_In) loop
      declare
         L : constant String := Trim (Get_Line (F_In), Ada.Strings.Both);
      begin
         if L'Length > 0 and then L (L'First) /= '#' then
            declare
               S1   : constant Natural := Index (L, " ");
               Name : constant String := L (L'First .. S1 - 1);
            begin
               --  Each document once; the rewritten ones are the hash
               --  circuit's matter.
               if Index (To_String (Seen), " " & Name & " ") = 0
                 and then Index (L, "rename=") = 0
               then
                  Ada.Strings.Unbounded.Append
                    (Seen, " " & Name & " ");
                  if not Controlled then
                     Control (Argument (3), Name);
                     Controlled := True;
                  end if;
                  Run_Document (Argument (3), Name,
                                Mutate => Index (L, "mutate") > 0);
               end if;
            end;
         end if;
      end;
   end loop;
   Close (F_In);
   if not Controlled then
      Put_Line ("FAIL the control: no document in the list");
      Set_Exit_Status (2);
      return;
   end if;
   Put_Line ("sig_relation_cases:" & Cases'Image & " cases," & Failures'Image
             & " failures," & Weaker'Image
             & " where the circuit refuses and the relation holds");
   Set_Exit_Status (if Failures = 0 then Success else Ada.Command_Line.Failure);
exception
   when Usage =>
      Put_Line ("usage: sig_relation_cases <signature circuit> <cases file>"
                & " <testcases dir>");
      Set_Exit_Status (2);
   when Control_Failed =>
      Put_Line ("FAIL the control: the harness cannot be trusted to report"
                & " a failure");
      Set_Exit_Status (2);
end Sig_Relation_Cases;
