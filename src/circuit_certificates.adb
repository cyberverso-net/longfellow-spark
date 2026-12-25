pragma SPARK_Mode (On);

with Ada.Unchecked_Deallocation;
with Proof_Levels;
with Uleb128;

package body Circuit_Certificates is

   Magic : constant Byte_Array (0 .. 3) :=
     [Character'Pos ('L'), Character'Pos ('F'),
      Character'Pos ('C'), Character'Pos ('K')];

   --  One integer at Pos; Ok False with St set when it cannot be read.
   procedure Next
     (B   : Byte_Array;
      Pos : in out Natural;
      V   : out Natural;
      St  : in out Status)
   with
     Global => null,
     Pre    => B'First = 0 and then Pos <= B'Length and then St = Ok,
     Post   => Pos <= B'Length
               and then (if St = Ok then V <= Uleb128.Max_Value else V = 0)
   is
      Val  : Uleb128.Value;
      Good : Boolean;
      Long : Boolean;
   begin
      Uleb128.Read (B, Pos, Val, Good, Long);
      if Good then
         V := Val;
      else
         V := 0;
         St := (if Long then Bad_Integer else Truncated);
      end if;
   end Next;

   --  The header: magic, version, identifier, layer count.
   procedure Header
     (B   : Byte_Array;
      Pos : out Natural;
      Id  : out Bytes_32;
      NL  : out Layer_Count;
      St  : out Status)
   with
     Global => null,
     Pre    => B'First = 0,
     Post   => Pos <= B'Length
   is
      V : Natural;
   begin
      Id := [others => 0];
      NL := 0;
      Pos := 0;
      St := Ok;
      if B'Length < 4 then
         St := Truncated;
         return;
      end if;
      if B (0 .. 3) /= Magic then
         St := Bad_Magic;
         return;
      end if;
      Pos := 4;
      Next (B, Pos, V, St);
      if St /= Ok then
         return;
      end if;
      if V = 2 or else V = 3 then
         St := Old_Version;
         return;
      elsif V /= 4 then
         St := Bad_Version;
         return;
      end if;
      if B'Length - Pos < 32 then
         St := Truncated;
         return;
      end if;
      Id := B (Pos .. Pos + 31);
      Pos := Pos + 32;
      Next (B, Pos, V, St);
      if St /= Ok then
         return;
      end if;
      if V > Max_Layers then
         St := Bound_Exceeded;
         return;
      end if;
      NL := V;
   end Header;

   --  The value Prev + d from the zigzag Z of d; Good False when it is
   --  not in 1 .. Max_Ref.
   procedure Unzig
     (Z    : Natural;
      Prev : Natural;
      V    : out Natural;
      Good : out Boolean)
   with
     Global => null,
     Pre    => Z <= Uleb128.Max_Value and then Prev <= Max_Ref,
     Post   => (if Good then V in 1 .. Max_Ref else V = 0)
   is
      D : constant Natural := (if Z mod 2 = 0 then Z / 2 else Z / 2 + 1);
   begin
      V := 0;
      Good := False;
      if Z mod 2 = 0 then
         if D <= Max_Ref - Prev and then Prev + D >= 1 then
            V := Prev + D;
            Good := True;
         end if;
      elsif D < Prev then
         V := Prev - D;
         Good := True;
      end if;
   end Unzig;

   --  The catalogue's section from Pos: its two counts, and every entry
   --  read and decoded.
   procedure Section
     (B    : Byte_Array;
      Pos  : in out Natural;
      NB   : out Natural;
      NA   : out Natural;
      St   : out Status)
   with
     Global => null,
     Pre    => B'First = 0 and then Pos <= B'Length,
     Post   => Pos <= B'Length
               and then (if St = Ok then
                           NB <= Max_Bindings and then NA <= Max_Required)
   is
      E    : Natural;
      V    : Natural;
      Prev : Natural := 0;
      Good : Boolean;
   begin
      NA := 0;
      St := Ok;
      Next (B, Pos, NB, St);
      if St /= Ok then
         NB := 0;
         return;
      end if;
      if NB > Max_Bindings then
         NB := 0;
         St := Too_Many_Bindings;
         return;
      end if;
      for I in 1 .. NB loop
         Next (B, Pos, E, St);
         if St /= Ok then
            return;
         end if;
         if E /= 0 then
            Unzig (E - 1, Prev, V, Good);
            if not Good then
               St := Bound_Exceeded;
               return;
            end if;
            Prev := V;
         end if;
         pragma Loop_Invariant
           (St = Ok and then Pos <= B'Length and then Prev <= Max_Ref
            and then NB <= Max_Bindings);
      end loop;
      Next (B, Pos, NA, St);
      if St /= Ok then
         NA := 0;
         return;
      end if;
      if NA > Max_Required then
         NA := 0;
         St := Too_Many_Bindings;
         return;
      end if;
      Prev := 0;
      for I in 1 .. NA loop
         Next (B, Pos, E, St);
         if St /= Ok then
            return;
         end if;
         Unzig (E, Prev, V, Good);
         if not Good then
            St := Bound_Exceeded;
            return;
         end if;
         Prev := V;
         pragma Loop_Invariant
           (St = Ok and then Pos <= B'Length and then Prev <= Max_Ref
            and then NB <= Max_Bindings and then NA <= Max_Required);
      end loop;
   end Section;

   --  The same bytes, accepted by Section, stored into K, whose
   --  discriminants are the counts Section read; the layers and counts
   --  of K are kept.
   procedure Fill_Section
     (B    : Byte_Array;
      Pos  : in out Natural;
      K    : in out Certificate;
      St   : out Status)
   with
     Global => null,
     Pre    => B'First = 0 and then Pos <= B'Length,
     Post   => (Runtime    => Pos <= B'Length,
                Proof_Only =>
                  K.Circuit_Id = K.Circuit_Id'Old
                  and then K.Layers = K.Layers'Old
                  and then K.Counts = K.Counts'Old)
   is
      E    : Natural;
      N    : Natural;
      V    : Natural;
      Prev : Natural := 0;
      Good : Boolean;
   begin
      St := Ok;
      Next (B, Pos, N, St);
      if St /= Ok then
         return;
      end if;
      if N /= K.NB then
         St := Bound_Exceeded;
         return;
      end if;
      for I in 1 .. K.NB loop
         Next (B, Pos, E, St);
         if St /= Ok then
            return;
         end if;
         K.Bindings (I) := 0;
         if E /= 0 then
            Unzig (E - 1, Prev, V, Good);
            if not Good then
               St := Bound_Exceeded;
               return;
            end if;
            K.Bindings (I) := V;
            Prev := V;
         end if;
         pragma Loop_Invariant
           (St = Ok and then Pos <= B'Length and then Prev <= Max_Ref);
      end loop;
      Next (B, Pos, N, St);
      if St /= Ok then
         return;
      end if;
      if N /= K.NA then
         St := Bound_Exceeded;
         return;
      end if;
      Prev := 0;
      for I in 1 .. K.NA loop
         Next (B, Pos, E, St);
         if St /= Ok then
            return;
         end if;
         Unzig (E, Prev, V, Good);
         if not Good then
            St := Bound_Exceeded;
            return;
         end if;
         K.Asserts (I) := V;
         Prev := V;
         pragma Loop_Invariant
           (St = Ok and then Pos <= B'Length and then Prev <= Max_Ref);
      end loop;
   end Fill_Section;

   --  The first pass: the total of wires, every integer read and
   --  bounded, and nothing after the last layer.
   procedure Scan
     (B     : Byte_Array;
      Start : Natural;
      NL    : Layer_Count;
      NW    : out Natural;
      NB    : out Natural;
      NA    : out Natural;
      St    : out Status)
   with
     Global => null,
     Pre    => B'First = 0 and then Start <= B'Length,
     Post   => (if St = Ok then
                  NW <= Max_All_Wires and then NB <= Max_Bindings
                  and then NA <= Max_Required)
   is
      Pos : Natural := Start;
      W   : Natural;
      C   : Natural;
   begin
      NW := 0;
      NB := 0;
      NA := 0;
      St := Ok;
      for I in 1 .. NL loop
         Next (B, Pos, W, St);
         if St /= Ok then
            return;
         end if;
         if W > Max_All_Wires - NW then
            St := Bound_Exceeded;
            return;
         end if;
         NW := NW + W;
         for J in 1 .. W loop
            Next (B, Pos, C, St);
            if St /= Ok then
               return;
            end if;
            if C > Max_Count then
               St := Bound_Exceeded;
               return;
            end if;
            pragma Loop_Invariant (St = Ok and then Pos <= B'Length);
         end loop;
         pragma Loop_Invariant
           (St = Ok and then Pos <= B'Length and then NW <= Max_All_Wires
            and then NB = 0 and then NA = 0);
      end loop;
      Section (B, Pos, NB, NA, St);
      if St /= Ok then
         return;
      end if;
      if Pos /= B'Length then
         St := Trailing;
      end if;
   end Scan;

   --  The second pass, over bytes the first pass accepted: the integers
   --  are read again, in the same order, into K.
   procedure Fill
     (B     : Byte_Array;
      Start : Natural;
      K     : in out Certificate;
      St    : out Status)
   with
     Global => null,
     Pre    => B'First = 0 and then Start <= B'Length
               and then K.NW <= Max_All_Wires,
     Post   => (if St = Ok then Spans_Ok (K))
   is
      Pos : Natural := Start;
      W   : Natural;
      C   : Natural;
      FW  : Natural := 0;
   begin
      St := Ok;
      for I in 1 .. K.NL loop
         K.Layers (I) := (First_Wire => FW, Wires => 0);
         Next (B, Pos, W, St);
         if St /= Ok then
            return;
         end if;
         if W > K.NW - FW then
            St := Bound_Exceeded;
            return;
         end if;
         K.Layers (I) := (First_Wire => FW, Wires => W);
         for J in 1 .. W loop
            Next (B, Pos, C, St);
            if St /= Ok then
               return;
            end if;
            if C > Max_Count then
               St := Bound_Exceeded;
               return;
            end if;
            K.Counts (FW + J) := C;
            pragma Loop_Invariant (St = Ok and then Pos <= B'Length);
         end loop;
         FW := FW + W;
         pragma Loop_Invariant
           (St = Ok and then Pos <= B'Length
            and then FW <= K.NW
            and then K.Layers (1).First_Wire = 0
            and then (for all L in 1 .. I =>
                        K.Layers (L).Wires <= K.NW
                        and then K.Layers (L).First_Wire
                                   <= K.NW - K.Layers (L).Wires)
            and then (for all L in 2 .. I =>
                        K.Layers (L).First_Wire
                          = K.Layers (L - 1).First_Wire
                            + K.Layers (L - 1).Wires)
            and then FW = K.Layers (I).First_Wire + K.Layers (I).Wires);
      end loop;
      --  The spans end at the first pass's total. The second pass reads
      --  the same bytes, so this refuses nothing the first accepted; it
      --  states the end of the tiling where the proof sees it.
      if St = Ok and then FW /= K.NW then
         St := Bound_Exceeded;
      end if;
      if St = Ok then
         Fill_Section (B, Pos, K, St);
      end if;
   end Fill;

   procedure Read
     (B  : Byte_Array;
      K  : out Cert_Access;
      St : out Status)
   is
      Pos : Natural;
      Id  : Bytes_32;
      NL  : Layer_Count;
      NW  : Natural;
      NB  : Natural;
      NA  : Natural;
   begin
      K := null;
      Header (B, Pos, Id, NL, St);
      if St /= Ok then
         return;
      end if;
      Scan (B, Pos, NL, NW, NB, NA, St);
      if St /= Ok then
         return;
      end if;
      K := new Certificate'
        (NL => NL, NW => NW, NB => NB, NA => NA,
         Circuit_Id => Id,
         Layers     => [others => (others => 0)],
         Counts     => [others => 0],
         Bindings   => [others => 0],
         Asserts    => [others => 1]);
      Fill (B, Pos, K.all, St);
      if St /= Ok then
         Free (K);
      end if;
   end Read;

   procedure Free (K : in out Cert_Access) is
      procedure Dispose is new Ada.Unchecked_Deallocation
        (Certificate, Cert_Access);
   begin
      Dispose (K);
   end Free;

end Circuit_Certificates;
