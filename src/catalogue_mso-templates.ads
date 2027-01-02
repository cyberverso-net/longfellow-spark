--  The templates of the gadgets of the rest of the hash circuit
--  (ADR 0099), over the engine of the run that instantiates them, in
--  the order of upstream's code at 0d92f80c:
--  - Logic, lib/circuits/logic/logic.h: lt_reduce over any width, eq0,
--    veqmask, mux and vmux, parallel_prefix_add (vadd), assert_sum;
--  - Routing::shift, lib/circuits/logic/routing.h, unroll 3;
--  - CborByteDecoder::decode_one_v8,
--    lib/circuits/cbor_parser/cbor_byte_decoder.h;
--  - check_cbor_length, lib/circuits/mdoc/mdoc_hash.h 351 to 388;
--  - MACGF2::verify_mac, lib/circuits/mac/mac_circuit.h 164 to 174.
--  The gadgets of Catalogue_Hash.Templates are used as they are.
--
--  The places of the third kind of binding point (ADR 0099, point 6)
--  that these templates name, each a binding point when its value is
--  not a short linear form:
--  - the leaf a (i) + b (i) of lt_reduce, where b (i) reads a declared
--    variable, when the caller asks for it (check_index);
--  - the output of mux;
--  - each bit of the sum of vadd;
--  - in check_cbor_length, the bits of the head and of the byte after
--    it, the field's length, and the outputs of lor.
--  The other two places, the length bits of check_index and the
--  comparison j < len of the item's fields, are named in
--  Catalogue_Mso.Run.
--
--  Nothing here is trusted.
--
--  Proof status: free of run-time errors (Silver); each template keeps
--  the engine's state and the witness of the run. Partition catalogue.
--
--  Constant time: NOT APPLICABLE. The templates run over public data,
--  the circuit and its certificate.

pragma SPARK_Mode (On);

with Interfaces; use Interfaces;
with GF2_128;
with Catalogue_Hash.Templates;

generic
   --  The engine of the run that instantiates the templates.
   E : in out CE.Engine;
package Catalogue_Mso.Templates is

   package CV renames CH.CVG;
   package Gd is new Catalogue_Hash.Templates (E);

   use type GF2_128.Element;

   subtype Value is CV.Value;
   subtype Bit_Vector is CH.Bit_Vector;
   subtype Byte_Bits is CH.Bit_Vector (0 .. 7);
   subtype Len_Bits is CH.Bit_Vector (0 .. 11);

   --  Bytes as bits, the bit of weight 2 ** T at T. Tables of bytes
   --  are kept on the heap: a value holds up to 129 terms.
   type Byte_Table is array (Natural range <>) of Byte_Bits;
   type Table_Ptr is access Byte_Table;
   type Vector_Ptr is access Bit_Vector;


   function All_Valid (A : Bit_Vector) return Boolean is
     (for all I in A'Range => CV.Valid (A (I)));

   function All_Valid (A : Byte_Table) return Boolean is
     (for all I in A'Range => All_Valid (A (I)));

   function Ok (Cx : CE.Context; K : CC.Certificate) return Boolean
     renames Gd.Ok;

   function Wit (Cx : CE.Context; K : CC.Certificate) return Boolean
   is (CE.Run_Ok (CE.Run, E, Cx, K))
   with Ghost => Proof_Only, Pre => CE.Context_Ok (Cx);

   function Kept (S0 : CE.Status) return Boolean is
     (E.St = S0 or else E.St /= CE.Running)
   with Ghost => Proof_Only;

   --  The value reads a variable at or above First, a declared one
   --  when First is the circuit's count of inputs.
   function Declared (X : Value; First : Natural) return Boolean is
     (for some I in 1 .. X.N =>
        (for some J in 1 .. X.T (I).M.D => X.T (I).M.V (J) >= First));

   --  The records of the last place and the last comparison, which
   --  the callers copy to their instances' records.
   Last_Place : CE.Place_Rec :=
     (Made => False, Pt => CE.No_Point,
      Before | After => CV.Zero_Value)
   with Ghost => Proof_Only;

   Last_Wlt : Wlt_Table := [others => [others => No_Wlt_Cell]]
   with Ghost => Proof_Only;

   --  A place a template names (ADR 0099, point 6): a binding point
   --  when the value is not a short linear form.
   procedure Place
     (Cx : CE.Context; K : CC.Certificate; X : in out Value)
   with Pre  =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then CV.Valid (X)),
        Post =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then Kept (E.St'Old)
              and then CV.Valid (X)
              and then
              (if E.St = CE.Running then
                 CE.Place_Ok (Last_Place, Cx)
                 and then CV.Same_Value (Last_Place.Before, X'Old)
                 and then CV.Same_Value (Last_Place.After, X)));

   --  lt_reduce, logic.h 1182 to 1197, over any width. With Leaf, the
   --  leaf a (i) + b (i) is a binding point where b (i) reads a
   --  declared variable (check_index, mdoc_hash.h 316 to 320).
   procedure Lt_Reduce
     (Cx : CE.Context; K : CC.Certificate;
      I0, I1 : Natural; A, B : Bit_Vector; Leaf : Boolean;
      Eq, Lt : out Value)
   with Pre  =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then All_Valid (A)
              and then All_Valid (B)
              and then I0 < I1
              and then I0 >= A'First and then I0 >= B'First
              and then A'Last < Natural'Last and then B'Last < Natural'Last
              and then I1 <= A'Last + 1 and then I1 <= B'Last + 1
              and then I1 <= Wide_Pos'Last),
        Post =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then Kept (E.St'Old)
              and then CV.Valid (Eq) and then CV.Valid (Lt)
              and then
              (if E.St = CE.Running then
                 Wlt_Ok (Last_Wlt, I0, I1, A, B, Cx)
                 and then CV.Same_Value (Last_Wlt (I1) (I0).Eq, Eq)
                 and then CV.Same_Value (Last_Wlt (I1) (I0).Lt, Lt))),
        Subprogram_Variant => (Decreases => I1 - I0);

   --  vlt, logic.h 934 to 937: A below B, both from 0, of one width.
   procedure Vlt
     (Cx : CE.Context; K : CC.Certificate;
      A, B : Bit_Vector; Leaf : Boolean; R : out Value)
   with Pre  =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then All_Valid (A)
              and then All_Valid (B)
              and then A'First = 0 and then B'First = 0
              and then A'Last = B'Last and then A'Last < Wide_Pos'Last),
        Post =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then Kept (E.St'Old)
              and then CV.Valid (R)
              and then
              (if E.St = CE.Running and then A'Length > 0 then
                 Wlt_Ok (Last_Wlt, 0, A'Last + 1, A, B, Cx)
                 and then CV.Same_Value (Last_Wlt (A'Last + 1) (0).Lt, R)));

   --  eq_reduce against the constant V, of A's width up to 8
   --  (veq, logic.h 925 to 932).
   procedure Veq
     (Cx : CE.Context; K : CC.Certificate;
      A : Bit_Vector; V : Unsigned_64; R : out Value)
   with Pre  =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then All_Valid (A)
              and then A'First = 0 and then A'Last in 0 .. 7),
        Post =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then Kept (E.St'Old)
              and then CV.Valid (R));

   --  eq0, logic.h 1213 to 1224: every bit of A from I0 to I1 - 1 is
   --  zero, by halves.
   procedure Eq0
     (Cx : CE.Context; K : CC.Certificate;
      I0, I1 : Natural; A : Bit_Vector; R : out Value)
   with Pre  =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then All_Valid (A)
              and then I0 >= A'First and then A'Last < Natural'Last
              and then I1 <= A'Last + 1),
        Post =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then Kept (E.St'Old)
              and then CV.Valid (R)),
        Subprogram_Variant => (Decreases => I1 - I0);

   --  veqmask, logic.h 957 to 969: the bits of A under Mask equal
   --  those of Val.
   procedure Veqmask
     (Cx : CE.Context; K : CC.Certificate;
      A : Bit_Vector; Mask, Val : Unsigned_64; R : out Value)
   with Pre  =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then All_Valid (A)
              and then A'First = 0 and then A'Last in 0 .. 7),
        Post =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then Kept (E.St'Old)
              and then CV.Valid (R));

   --  mux, logic.h 302 to 307: C ? T : F. Its output is a place.
   procedure Mux
     (Cx : CE.Context; K : CC.Certificate;
      C, T, F : Value; R : out Value)
   with Pre  =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then CV.Valid (C)
              and then CV.Valid (T) and then CV.Valid (F)),
        Post =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then Kept (E.St'Old)
              and then CV.Valid (R));

   --  vmux, logic.h 1027 to 1033, of twelve bits.
   procedure Vmux
     (Cx : CE.Context; K : CC.Certificate;
      Sel : Value; V1, V0 : Len_Bits; R : out Len_Bits)
   with Pre  =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then CV.Valid (Sel)
              and then All_Valid (V1) and then All_Valid (V0)),
        Post =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then Kept (E.St'Old)
              and then All_Valid (R));

   --  vadd, logic.h 913 to 918, of twelve bits: parallel_prefix_add,
   --  440 to 443, by generic_gp_add, 1136 to 1157, with sklansky_scan,
   --  1120 to 1130. Each bit of the sum is a place.
   procedure Vadd
     (Cx : CE.Context; K : CC.Certificate;
      A, B : Len_Bits; C : out Len_Bits)
   with Pre  =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then All_Valid (A)
              and then All_Valid (B)),
        Post =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then Kept (E.St'Old)
              and then All_Valid (C));

   --  assert_sum, logic.h 399 to 425, of twelve bits: C = A + B.
   procedure Assert_Sum
     (Cx : CE.Context; K : CC.Certificate;
      C, A, B : Len_Bits)
   with Pre  =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then All_Valid (C)
              and then All_Valid (A) and then All_Valid (B)),
        Post =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then Kept (E.St'Old));

   --  Routing::shift, routing.h 217 to 257, with unroll 3, of a twelve
   --  bit amount: B (I) = A (I + amount) for I < Count, the zero byte
   --  past the end of A. A is N bytes of input variables, byte P's bit
   --  T at First + 8 P + T. B is allocated here; its rows from Count
   --  on are the routing's work, not the result. The records are
   --  Last_Shift's, and B's rows are its last table's.
   Last_Shift : Shift_Rec := No_Shift_Rec
   with Ghost => Proof_Only;

   --  A table of bytes as the records hold it.
   function To_Sh (Tb : Byte_Table) return Sh_Table is
     ([for I in Sh_Row =>
         (if I in Tb'Range then Tb (I) else [others => CV.Zero_Value])])
   with Ghost => Proof_Only;

   procedure Shift
     (Cx : CE.Context; K : CC.Certificate;
      Amount : Len_Bits; Count : Positive; First, N : Natural;
      B : out Table_Ptr)
   with Pre  =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then All_Valid (Amount)
              and then Count <= 1024 and then N <= 4096
              and then First <= Natural'Last - 8 * 4096),
        Post =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then Kept (E.St'Old)
              and then B /= null and then B'First = 0
              and then B'Last = Sh_Rows (Count, N) - 1
              and then B'Last >= Count - 1 and then All_Valid (B.all)
              and then
              (if E.St = CE.Running then
                 Shift_Ok (Last_Shift, Amount, Count, N, First, Cx)
                 and then
                 (for all I in 0 .. Sh_Rows (Count, N) - 1 =>
                    (for all W in Byte_Bit =>
                       CV.Same_Value
                         (B (I) (W), Last_Shift.Sn (4) (I) (W))))));

   --  assert_bytes_at, mdoc_hash.h 322 to 328: the bytes of B from
   --  From on are Want. The records are Last_Bytes'.
   Last_Bytes : Ab_Recs := No_Ab_Recs
   with Ghost => Proof_Only;

   procedure Assert_Bytes_At
     (Cx : CE.Context; K : CC.Certificate;
      B : Byte_Table; From : Natural; Want : Byte_List)
   with Pre  =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then All_Valid (B)
              and then Want'First = 0 and then Want'Last in 0 .. 63
              and then From >= B'First and then From <= 4096
              and then From + Want'Last <= B'Last
              and then From + Want'Last <= Sh_Row'Last),
        Post =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then Kept (E.St'Old)
              and then
              (if E.St = CE.Running then
                 Bytes_Ok (Last_Bytes, To_Sh (B), From, Want, Cx)));

   --  The fields of decode_one_v8 that check_cbor_length reads.
   type Cbor_Fields is record
      Count24, Count25, Count26, Count27 : Value;
      Length_Plus_Next : Value;
      Invalid          : Value;
   end record;

   function Fields_Valid (F : Cbor_Fields) return Boolean is
     (CV.Valid (F.Count24) and then CV.Valid (F.Count25)
      and then CV.Valid (F.Count26) and then CV.Valid (F.Count27)
      and then CV.Valid (F.Length_Plus_Next) and then CV.Valid (F.Invalid));

   --  decode_one_v8, cbor_byte_decoder.h 67 to 113. The fields read by
   --  nothing here (arrayp, mapp, count_is_next_v8 and the counters)
   --  make no assertion and are not made. The outputs of lor are
   --  places.
   procedure Decode_One_V8
     (Cx : CE.Context; K : CC.Certificate;
      V : Byte_Bits; F : out Cbor_Fields)
   with Pre  =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then All_Valid (V)),
        Post =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then Kept (E.St'Old)
              and then Fields_Valid (F));

   --  check_cbor_length, mdoc_hash.h 351 to 388: the CBOR head at byte
   --  H of B and the length of the field. The bits of bytes H and
   --  H + 1, and those of Len, are places where the function takes
   --  them; B and Len keep the placed values.
   procedure Check_Cbor_Length
     (Cx : CE.Context; K : CC.Certificate;
      B : in out Byte_Table; Len : in out Len_Bits; H : Natural;
      Atom : Boolean)
   with Pre  =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then All_Valid (B)
              and then All_Valid (Len)
              and then H < 4096 and then H >= B'First
              and then H + 1 <= B'Last),
        Post =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then Kept (E.St'Old)
              and then All_Valid (B) and then All_Valid (Len));

   --  verify_mac, mac_circuit.h 164 to 174, for one message of 256 bit
   --  inputs, bit I at First + I: each half of the tag is (av + pad)
   --  times the half of the message packed, pack 178 to 186.
   procedure Verify_Mac
     (Cx : CE.Context; K : CC.Certificate;
      Mac0, Mac1, Av, Pad0, Pad1 : Value; First : Natural)
   with Pre  =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then CV.Valid (Mac0)
              and then CV.Valid (Mac1) and then CV.Valid (Av)
              and then CV.Valid (Pad0) and then CV.Valid (Pad1)
              and then First <= Natural'Last - 256),
        Post =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then Kept (E.St'Old));

end Catalogue_Mso.Templates;
