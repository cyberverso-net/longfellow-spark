--  Circuit_Certificates: the certificate of the circuit checker as data
--  (ADR 0093, ADR 0094, ADR 0095), and its reader from bytes.
--
--  For each layer, in the order of the walk (from the last layer, which
--  reads the inputs, to layer 0), the certificate gives each wire's
--  number of slots. It carries no slot of any pair: the walk finds each
--  pair's slot among its wire's slots (ADR 0094). It carries no
--  coefficient, no meaning, no kind and no fact either: the checker
--  computes them from the circuit, and a wrong count makes it refuse.
--
--  Version 3 adds the bindings of the catalogue (ADR 0095), untrusted
--  as the counts are: for each binding point of the required set, in
--  its order, a declared variable or none; for each required assertion,
--  the circuit's term that realises it. The catalogue's check reads them
--  against the circuit and refuses a wrong one; a wrong binding can make
--  it refuse, not accept.
--
--  Version 4 has the layout of version 3 (ADR 0099). A number in the
--  section of assertions may also name one of the circuit's outputs,
--  numbered after all its terms; a version 3 certificate does not hold
--  the required set as it now stands.
--
--  The bytes, all integers ULEB128 as in the circuit file (Uleb128):
--
--    "LFCK"  magic
--    4       version
--    32      the identifier of the circuit the certificate is for
--    NL      the number of layers
--    then, for each layer from the last to 0:
--      NW      its wires (the layer's outputs)
--      NW times: the wire's slot count
--    NB      the binding points
--    NB times: 0 for none, or 1 + the zigzag of the bound variable less
--              the previous bound variable (0 before the first)
--    NA      the required assertions
--    NA times: the zigzag of the term less the previous term (0 before
--              the first); terms are numbered from 1 over the layers in
--              the order of the walk, and in a layer in the file's order;
--              output G of the circuit is the count of terms plus 1 + G
--
--  and nothing after. The zigzag of d is 2 d for d >= 0 and -2 d - 1
--  for d < 0. Read refuses a file that does not follow it, or whose
--  counts exceed the bounds below, with a status of its own; a file of
--  version 2, the walk's counts alone, or of version 3, with
--  Old_Version.
--
--  Documentation: docs/guide/10-certified-circuits.md, Section 3 and
--  the section on the catalogue. Decisions: ADR 0091 (the certificate),
--  ADR 0093 (the model), ADR 0094 (no hints), ADR 0095 (the bindings),
--  ADR 0099 (version 4).
--
--  Proof status: Silver (absence of run-time errors on any bytes, and
--  the Post of Read). Nothing here relates the certificate to a circuit:
--  the walk checks it against one.
--
--  Constant-time discipline (ADR 0006): NOT APPLICABLE, circuits and
--  their certificates are public data (ADR 0037; register row S4).

pragma SPARK_Mode (On);

with Bytes;      use Bytes;

package Circuit_Certificates is

   --  Capacities of the reader, above every circuit the checker accepts:
   --  the layers of Sumcheck_Algebra, and room for the one-attribute pair
   --  (3,366,957 wires on the hash circuit).
   Max_Layers    : constant := 64;
   Max_All_Wires : constant := 2 ** 23;
   Max_Count     : constant := 2 ** 16 - 1;

   --  The length of a linear meaning, besides the constant, that the
   --  checker's instances may take (ADR 0093: 3 for GF(2^128), 2 for
   --  P-256); a meaning then has at most four entries.
   subtype Form_Bound is Positive range 1 .. 3;

   --  The capacities an instance may take for its declared variables and
   --  for the slots of one layer: room above the measured values (ADR
   --  0093), small enough that sums of them with wire counts do not
   --  overflow.
   subtype Capacity is Positive range 1 .. 2 ** 26;

   --  The catalogue's capacities for the bindings (ADR 0095, the limits),
   --  and the largest variable or term a binding may name.
   Max_Bindings : constant := 2 ** 23;
   Max_Required : constant := 2 ** 19;
   Max_Ref      : constant := 2 ** 26;

   subtype Layer_Count is Natural range 0 .. Max_Layers;
   subtype Slot_Count is Natural range 0 .. Max_Count;

   --  The part of the flat arrays that is one layer's.
   type Layer_Span is record
      First_Wire : Natural;
      Wires      : Natural;
   end record;
   type Span_Array is array (Natural range <>) of Layer_Span;

   type Count_Array is array (Natural range <>) of Slot_Count;

   --  A binding: 0 for none, or a variable.
   subtype Binding is Natural range 0 .. Max_Ref;
   type Binding_Array is array (Natural range <>) of Binding;
   --  A term of the circuit, numbered from 1, or one of its outputs,
   --  numbered after the terms.
   subtype Term_Ref is Positive range 1 .. Max_Ref;
   type Term_Ref_Array is array (Natural range <>) of Term_Ref;

   --  Layers (I) is the I-th layer of the walk: the circuit's layer
   --  NL - I. The spans tile the array of counts in that order;
   --  First_Wire is an offset: wire J of the layer (from 0) is
   --  Counts (First_Wire + J + 1). Bindings and Asserts are the
   --  catalogue's section, in the order of the required set.
   type Certificate
     (NL : Layer_Count; NW : Natural; NB : Natural; NA : Natural)
   is record
      Circuit_Id : Bytes_32;
      Layers     : Span_Array (1 .. NL);
      Counts     : Count_Array (1 .. NW);
      Bindings   : Binding_Array (1 .. NB);
      Asserts    : Term_Ref_Array (1 .. NA);
   end record;

   --  The spans tile the array, layer after layer, from the first entry
   --  to the last: no entry outside a span.
   function Spans_Ok (K : Certificate) return Boolean is
     (K.NW <= Max_All_Wires
      and then (K.NL = 0 or else K.Layers (1).First_Wire = 0)
      and then (for all I in 1 .. K.NL =>
                  K.Layers (I).Wires <= K.NW
                  and then K.Layers (I).First_Wire
                             <= K.NW - K.Layers (I).Wires)
      and then (for all I in 2 .. K.NL =>
                  K.Layers (I).First_Wire
                    = K.Layers (I - 1).First_Wire + K.Layers (I - 1).Wires)
      and then (if K.NL = 0 then K.NW = 0
                else K.Layers (K.NL).First_Wire + K.Layers (K.NL).Wires
                     = K.NW))
   with Global => null;

   type Cert_Access is access Certificate;

   type Status is
     (Ok,
      Bad_Magic,          --  not "LFCK"
      Old_Version,        --  version 2 or 3
      Bad_Version,        --  a version other than 2, 3 or 4
      Truncated,          --  the bytes end inside the certificate
      Bad_Integer,        --  an integer of more than four bytes
      Bound_Exceeded,     --  a count, variable or term beyond the
                          --  capacities above
      Too_Many_Bindings,  --  more than Max_Bindings binding points or
                          --  Max_Required assertions
      Trailing);          --  bytes after the certificate

   procedure Read
     (B  : Byte_Array;
      K  : out Cert_Access;
      St : out Status)
   with
     Global => null,
     Pre    => B'First = 0,
     Post   => (St = Ok) = (K /= null)
               and then (if St = Ok then
                           Spans_Ok (K.all)
                           and then K.NB <= Max_Bindings
                           and then K.NA <= Max_Required);

   procedure Free (K : in out Cert_Access) with
     Global => null,
     Post   => K = null;

end Circuit_Certificates;
