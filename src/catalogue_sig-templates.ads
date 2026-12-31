--  The templates of upstream's logic gadgets over the base field of
--  P-256 (lib/circuits/logic/logic.h at 0d92f80c): the engine's
--  operations, lnot, land, lxor (lxor_aux for a prime field) and
--  assert_eq_bit. Each runs the gadget's operations over the engine in
--  the order of upstream's code and keeps the record of its last
--  instance, which the caller copies to its place in the layout.
--
--  A generic child of Catalogue_Sig, instantiated inside a run on that
--  run's engine, as Catalogue_Hash.Templates is.
--
--  Nothing here is trusted. The records and the contracts are ghost.
--
--  Proof status: proved in each instance (Gold on the records, Silver
--  on the engine's operations). Partition catalogue-sig.
--
--  Constant time: NOT APPLICABLE. The templates run over public data,
--  the circuit and its certificate.

pragma SPARK_Mode (On);

generic
   --  The engine of the run that instantiates the templates.
   E : in out CE.Engine;
package Catalogue_Sig.Templates is

   subtype Value is CV.Value;

   --  The run's state, and the context.
   function Ok (Cx : CE.Context; K : CC.Certificate)
     return Boolean
   is (CE.Engine_Ok (E, K) and then CE.Context_Ok (Cx));

   --  The witness holds while the run is not refused (ADR 0095).
   function Wit (Cx : CE.Context; K : CC.Certificate)
     return Boolean
   is (CE.Run_Ok (CE.Run, E, Cx, K))
   with Ghost => Proof_Only, Pre => CE.Context_Ok (Cx);

   --  A refusal is kept: a status other than Running stays.
   function Kept (S0 : CE.Status) return Boolean is
     (E.St = S0 or else E.St /= CE.Running)
   with Ghost => Proof_Only;

   --  The records of the last subtraction, not, xor, and assertion of
   --  equal bits.
   Last_Ng  : Value := CV.Zero_Value with Ghost => Proof_Only;
   Last_Not : Not_Rec := No_Not with Ghost => Proof_Only;
   Last_Xor : Xor_Rec := No_Xor with Ghost => Proof_Only;
   Last_Eqb : Eqb_Rec := No_Eqb with Ghost => Proof_Only;

   function Const (C : Element) return Value is (CV.Const (C))
   with Post => CV.Valid (Const'Result);

   --  The engine's operations.

   procedure Add
     (Cx : CE.Context; K : CC.Certificate;
      X, Y : Value; R : out Value)
   with Pre  =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then CV.Valid (X)
              and then CV.Valid (Y)),
        Post =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K)
              and then Kept (E.St'Old) and then CV.Valid (R)
              and then
              (if E.St = CE.Running then
                 CV.Model_Fits and then CV.Is_Sum (R, X, Y)));

   procedure Scale
     (Cx : CE.Context; K : CC.Certificate;
      C : Element; X : Value; R : out Value)
   with Pre  =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then CV.Valid (X)),
        Post =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K)
              and then Kept (E.St'Old) and then CV.Valid (R)
              and then
              (if E.St = CE.Running then
                 CV.Model_Fits and then CV.Is_Scaled (R, C, X)));

   --  X - Y, as upstream's sub writes it: X + (-1) Y.
   procedure Sub
     (Cx : CE.Context; K : CC.Certificate;
      X, Y : Value; R : out Value)
   with Pre  =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then CV.Valid (X)
              and then CV.Valid (Y)),
        Post =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K)
              and then Kept (E.St'Old) and then CV.Valid (R)
              and then
              (if E.St = CE.Running then
                 CV.Model_Fits
                 and then CV.Is_Scaled (Last_Ng, SA.Neg (SA.One), Y)
                 and then CV.Is_Sum (R, X, Last_Ng)));

   procedure Times
     (Cx : CE.Context; K : CC.Certificate;
      X, Y : Value; R : out Value;
      Pts  : CE.Point_Flags := CE.All_Points)
   with Pre  =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then CV.Valid (X)
              and then CV.Valid (Y)),
        Post =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K)
              and then Kept (E.St'Old) and then CV.Valid (R)
              and then
              (if E.St = CE.Running then
                 CE.Times_Ok (CE.Last_Times, Cx)
                 and then CV.Same_Value (CE.Last_Times.X, X)
                 and then CV.Same_Value (CE.Last_Times.Y, Y)
                 and then CV.Same_Value (CE.Last_Times.R, R)));

   procedure Assert0
     (Cx : CE.Context; K : CC.Certificate;
      X : Value)
   with Pre  =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then CV.Valid (X)),
        Post =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then Kept (E.St'Old)
              and then
              (if E.St = CE.Running then
                 CE.Done_Ok (CE.Last_Assert, X, Cx)));

   ----------------------------------------------------------------
   --  Logic, lib/circuits/logic/logic.h
   ----------------------------------------------------------------

   --  lnot, 236 to 242: 1 - x.
   procedure Lnot
     (Cx : CE.Context; K : CC.Certificate;
      X : Value; R : out Value)
   with Pre  =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then CV.Valid (X)),
        Post =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then Kept (E.St'Old)
              and then CV.Valid (R)
              and then
              (if E.St = CE.Running then Not_Ok (Last_Not, X, R)));

   --  land, 244 to 247: a b.
   procedure Land
     (Cx : CE.Context; K : CC.Certificate;
      A, B : Value; R : out Value)
   with Pre  =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then CV.Valid (A)
              and then CV.Valid (B)),
        Post =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then Kept (E.St'Old)
              and then CV.Valid (R)
              and then
              (if E.St = CE.Running then
                 And_Ok (CE.Last_Times, A, B, R, Cx)));

   --  lxor, 258 to 263, over a prime field (lxor_aux, 1071 to 1081).
   procedure Lxor
     (Cx : CE.Context; K : CC.Certificate;
      A, B : Value; R : out Value)
   with Pre  =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then CV.Valid (A)
              and then CV.Valid (B)),
        Post =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then Kept (E.St'Old)
              and then CV.Valid (R)
              and then
              (if E.St = CE.Running then
                 Xor_Ok (Last_Xor, A, B, R, Cx)));

   --  assert_eq_bit: the xor of A and B asserted zero.
   procedure Assert_Eq_Bit
     (Cx : CE.Context; K : CC.Certificate;
      A, B : Value)
   with Pre  =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then CV.Valid (A)
              and then CV.Valid (B)),
        Post =>
           (Proof_Only =>
              Ok (Cx, K) and then Wit (Cx, K) and then Kept (E.St'Old)
              and then
              (if E.St = CE.Running then Eqb_Ok (Last_Eqb, A, B, Cx)));

end Catalogue_Sig.Templates;
