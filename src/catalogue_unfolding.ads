--  Catalogue_Unfolding: the unfolding of one claim of the catalogue
--  (ADR 0095, "The check"), generic over the polynomials.
--
--  A claim is a polynomial, the difference of its two sides. While it
--  is not zero, its highest declared variable is replaced by that
--  variable's form, the slots the walk computed for it: every
--  occurrence, by passes that each take one occurrence out of every
--  term (Sub_M), until none is left or Max_Degree passes are done. One
--  such step is one substitution. The claim
--  holds when the difference becomes zero within the limits:
--  Max_Claim_Terms monomials with a coefficient not zero after each
--  substitution, Max_Degree variables in a monomial (the polynomials'
--  limit), Max_Substitutions substitutions. The order is a fixed rule,
--  the highest declared variable first: no search and no hint.
--
--  The forms are given as a pool of slots and, for the declared
--  variables First, First + 1, ..., the start of each one's slots
--  (Start). Unfold_M is the unfolding as a function of the claim and
--  the forms; Unfold computes it, and Closed is its verdict. Where the
--  forms hold (each declared variable is the value of its form) and
--  the constant is one, a closed claim has the value zero
--  (Lemma_Closed): that is the whole soundness of the verdict, by
--  Lemma_Sub_M at each substitution.
--
--  That the pool holds the forms of the walk, so that Forms_Hold
--  follows from Declared_Hold, is the caller's: Catalogue.
--
--  Documentation: docs/guide/10-certified-circuits.md, the section on
--  the catalogue. Decision: ADR 0095.
--
--  Proof status (per instance): Gold on the verdict, Closed exactly
--  when Unfold_M closes, and on Lemma_Closed; Silver on the other
--  statuses (which limit refused).
--
--  Trusted: as Catalogue_Polynomials (register rows T6, T8).
--
--  Constant-time discipline (ADR 0006): NOT APPLICABLE, the circuits
--  and their certificates are public data (ADR 0037; register row S4).

pragma SPARK_Mode (On);

with Proof_Levels;
with Catalogue_Polynomials;

generic
   with package CP is new Catalogue_Polynomials (<>);
   Max_Claim_Terms   : Positive;
   Max_Substitutions : Positive;
   Max_Form_Slots    : Positive;
package Catalogue_Unfolding is

   use CP;
   use type CP.SA.F.Element;

   type Unfold_Status is
     (Closed,      --  the difference is zero
      Too_Large,   --  more than Max_Claim_Terms terms, or Max_Terms
      Too_Deep,    --  a monomial of more than Max_Degree variables
      Too_Many,    --  not zero after Max_Substitutions substitutions
      Mismatch);   --  not zero, and no declared variable left

   -------------------------------------------------------------------
   --  The forms
   -------------------------------------------------------------------

   type Slot_Pool is array (Positive range <>) of Slot;
   type Start_Array is array (Natural range <>) of Natural
   with Default_Component_Value => 0;

   --  Start (K) .. Start (K + 1) - 1 are the slots of declared variable
   --  First + K, as offsets into Pool from 0.
   function Starts_Ok (Pool : Slot_Pool; Start : Start_Array)
     return Boolean
   is (Pool'First = 1 and then Start'First = 0 and then Start'Last >= 0
       and then Start'Last < Natural'Last
       and then Start (0) = 0
       and then (for all K in 0 .. Start'Last - 1 =>
                   Start (K) <= Start (K + 1)
                   and then Start (K + 1) - Start (K) <= Max_Form_Slots
                   and then Start (K + 1) <= Pool'Last))
   with Global => null;

   --  The declared variables: First .. First + Start'Last - 1.
   function Declared (Start : Start_Array; First : Positive; U : Natural)
     return Boolean
   is (U >= First and then U - First < Start'Last)
   with Global => null, Pre => Start'First = 0;

   --  The form of declared variable U, indexed from 1.
   function Form_Of
     (Pool : Slot_Pool; Start : Start_Array; First : Positive; U : Natural)
      return Slot_Array
   is ([for J in 1 .. Start (U - First + 1) - Start (U - First) =>
          Pool (Start (U - First) + J)])
   with Global => null,
        Pre  => Starts_Ok (Pool, Start) and then Declared (Start, First, U),
        Post => Form_Of'Result'First = 1
                and then Form_Of'Result'Last
                         = Start (U - First + 1) - Start (U - First)
                and then Form_Ok (Form_Of'Result);

   --  Each declared variable is the value of its form.
   function Forms_Hold
     (Pool  : Slot_Pool; Start : Start_Array; First : Positive;
      V     : SA.Element_Array) return Boolean
   is (for all K in 0 .. Start'Last - 1 =>
         SA.Same (V_At (V, First + K),
                  Eval_Form (Form_Of (Pool, Start, First, First + K), V,
                             Start (K + 1) - Start (K))))
   with Ghost => Proof_Only, Global => null,
        Pre => Starts_Ok (Pool, Start)
               and then First <= Natural'Last - Start'Last;

   -------------------------------------------------------------------
   --  What the rule reads of a claim
   -------------------------------------------------------------------

   --  The highest variable of a monomial: its last.
   function Top (M : Monomial) return Natural is
     (if M.D = 0 then 0 else M.V (M.D))
   with Global => null;

   --  The highest variable among the first I terms whose coefficient
   --  is not zero, 0 if none.
   function Highest_M (P : Poly; I : Natural) return Natural
   is (if I = 0 then 0
       else
         (declare
            H : constant Natural := Highest_M (P, I - 1);
            T : constant Term := P.T (Integer'Min (I, Max_Terms));
          begin
            (if T.C /= Zero and then Top (T.M) > H then Top (T.M)
             else H)))
   with Ghost => Proof_Only, Global => null,
        Pre  => I <= Max_Terms,
        Subprogram_Variant => (Decreases => I);

   --  The terms among the first I whose coefficient is not zero.
   function Count_M (P : Poly; I : Natural) return Natural
   is (if I = 0 then 0
       else Count_M (P, I - 1)
            + (if P.T (Integer'Min (I, Max_Terms)).C /= Zero then 1
               else 0))
   with Ghost => Proof_Only, Global => null,
        Pre  => I <= Max_Terms,
        Post => Count_M'Result <= I,
        Subprogram_Variant => (Decreases => I);

   procedure Highest (P : Poly; H : out Natural)
   with Global => null,
        Post   => (Proof_Only => H = Highest_M (P, P.N));

   procedure Count (P : Poly; N : out Natural)
   with Global => null,
        Post   => (Proof_Only => N = Count_M (P, P.N));

   --  Same_Poly carries what the rule reads.
   procedure Lemma_Read_Cong (A, B : Poly)
   with Ghost => Proof_Only, Global => null,
        Pre  => Same_Poly (A, B),
        Post => Highest_M (A, A.N) = Highest_M (B, B.N)
                and then Count_M (A, A.N) = Count_M (B, B.N)
                and then All_Zero (A) = All_Zero (B);

   -------------------------------------------------------------------
   --  One substitution: every occurrence of U
   -------------------------------------------------------------------

   --  Some term of P whose coefficient is not zero has U.
   function Has_U (P : Poly; U : Natural) return Boolean is
     (for some I in 1 .. P.N =>
        P.T (I).C /= Zero and then Find_V (P.T (I).M, U, P.T (I).M.D) /= 0)
   with Global => null;

   --  At most J passes of Sub_M, while U is left.
   function Sub_All_M
     (R : Poly; U : Positive; F : Slot_Array; J : Natural) return Sub_State
   is (if J = 0 or else not Has_U (R, U) then (R => R, Ok => True)
       elsif not Sub_M (R, U, F, R.N).Ok then (R => R, Ok => False)
       else Sub_All_M (Sub_M (R, U, F, R.N).R, U, F, J - 1))
   with Ghost => Proof_Only, Global => null,
        Annotate => (GNATprove, Hide_Info, "Expression_Function_Body"),
        Pre  => Form_Ok (F),
        Subprogram_Variant => (Decreases => J);

   procedure Lemma_Sub_All_Def
     (R : Poly; U : Positive; F : Slot_Array; J : Natural)
   with Ghost => Proof_Only, Global => null,
        Pre  => Form_Ok (F),
        Post =>
          (if J = 0 or else not Has_U (R, U) then
             Sub_All_M (R, U, F, J).Ok
             and then Same_Poly (Sub_All_M (R, U, F, J).R, R)
           elsif not Sub_M (R, U, F, R.N).Ok then
             not Sub_All_M (R, U, F, J).Ok
           else
             Sub_All_M (R, U, F, J).Ok
             = Sub_All_M (Sub_M (R, U, F, R.N).R, U, F, J - 1).Ok
             and then
             (if Sub_All_M (R, U, F, J).Ok then
                Same_Poly (Sub_All_M (R, U, F, J).R,
                           Sub_All_M (Sub_M (R, U, F, R.N).R, U, F,
                                      J - 1).R)));

   --  Same_Poly carries Sub_All_M across.
   procedure Lemma_Sub_All_Cong
     (A, B : Poly; U : Positive; F : Slot_Array; J : Natural)
   with Ghost => Proof_Only, Global => null,
        Pre  => Form_Ok (F) and then Same_Poly (A, B),
        Post => Sub_All_M (A, U, F, J).Ok = Sub_All_M (B, U, F, J).Ok
                and then (if Sub_All_M (A, U, F, J).Ok
                          then Same_Poly (Sub_All_M (A, U, F, J).R,
                                          Sub_All_M (B, U, F, J).R)),
        Subprogram_Variant => (Decreases => J);

   --  The value is kept, where the constant is one and U is F's value.
   procedure Lemma_Sub_All
     (R : Poly; U : Positive; F : Slot_Array; J : Natural;
      V : SA.Element_Array)
   with Ghost => Proof_Only, Global => null,
        Pre  => Form_Ok (F)
                and then SA.Same (V_At (V, 0), One)
                and then SA.Same (V_At (V, U), Eval_Form (F, V, F'Last))
                and then Sub_All_M (R, U, F, J).Ok,
        Post => SA.Same (Eval (Sub_All_M (R, U, F, J).R, V), Eval (R, V)),
        Subprogram_Variant => (Decreases => J);

   --  P becomes Sub_All_M of P with Max_Degree passes; Res and Ks are
   --  work buffers. Deep as in Substitute_Once.
   procedure Substitute_All
     (P    : in out Poly;
      Res  : in out Poly;
      Ks   : in out Key_Array;
      U    : Positive;
      F    : Slot_Array;
      Ok   : out Boolean;
      Deep : out Boolean)
   with
     Global => null,
     Pre    => Valid (P) and then Form_Ok (F),
     Post   =>
       (Proof_Only =>
          Valid (P)
          and then Ok = Sub_All_M (P'Old, U, F, Max_Degree).Ok
          and then (if Ok then
                      Same_Poly (P, Sub_All_M (P'Old, U, F, Max_Degree).R)));

   -------------------------------------------------------------------
   --  The unfolding
   -------------------------------------------------------------------

   --  The claim after K rounds; Live is False once a limit refused it.
   type Unfold_State is record
      R    : Poly;
      Live : Boolean;
   end record;

   function Unfold_M
     (P0    : Poly; Pool : Slot_Pool; Start : Start_Array; First : Positive;
      K     : Natural) return Unfold_State
   is (if K = 0 then
         (R => P0, Live => Count_M (P0, P0.N) <= Max_Claim_Terms)
       else
         (declare
            S : constant Unfold_State :=
              Unfold_M (P0, Pool, Start, First, K - 1);
            H : constant Natural := Highest_M (S.R, S.R.N);
          begin
            (if not S.Live or else All_Zero (S.R) then S
             elsif not Declared (Start, First, H) then
               (R => S.R, Live => False)
             elsif not Sub_All_M (S.R, H, Form_Of (Pool, Start, First, H),
                                  Max_Degree).Ok
             then (R => S.R, Live => False)
             else
               (R    => Sub_All_M (S.R, H, Form_Of (Pool, Start, First, H),
                                   Max_Degree).R,
                Live =>
                  Count_M (Sub_All_M (S.R, H,
                                      Form_Of (Pool, Start, First, H),
                                      Max_Degree).R,
                           Sub_All_M (S.R, H,
                                      Form_Of (Pool, Start, First, H),
                                      Max_Degree).R.N)
                  <= Max_Claim_Terms))))
   with Ghost => Proof_Only, Global => null,
        Annotate => (GNATprove, Hide_Info, "Expression_Function_Body"),
        Pre  => Starts_Ok (Pool, Start),
        Subprogram_Variant => (Decreases => K);

   --  One round of Unfold_M.
   procedure Lemma_Unfold_Def
     (P0 : Poly; Pool : Slot_Pool; Start : Start_Array; First : Positive;
      K  : Natural)
   with Ghost => Proof_Only, Global => null,
        Pre  => Starts_Ok (Pool, Start),
        Post =>
          (if K = 0 then
             Same_Poly (Unfold_M (P0, Pool, Start, First, K).R, P0)
             and then Unfold_M (P0, Pool, Start, First, K).Live
                      = (Count_M (P0, P0.N) <= Max_Claim_Terms)
           else
             (declare
                S : constant Unfold_State :=
                  Unfold_M (P0, Pool, Start, First, K - 1);
                H : constant Natural := Highest_M (S.R, S.R.N);
                N : constant Unfold_State :=
                  Unfold_M (P0, Pool, Start, First, K);
              begin
                (if not S.Live or else All_Zero (S.R) then
                   N.Live = S.Live and then Same_Poly (N.R, S.R)
                 elsif not Declared (Start, First, H) then not N.Live
                 elsif not Sub_All_M (S.R, H,
                                      Form_Of (Pool, Start, First, H),
                                      Max_Degree).Ok
                 then not N.Live
                 else
                   Same_Poly
                     (N.R, Sub_All_M (S.R, H,
                                      Form_Of (Pool, Start, First, H),
                                      Max_Degree).R)
                   and then N.Live = (Count_M (N.R, N.R.N)
                                      <= Max_Claim_Terms))));

   --  The verdict: the claim is zero within the limits.
   function Closes
     (P0 : Poly; Pool : Slot_Pool; Start : Start_Array; First : Positive)
      return Boolean
   is (Unfold_M (P0, Pool, Start, First, Max_Substitutions).Live
       and then All_Zero
                  (Unfold_M (P0, Pool, Start, First, Max_Substitutions).R))
   with Ghost => Proof_Only, Global => null,
        Pre => Starts_Ok (Pool, Start);

   --  Same_Poly carries the unfolding across, round by round.
   procedure Lemma_Unfold_Cong
     (A, B  : Poly; Pool : Slot_Pool; Start : Start_Array; First : Positive;
      K     : Natural)
   with Ghost => Proof_Only, Global => null,
        Pre  => Starts_Ok (Pool, Start) and then Same_Poly (A, B),
        Post => Unfold_M (A, Pool, Start, First, K).Live
                = Unfold_M (B, Pool, Start, First, K).Live
                and then
                (if Unfold_M (A, Pool, Start, First, K).Live then
                   Same_Poly (Unfold_M (A, Pool, Start, First, K).R,
                              Unfold_M (B, Pool, Start, First, K).R)),
        Subprogram_Variant => (Decreases => K);

   --  The verdict of two claims with the same terms is the same.
   procedure Lemma_Closes_Cong
     (A, B  : Poly; Pool : Slot_Pool; Start : Start_Array; First : Positive)
   with Ghost => Proof_Only, Global => null,
        Pre  => Starts_Ok (Pool, Start) and then Same_Poly (A, B),
        Post => Closes (A, Pool, Start, First)
                = Closes (B, Pool, Start, First);

   --  Where the forms hold and the constant is one, a claim that closes
   --  has the value zero.
   procedure Lemma_Closed
     (P0    : Poly; Pool : Slot_Pool; Start : Start_Array; First : Positive;
      V     : SA.Element_Array)
   with Ghost => Proof_Only, Global => null,
        Pre  => Starts_Ok (Pool, Start)
                and then First <= Natural'Last - Start'Last
                and then Forms_Hold (Pool, Start, First, V)
                and then SA.Same (V_At (V, 0), One)
                and then Closes (P0, Pool, Start, First),
        Post => SA.Same (Eval (P0, V), Zero);

   --  Unfolds the claim P; Res and Ks are work buffers of the caller.
   --  On return P holds the last state of the claim.
   procedure Unfold
     (P     : in out Poly;
      Res   : in out Poly;
      Ks    : in out Key_Array;
      Pool  : Slot_Pool;
      Start : Start_Array;
      First : Positive;
      St    : out Unfold_Status)
   with
     Global => null,
     Pre    => Valid (P) and then Starts_Ok (Pool, Start),
     Post   =>
       (Proof_Only =>
          (St = Closed) = Closes (P'Old, Pool, Start, First));

end Catalogue_Unfolding;
