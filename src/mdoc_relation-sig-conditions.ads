--  Mdoc_Relation.Sig.Conditions: the conditions under which the
--  relation of the signature circuit is read as a statement about a
--  credential (ADR 0091; the conditions table of chapter 9 Section 6
--  and of chapter 10). As for the hash circuit, the checker's theorem
--  needs none of them: an evaluation of the circuit that accepts
--  implies Sig_Relation, unconditionally. They are what an evaluator
--  adds to go from the relation, which speaks of a scalar
--  multiplication checked step by step, to "the issuer signed this
--  document and the device signed this session".
--
--  Three kinds, by their prefix, as in Mdoc_Relation.Hash.Conditions:
--
--    H_     a hypothesis: not something the circuit or this project
--           can establish;
--    Fact_  a fact about the circuit, proved here, by the checker or
--           in Lean;
--    Limit_ a known limit of the circuit, stated, not assumed.
--
--  The predicates are executable: a harness evaluates them on the test
--  documents. The hypotheses on ECDSA, SHA-256 and the curve are not
--  predicates over a document; they are stated below as text.
--
--  Documentation: docs/guide/09-mdoc.md, Section 6;
--  docs/guide/10-certified-circuits.md (block 6).
--
--  Proof status: the predicates to be proved Silver (block 6).
--
--  Constant time: NOT APPLICABLE. Ghost, never compiled into the
--  library.
--
--  ----------------------------------------------------------------------
--  H_Ecdsa (soundness; register row S7)
--  ----------------------------------------------------------------------
--
--  ECDSA with SHA-256 on P-256 is existentially unforgeable under
--  chosen-message attack. A standard premise of the scheme, not
--  reduced to the discrete logarithm. On it rests the step from "a
--  signature verifies under the key" (the Lean theorem of G11) to "the
--  holder of the key signed".
--
--  ----------------------------------------------------------------------
--  H_Digest_Mod_P (soundness, on SHA-256; register row S8)
--  ----------------------------------------------------------------------
--
--  What the circuit checks: the 256-bit scalar whose bits the indices
--  give equals the digest modulo p (Ecdsa_Circuit, Mod_P), and a
--  signature on a digest h verifies for a scalar equal to h modulo n.
--  So a signature on a digest that differs from the document's, or
--  from the session's e2, by p or by p - n can pass, besides n, which
--  is ECDSA's own. The premise: no one can find an MSO, or a structure
--  the device would sign, whose SHA-256 digest is such a target; a
--  preimage of SHA-256 for a target that is not the digest of a known
--  message, at most two targets per signed digest.
--
--  ----------------------------------------------------------------------
--  H_Hasse (the order of the points of P-256; trusted, not proved)
--  ----------------------------------------------------------------------
--
--  The Lean theorem of G11 needs that n annihilates every point of the
--  curve. It is proved there from three facts: n is prime (a Pratt
--  certificate), n G = O (computed by Lean's kernel), and Hasse's bound
--  on the number of points, |#E - (p + 1)| <= 2 sqrt p (H. Hasse;
--  Silverman, The Arithmetic of Elliptic Curves, Theorem V.1.1). The
--  bound is a hypothesis of that theorem: Mathlib has no point count.
--  The cofactor 1 it gives is the one NIST SP 800-186 Section 3.2.1.3
--  and SEC 2 Section 2.4.2 state.
--
--  ----------------------------------------------------------------------
--  H_Mac_Binding (soundness; register row R2)
--  ----------------------------------------------------------------------
--
--  The relation's clause Tags is the tag equation. That the three
--  messages of the signature circuit are those of the hash circuit is
--  the MAC's argument (mac/mac_circuit.h 22 to 30): with the pads and
--  the messages committed before av is drawn, equal tags for two
--  different messages occur with probability at most 2^-128 per
--  message. SPARK cannot state a probability: the theorem of the pair
--  takes the equality of the messages as its hypothesis, by this name.
--
--  ----------------------------------------------------------------------
--  H_E2_Not_Zero (soundness, on SHA-256; chapter 9 Section 6)
--  ----------------------------------------------------------------------
--
--  The device authentication digest is neither 0, nor n, nor p: for
--  those, the scalar of the device's check is 0 modulo n and the
--  signature equation holds without the device's key.

pragma SPARK_Mode (On);

package Mdoc_Relation.Sig.Conditions is

   --  Limit_Below_N (completeness; chapter 9 Section 6): the circuit
   --  checks each MAC'd value below n as an integer (Messages_Ok), the
   --  issuer's digest and the device key's coordinates among them. A
   --  document whose digest is n or above, about one in 2^32, or a key
   --  with a coordinate between n and p, cannot be proved.
   function Limit_Below_N (L : Limb_Array) return Boolean is
     (Lt (L, N_Limbs))
   with Global => null;

   --  Limit_Rx_Below_N (completeness): the circuit requires the integer
   --  r equal to x(R) (Mod_P of the digits' r equals rx, with r below
   --  n), not x(R) mod n = r. A signature whose x(R) is between n and
   --  p, about one in 2^130, cannot be proved.
   function Limit_Rx_Below_N (Rx : Limb_Array) return Boolean is
     (Lt (Rx, N_Limbs))
   with Global => null;

end Mdoc_Relation.Sig.Conditions;
