# 0095 The catalogue: upstream's gadgets as templates, matched by bounded unfolding

## Status

Accepted (2026-11-29, with #222, block 4b of the milestone Certified circuits, before its code; decided by the maintainer on 29 November 2026, on the measurement of the prototype). Supersedes piece 3 of [ADR 0091](0091-certified-circuits-milestone.md), the certificate "emitted by the instrumented generator": the gadget instances are written by an untrusted script from the relation's side. ADR 0091's Status line gets a note with it. Amended by [ADR 0099](0099-the-rest-of-the-hash-circuit.md) (#172): a third kind of binding point, a place a template names; two rows of the table of limits, `Max_Bindings` at 2^23 and `Max_Value_Terms` at 129, which the table lacked; the values are at most 45 terms for the four clauses only; an entry of the table of assertions may name an output of the circuit as well as an assertion term; the certificate's format is version 4; `Catalogue_Hash` also checks the item's two blocks, and the premise of `Lemma_Hash_Circuit` asks for 42 blocks.

Note of 18 December 2026, #261. The templates that read no shape (Logic, BitAdder and the plucker's powers and bits, from `logic.h`, `bit_adder.h` and `bit_plucker.h`) move out of `Catalogue_Hash.Run` into the generic child `Catalogue_Hash.Templates`, instantiated inside `Run` on the run's engine. The context and the certificate become parameters of each template, and the records of the last instance become the instance's ghost state. Nothing in a template's logic changes, and neither does `Run`'s contract or the spec of `Catalogue_Hash`. This gives one source of each template, for this unit and block 5's. The proof stays per instance: each unit that instantiates the templates proves them again. The compression (`Transform`, `Word_Of`), which writes the shape, stays in `Run`.

## Date

2026-11-29

## Context

The walk of [ADR 0093](0093-the-checker-model.md) and [ADR 0094](0094-the-certificate-without-hints.md) accepts the registered hash circuit. With `Lemma_Accepts`, every fact of the circuit then holds at the values of an evaluation that is OK:
- every assertion's product of meanings is zero (`Asserts_Hold`);
- every declared variable is the value of its slots (`Declared_Hold`);
- every output of layer 0 is zero (`Outputs_Zero`).

The facts say nothing about what the coefficients are. The catalogue's check says it: the circuit makes the assertions the relation needs.

**What a prototype on the registered hash circuit found** (28 November 2026):
- **The required set.** For the clauses `Bits`, `Chain`, `Zero_Tail` and `Length` of `Hash_Relation`, the set of assertions was computed from the relation's layout of the inputs and from upstream's gadget code at 0d92f80c, with no information from the generator. Every assertion was found in the circuit. That is the set of the values check, row V15, 269,092 assertions. The prototype counted 281,236: it also took the item's two blocks (12,144 assertions, 1,472 elements × 8 plucked bits and 2 × 184 `assert_eqmod`), which belong to the clause `Value_Digest`, through `Item_Digest`, of block 5.
- **The grouping.** The generator regroups the gadgets' arithmetic:
  - it inlines bits into products;
  - it absorbs a `land` into the next gate;
  - it shares factors, and sub-trees of `eq_reduce` and `lt_reduce`, across comparisons.

  A template does not meet the circuit's wires one to one. It meets them modulo the definitions of the declared variables: substituting each by its form, the two sides become the same polynomial. There are 70 shapes of unfolding over the required set.
- **Some products have no variable.** 626,952 products of the templates are absorbed whole into the gates that read them, so they have no variable in the circuit: every `land` of Ch and Maj, every square v · v of a bit assertion, a third of the products of `BitAdder::add`, the mux of `assert_hash`, the terms of `find_len`.
- **The variables found by value.** Every other step of a template was bound to the circuit's variable by evaluating both at the values of a test document. The binding is then checked exactly, by unfolding, with no randomness in the verdict.
- **No port beyond a fixed position.** The gadgets of both circuits were read for G5 to G12 (`mdoc_hash.h` 200 to 554, `mdoc_signature.h`, `ecdsa/verify_circuit.h`). Every port of a gadget is a fixed position of the inputs or a role of an earlier required instance. This was found by reading. Only `check_index` (G7) was tried, and its five instances were found the same way.
- **G1.** The four bit assertions of one packed element are proportional as polynomials: each is a constant times the polynomial that vanishes on the plucker's 16 points. Each bit's own assertion matches exactly only when both sides are unfolded to the element.
- **The order of substitution.** Three orders were measured over the required set:
  - both sides substituted, the highest declared variable first;
  - the difference substituted, the highest first;
  - the difference substituted, the variable that leaves it smallest first.

  The first two close every claim with the same 5,625,403 substitutions; the second has the smaller peaks. The third leaves 1,589 claims open after 40 substitutions.

**The measured bounds** of the unfolding are in the Decision's table of limits. The largest claim of the hash circuit, 74,088 terms (42³), is a step `lt` of G7's `check_index`, outside the four clauses.

## Decision

**The catalogue is a list of templates, upstream's gadget functions as written, and a proved check that the circuit's facts realise them.**
- The required set is computed by proved code from the relation's layout.
- The certificate only names, for each binding point of each template, the circuit's variable or none, and for each required assertion, the circuit's assertion.
- The check substitutes declared variables by their forms, each substitution sound by `Declared_Hold`, and compares normal forms exactly.

### The templates

One template per function of upstream's code at 0d92f80c that the four clauses reach. A template is the function's arithmetic over its ports, as the code writes it.

| Template | Upstream, at 0d92f80c | What it states | Clause |
| --- | --- | --- | --- |
| `input` of a bit | `logic.h` 976 to 990 | the bit check of every bit input | `Bits` |
| `assert_is_bit` | `logic.h` 210 to 220 | v − v · v = 0 (218 to 220) | `Bits`, G1, `Length` |
| `pluck` | `bit_plucker.h` 140 to 152 | the plucker's polynomial at the element, then `assert_is_bit` (147) | G1, inside `Chain` |
| `unpack` | `bit_plucker.h` 157 | the 32 bits of a word from 8 elements | G4 |
| `as_field_element` | `bit_adder.h` 107 to 113 | the product of 1 + b_i · (α_2(i) + 1) | G3 |
| `BitAdder::add` | `bit_adder.h` 115 to 124 | the product of the summands' elements | G3 |
| `assert_eqmod` | `bit_adder.h` 127 to 141 | the product of b − p_i · aa | G3 |
| `lnot`, `land`, `lxor`, `lor`, `lor_exclusive`, `xor3` | `logic.h` 236 to 282 | the bit operations | G4 |
| `lCh`, `lmajority` | `logic.h` 286 to 298 | Ch and Maj of a round | G4 |
| `Sigma0`, `Sigma1`, `sigma0`, `sigma1` | `flatsha256_circuit.h` 306 to 318 | the rotations as `xor3` of bits | G4 |
| `assert_transform_block` | `flatsha256_circuit.h` 91 to 141, packed 177 to 187 | the 48 schedule words, 64 rounds, the final state, by `assert_eqmod` | `Chain` |
| `assert_hash` | `flatsha256_circuit.h` 236 to 262 | e equal to the state of block nb, the selection by `veq` over 40 blocks | `Chain` |
| `eq`, `lt` with `eq_reduce`, `lt_reduce` | `logic.h` 693, 699, 1182, 1226 | the comparison trees | `Zero_Tail`, `Length` |
| `veq`, `vlt`, `vleq` | `logic.h` 925 to 954 | the comparisons of a count with a constant | `Zero_Tail`, `Chain` |
| `assert_implies` | `logic.h` 204 | a · (1 − b) = 0 | `Zero_Tail` |
| `assert_zero_padding` | `flatsha256_circuit.h` 267 to 278 | nb ≤ i implies byte i zero | `Zero_Tail` |
| `find_len` | `flatsha256_circuit.h` 282 to 296 | the length's 64 bits from the block nb, each a bit | `Length` |
| `extract_vind` | `mdoc_hash.h` 299 to 312 | the low 3 and the high 49 bits of the length zero | `Length` |

The calls, with their ports, are those of `mdoc_hash.h` 186 to 191 and `assert_message_hash` (`flatsha256_circuit.h` 225 to 230).

**These are the statements of block 2's lemmas.**
- `Bit_Assertion` is v + v · v.
- `Assertion` is the product of `Difference` and `Factor (I, B) = 1 + B · (α_2 (I) + 1)`.
- `Ch_Bit`, `Maj_Bit` and `Xor3` are the round's operations.

An evaluator reads one template beside one function of upstream's source and one lemma of `Gadgets`.

**G1: the four assertions, as the generator writes them.** The required set has the bit assertion of each of the four bits of every packed element, matched by unfolding to the element. That the four are proportional, so that one of them suffices, is an observation of chapter 10, tested and not used.

### The required set

`Catalogue_Hash.Run`, proved code, calls the required instances in order, with their ports from the layout of `Mdoc_Relation.Hash`; `Run_Shape` states the same set as a predicate. No list is built: the set is the order of the calls. None is needed for trust either, since the required set is not a matter of reading: the theorem derives the four clauses from `Run_Shape`, so a set that left out a needed instance would make the proof fail. Each instance is a template with its ports:
- **a fixed position** of the inputs (the bit inputs, the traces of block b, the count nb, the bytes of the preimage);
- **or a role of an earlier required instance** (the state after block b − 1, the bits a `pluck` gave, the output of a comparison).

Nothing in the required set comes from the certificate. For the four clauses it has 269,092 assertions, the set of row V15.

- **Each packed element is plucked once.** Upstream's `unpack` plucks an element each time a word is unpacked, and `Polynomial::eval` computes the powers of the element for each of the four polynomials (`polynomial.h` 54 to 67). The required set plucks each element of the 40 traces once, in the order of the traces, with its powers computed once for the four bits; the later unpacks read its bits as roles of that instance. The values are the same, and the generator shares them too.

### The binding points

The check runs each template as upstream's code writes it, over polynomials in the circuit's variables. A value is a polynomial in normal form: a sorted list of monomials with nonzero coefficients.

**A binding point is a place where the template's value may be replaced by a variable.** There are two kinds:
- after each product the template writes;
- before each operand of a product, when the operand is not a short linear form (at most `Max_Form` variables, each of degree 1).

**The plucker's powers that the circuit does not hold are never bound.** `Polynomial::eval` computes the powers x^2 to x^15 of the element it plucks (`polynomial.h` 36 to 51). The registered circuit holds a variable for x^2 and x^4, and for no other power. In the plucker's template only x, x^2 and x^4 are binding points. The other powers are no points, neither after their product nor as an operand. A point that is none and no point both carry the expression, so the claims are those measured with them as points. Measured: 1,709,376 points fewer, the same in all 58,944 calls of `powers_of_x`; no power is bound in one call and none in another.

The points follow from the template and the polynomials, which the check computes. They are not read from the certificate.

**At each binding point the certificate gives a declared variable, or none.**
- **A variable w.** The step's claim is that w equals the template's value: their difference unfolds to zero. The value is then w, a polynomial of one monomial.
- **None.** The value stays the template's expression, and it is carried into the steps that read it. This is the rule for a product the circuit absorbs: the `land` of Ch and Maj, the square of a bit assertion, a third of `BitAdder::add`'s products. Each is checked inside the claim of the step or assertion that reads it, where the circuit's own gate holds it.

**Its effect on the bounds.** The bounds of the table were measured under this rule, so an absorbed product's terms are already counted in the claims that read it. For instance, Ch's two `land` appear in the claim of Ch's `lor_exclusive`.

**When a binding is missing where one is needed.** No binding is needed for soundness: a value left as its expression is the template's exact value. A missing binding can only make a claim larger.
- A claim that grows past the limits is refused (`Claim_Too_Large`, `Claim_Too_Deep`, `Too_Many_Substitutions`).
- A required assertion that no longer unfolds to c times the named assertion is refused (`Claim_Mismatch`).
- A section that ends before the last binding point is refused (`Bindings_Short`).

A missing binding can make the check refuse. It cannot make it accept.

### The certificate's section

The certificate gains a section of bindings, untrusted, after the walk's counts:
- **for each binding point** of the required set, in its order, a declared variable or none;
- **for each required assertion,** the index of the circuit's assertion term that realises it.

The constant c with which a required assertion is c times the circuit's is computed by the check, not carried.

**The version.** The section is carried by version 3 of the certificate's format (`src/circuit_certificates.ads`); version 2 had the walk's counts alone. The reader refuses version 2 with a status of its own (`Old_Version`), so a certificate without bindings is never taken for one with an empty section. The pinned certificate of the registered hash circuit is regenerated in version 3, with its new digest.

**The size.** Measured on the registered hash circuit:
- 3,999,894 binding points: 3,316,804 bound and 683,090 none;
- 269,092 assertion terms;
- the section, 8,649,597 bytes; the certificate, 12,016,644 bytes (12.0 MB) with the walk's 3,367,047.

The estimate of the record before the measurement was about 8 MB. The bound entries cost most: the delta from the previous bound variable takes three bytes or more for more than half of them.

The certificate is over the 10 MB that ADR 0093 estimated for committing it. It is committed beside the circuit all the same, pinned by its digest (ADR 0093, Status); git stores it compressed, at 3.46 MB. The bound that matters to the tool is the 16 MB of `Mdoc_Cli.Read_File`. The margin, about 4 MB, is what the clauses of block 5 may add to the section.

**Written by a script, untrusted.** `scripts/bindings.py`, beside `census.py`:
- runs the templates over the circuit;
- binds each point by value at a test document;
- checks every claim exactly, with the order and the limits of the check;
- writes the section.

A wrong binding makes the check refuse; it cannot make it accept.

### Keeping the committed bindings honest

The bindings decide nothing about soundness: a wrong one makes the check refuse. What must be kept honest is that the committed certificate is the script's output, so that an evaluator can repeat it.
- **At every gate:** the certificate's SHA-256 is compared with the digest pinned beside it (`…_hash.lfck.sha256`), and a mismatch fails the gate. The step `cli` runs both checks on the pinned certificate and requires `accepted`.
- **The walk's counts** stay compared at every gate with what `census.py` writes (the step `vectors`, 22 seconds), as now.
- **The bindings are regenerated and compared** byte for byte with the committed section:
  - at every release;
  - by `make bindings` on demand;
  - and in a gate whenever an input of the script changes: the circuit file, `scripts/bindings.py`, its templates. That rule is #224's reuse, decided on the inputs' digest.

  In the prototype the computation took about 56 minutes in Python, on a laptop. Its time on the proving machine is measured in the block; if it is short enough after tuning, the comparison moves to every gate.

### The check

For each claim, in the order of the required set:
- **A step.** The template's value at a binding point with a variable, minus that variable.
- **An assertion.** The required polynomial P, minus c times A, the named assertion's product of meanings. Soundness does not depend on c: for any c, P − c A unfolding to zero and A being zero give P zero, so a wrong c can only make the check refuse. The rule fixes c so that the registered circuit is accepted: P and A are unfolded together by the rule below, the highest declared variable of either first, until A's highest monomial (its variables compared from the highest down) is a monomial of P. c is the ratio of the two coefficients. No such monomial within the limits is a refusal (`Claim_Mismatch`).

The check then substitutes, while the difference is not zero, its highest declared variable by that variable's form (`Eval_Slots`). **One substitution replaces every occurrence of the variable together**: a term with v · v gets the form times the form. It is done in passes, each taking one occurrence out of every term that has one, until none is left; the passes of one variable count as one substitution, the unit of `Max_Substitutions`. It refuses at the limits. The claim holds when the difference is zero.

**Why it is sound.**
- **`Lemma_Sub_M` and `Lemma_Sub_All`:** where the forms hold, a polynomial and its substitution have the same value (`Catalogue_Forms.Lemma_Forms_Hold` gives the forms from `Declared_Hold`). Generic over the field, proved once; `Lemma_Closed` gives that a claim that closes has the value zero.
- **The normal form is exact.** The difference is a sorted list of monomials with nonzero coefficients, so it is zero exactly when the list is empty.
- **Where the facts hold:**
  - a bound variable is the template's value;
  - a required assertion's value is c times the circuit's assertion, which is zero by `Asserts_Hold`, and c is not zero.
- **A wrong certificate fails the comparison.** It cannot make a false match, since the verdict is the exact normal form, not a test at points.

**The order is a fixed rule, not a hint:** the highest declared variable of the difference. It is no search, and soundness does not depend on it, since every substitution is sound. It is the order measured, and it closes every claim of the required set. A hint in the certificate was considered (Alternatives).

**What the check keeps: a witness.** As it goes, `Check` writes the polynomials of the run into ghost state, at the level `Proof_Only`, so not compiled: the points and the assertions into `Catalogue_Engine`'s `Run`, and the records of each required instance into `Catalogue_Hash`'s `Shape`:
- **at each binding point,** the template's expression there and the variable bound, or 0 for none, with the values the claim was built of (minus the expression, and the variable plus that). The value the later steps read is the variable when bound, otherwise the expression;
- **at each required assertion,** its polynomial, the entry of the assertion table the term names, c, and the values the claim was built of (the entry's two meanings, their product, minus c times it, the claim);
- **for each required instance,** indexed as in the layout (block, round, bit), a record of what the engine did there: the points it made, each a copy of the point, and the values between its steps. The engine decides at run time whether a place is a point, from the bindings before it (a constant operand is a scaling, a short operand needs no point, a zero value reads no term), so the position of an instance's points in `Run` is data of the run, not a function of the layout. The record carries the point itself, so the instance's facts depend on nothing else of the witness; `Points_Valid` ties every point to the section.

The values are small, at most 45 terms of degree 3 on the registered circuit, so they are values of `Catalogue_Values`, a type of its own with the template's arithmetic. Each claim is copied into the large instance and unfolded there. The witness is a ghost global, as `Transcript.Absorbed` is of `Transcript`, the project's pattern for ghost state.

**`Witness_Valid`, what an acceptance gives.** It is a predicate over the circuit, the certificate, the forms and the witness, with no quantifier over the values V:
- **`Forms_Of`:** the forms and the assertion table are those of `Catalogue_Forms.Build` (`Forms_Match`, `Asserts_Match`), and the first declared variable is the circuit's input count;
- **`Points_Valid`:** every binding of the section was read, each point's variable is the section's, and at each bound point the claim of the variable minus the expression closes under the forms;
- **`Asserts_Valid`:** every assertion term of the section was read, and at each required assertion P − c A closes, with A the named entry's product of meanings;
- **`Run_Shape`:** each required instance's record is its template's arithmetic over its ports. It is organised as the templates are: one part per function of upstream's code, citing the same lines at 0d92f80c, quantified over the layout's indices. Each port is fixed: an input at its place in block 1's layout, or a named role of a named earlier instance. It never says that the ports are those recorded; only the points are data of the witness, and a point not made is stated as its expression carried. It is the required set stated as a predicate, not a second program;
- **`Plucker_Ok`:** the four constant terms are not 0 or 1.

**An implication, not an equality.** `Check`'s postcondition says that acceptance gives a valid witness. Soundness needs only that direction. The converse, that a refusal is always justified, would cost a model of the run: a second copy of every template, executed as a ghost function and proved equal to `Check`. It is no part of the evidence, and the registered circuit must be accepted in any case. The walk keeps its equality with `Accepts`, where both directions were cheap.

### The limits

Constants of the catalogue's contract, with a status each, as in ADR 0093. The values are measured on the registered circuit, with the rule above, over the required set of the four clauses.

| Constant | What it bounds | Measured, bound | Status when exceeded |
| --- | --- | --- | --- |
| `Max_Claim_Terms` | monomials with a coefficient not zero of one claim's difference, after each substitution | 15,300, 15,300 | `Claim_Too_Large` |
| `Max_Claim_Degree` | variables in one monomial | 18, 18 | `Claim_Too_Deep` |
| `Max_Substitutions` | substitutions for one claim, each replacing every occurrence of one variable | 20, 20 | `Too_Many_Substitutions` |
| `Max_Bindings` | binding points with a variable or none | 3,999,894, 2^22 | `Too_Many_Bindings` |
| `Max_Required` | required assertions | 269,092, 2^19 | `Too_Many_Bindings` |
| `Max_Terms` | terms of one polynomial during a substitution, those that cancel before its end included | 16,320 over the four clauses, 2^15 | `Claim_Too_Large` |
| `Max_Form_Pool` | slots of the forms of all declared variables | 7,332,567, 2^23 | `Forms_Too_Large` |

- **Every constant whose excess gives a refusal is in this table.** The forms' slots per variable are bounded by the walk's `Max_Slots`, and the declared variables by its `Max_Vars` (ADR 0093), which the catalogue reads and does not repeat.
- **The per-claim bounds are the measured values** of what is proved, as ADR 0091 asks. A later generator that exceeds them is refused, not accepted silently.
- **Block 5 changes them** with its own measurement and the maintainer's OK. G7's `check_index` alone reaches 74,088 terms. Block 5 first asks whether that claim can be stated so that it does not multiply out.
- **The counts are capacities,** the next power of two above the measured count.

**The certificate's own refusals:**
- a bound variable that is not a declared variable: an input, or beyond the last declared one (`Bad_Binding`). There is no constraint on its layer, and none is needed. Every substitution is sound by `Declared_Hold`, so a variable bound to the wrong step leaves a nonzero difference and the claim is refused. The unfolding terminates whatever is bound, since a declared variable's form reads only lower variables and the rule substitutes the highest;
- a named term that is not an assertion (`Not_An_Assertion`);
- a difference that stays nonzero with no declared variable left to substitute (`Claim_Mismatch`);
- a section that ends before the last binding point (`Bindings_Short`), or bindings left after it (`Bindings_Left`).

**A fact of the plucker, checked at each run.** The constant term of each of the four plucking polynomials the templates use is neither 0 nor 1: `Check` compares them, four comparisons, and refuses otherwise (`Bad_Plucker`). The fact is a conjunct of `Witness_Valid` (`Plucker_Ok`), and `Lemma_Assert_Hash` uses it. From the comparison to the logical fact the step is "the comparison says they differ, so they are not `Same`": `Lemma_Not_Same` of `Field_GF2_128.Laws`, the converse of `Lemma_Same`. Like `Lemma_Same`, its body is in SPARK and GNATprove proves it from the annotation by which the provers read `Same` as the equality of the element type; that `Same`'s body computes that equality is row T6. `gadgets_kat` and `relation_cases` keep their tests of the same fact.

### The theorem

```ada
--  What the run reads: the forms, their starts and the assertion terms
--  that Catalogue_Forms.Build gives, and the first declared variable.
type Context is record
   Pool    : CF.Pool_Access;
   Start   : CF.Start_Access;
   Asserts : CF.Assert_Access;
   First   : Positive;
end record;

--  The run's polynomials, ghost state of Catalogue_Engine.
type Point_Rec is record
   Expr  : Value;      --  the template's expression at the point
   Var   : Natural;    --  the variable bound, 0 for none
   Ng, D : Value;      --  - Expr, and Var + Ng: the claim
end record;
type Assert_Rec is record
   X                : Value;        --  the value required zero
   I                : Natural;      --  the entry of the assertion table
   C                : CP.Element;   --  the constant
   MA, MB, A, CA, D : Value;        --  the claim X - c A, built
end record;
type Witness is record
   NB      : Natural;
   Points  : Point_Array;   --  1 .. CC.Max_Bindings
   NA      : Natural;
   Asserts : Assert_Array;  --  1 .. CC.Max_Required
end record;
Run : Witness with Ghost => Proof_Only;

--  The records of the required instances, ghost state of
--  Catalogue_Hash, one array per template kind, indexed as the layout.
type Shape_State is record
   Bits : Bit_Recs;      --  every bit input's assert_is_bit
   G1   : G1_Recs;       --  every packed element's pluck
   Tw   : Trace_Recs;    --  the trace words of each block
   Hw   : H0_Recs;       --  the input state of each block
   Sc   : Sched_Recs;    --  the schedule words
   Rd   : Round_Recs;    --  the rounds
   Fn   : Final_Recs;    --  the final state
   Nb   : Bit8;          --  the bits of nb, as the run reads them
   Hs   : Hash_Recs;     --  assert_hash
   Zt   : Zero_Recs;     --  assert_zero_padding
   Lg   : Length_Recs;   --  find_len and extract_vind
end record;
Shape : Shape_State with Ghost => Proof_Only;

--  What an acceptance gives: no quantifier over the values.
function Witness_Valid
  (P  : PC.Packed_Circuit; K : CC.Certificate; Cx : CE.Context;
   Wt : CE.Witness; Sh : Shape_State) return Boolean
is (Forms_Of (P, K, Cx)
    and then CE.Points_Valid (Wt, Cx, K)
    and then CE.Asserts_Valid (Wt, Cx, K)
    and then Run_Shape (Sh, Cx)
    and then Plucker_Ok (Gadgets.Bits.Interpolate))
with Ghost => Proof_Only, Pre => CE.Context_Ok (Cx);

procedure Check
  (P : PC.Packed_Circuit; K : CC.Certificate; Cx : CE.Context;
   St : out Status)
with
  Global => (In_Out => (CE.Run, CE.Last_Times, CE.Last_Assert, Shape)),
  Pre    => (Proof_Only =>
               PC.Valid (P) and then SA.Well_Formed (PC.Expand (P))
               and then CK.Accepts (P, K)
               and then K.NB <= CC.Max_Bindings
               and then K.NA <= CC.Max_Required
               and then CE.Context_Ok (Cx) and then Forms_Of (P, K, Cx)),
  Post   => (Proof_Only =>
               (if St = Accepted
                then Witness_Valid (P, K, Cx, CE.Run, Shape)));

--  A valid witness, at values V where the facts hold, gives each
--  bound point's equality and each required assertion's zero.
procedure Lemma_Witness_At
  (P  : PC.Packed_Circuit; K : CC.Certificate; Cx : CE.Context;
   Wt : CE.Witness; Sh : Shape_State; V : SA.Element_Array)
with
  Ghost => Proof_Only,
  Pre   => PC.Valid (P) and then SA.Well_Formed (PC.Expand (P))
           and then CK.Accepts (P, K) and then CE.Context_Ok (Cx)
           and then Witness_Valid (P, K, Cx, Wt, Sh)
           and then CK.Facts_Hold (P, K, V)
           and then SA.Same (CPG.V_At (V, 0), SA.One),
  Post  => (for all I in 1 .. Wt.NB =>
              (if Wt.Points (I).Var /= 0 then
                 SA.Same (CPG.V_At (V, Wt.Points (I).Var),
                          CVG.EvalV (Wt.Points (I).Expr, V))))
           and then
           (for all I in 1 .. Wt.NA =>
              SA.Same (CVG.EvalV (Wt.Asserts (I).X, V), SA.Zero));

--  The registered hash circuit, with a valid witness, implies four
--  clauses of the relation on every evaluation that is OK.
procedure Lemma_Hash_Circuit
  (P  : PC.Packed_Circuit; K : CC.Certificate; Cx : CE.Context;
   Wt : CE.Witness; Sh : Shape_State;
   X, W : SA.Element_Array; Wr : SA.Seg_Array;
   V  : out SA.Element_Array)
with
  Ghost => Proof_Only,
  Pre   => PC.Valid (P) and then SA.Well_Formed (PC.Expand (P))
           and then CK.Accepts (P, K) and then CE.Context_Ok (Cx)
           and then Witness_Valid (P, K, Cx, Wt, Sh)
           and then Evaluated_Ok (P, X, W, Wr)
           and then V'First = 0 and then V'Length = Max_Vars,
  Post  => Shape_Ok (X, W) and then Bits (X, W)
           and then Chain (Decode_Private (W))
           and then Zero_Tail (Decode_Private (W))
           and then Length (Decode_Private (W));
```

The record abridges the declarations of the code: it drops the types of the records inside `Shape_State`, the `Model_Fits` conjuncts of `Lemma_Witness_At`'s postcondition (a bound on the size of the values, true at every point of the run) and the runtime part of `Check`'s precondition. The code is the reference.

- **`Evaluated_Ok`** is the premise of `Lemma_Accepts`, with the circuit's inputs laid out as X followed by W (`Mdoc_Inputs.Hash_Inputs`), X's first element one. It fixes the lengths of X and W, so `Shape_Ok (X, W)` is a conclusion of the theorem, not a premise.
- **The proof:**
  - `Lemma_Accepts` gives `Facts_Hold` at V, and `Homes_Hold` ties V to the inputs.
  - `Lemma_Forms_Hold` gives the forms at V, and `Lemma_Witness_At`, by `Lemma_Closed` at each claim, each bound point's equality and each required assertion's zero.
  - The theorem puts together one lemma per clause: `Lemma_Hash_Bits` (`Bits`), `Chain.Lemma_Assert_Hash` (`Chain`), `Tail.Lemma_Zero_Padding` (`Zero_Tail`) and `Tail.Lemma_Extract_Vind` (`Length`), each in a child unit of `Catalogue_Hash`.
  - `Run_Shape` says which expression each equality is about, so the template lemmas read the roles at V.
  - The lemmas of the next section turn them into block 2's statements and the four clauses.
- **The other clauses** (`Index_Bound`, `Value_Digest`, `Item`, the MAC and the rest) are block 5's, with the same check and their own templates. The theorem states only what is proved. The verdict of `longfellow_check_circuit` names the four clauses.

**What an evaluator need not trust.** The templates and the required set are means of the proof, not premises of the theorem.
- The premises of `Lemma_Hash_Circuit` are the circuit, the certificate, the inputs and the evaluation. Its conclusion is the four clauses of `Hash_Relation`, the relation of chapter 10 Section 1.
- If a template misstates upstream's function, or the required set is too small, one of two things happens. The check refuses the registered circuit, or `Lemma_Hash_Circuit` does not prove. Neither can make a false statement about the circuit.
- The same holds for `Run_Shape`: it is no premise to trust. If it misstated a gadget, `Lemma_Hash_Circuit` would not prove.
- Fidelity to upstream's source is a matter of reading, and it bears on whether the check accepts, not on what an acceptance means.
- What is left to trust for the four clauses, by the rows of the register:
  - **the run, T9:** `Check` returned `Accepted` on the registered pair; by its proved postcondition a valid witness exists; by `Lemma_Hash_Circuit` the four clauses hold on every evaluation of that circuit that is OK;
  - **the rows the walk already has:** R4, that upstream's production reader defines the LFC2 format, and T8, that the contracts at `Proof_Only` are not compiled;
  - **the Lean lemmas, L1 to L4:** `Lemma_Hash_Circuit` uses, through block 2, `Lemma_Output_Is_Bit` (G1) and `Lemma_Assert_Eqmod` (G3), proved in Lean and bridged by reading. That is why `Catalogue_Hash`'s lemmas and its child units are Gold over Lean lemmas, not plain Gold. G1 is reached through `Lemma_Is_Bit_At`, for `Bits`; G3 through block 2's `Lemma_Block`, which `Lemma_Transform_Block` calls, for `Chain`;
  - **T6:** `Same`, the logical equality of the field wrapper, is the equality of its element type;
  - **not the fact of the plucker's constant terms:** `Check` verifies it at each run (`Bad_Plucker`), so it is a conjunct of what the run of T9 establishes, not a row left to trust;
  - **the rows every proof and every run of this project rests on:** T1 (the compiler), T2 and T3 (GNATprove and its solvers), T7 (the release build relies on the proof).
- **The theorem is about an evaluation that is OK.** That a proof the verifier accepts comes with such an evaluation is upstream's soundness, row S1, outside this theorem.

### The lemmas the block proves

In the generic units of the check (`Catalogue_Polynomials`, `Catalogue_Unfolding`, `Catalogue_Forms`), in `Catalogue_Hash` and in its children `Blocks`, `Chain`, `Steps`, `Tail` and `Theorem`. They are Gold, except those that use block 2's bridges, directly or through another lemma, which are Gold over Lean lemmas, as `Lemma_Block` is. `Lemma_Is_Bit_At`, `Lemma_Hash_Bits`, `Lemma_Transform_Block`, `Lemma_Assert_Hash` and `Lemma_Hash_Circuit` are among them.

**The check:**
- `Catalogue_Polynomials.Lemma_Sub_M` (one substitution) and `Catalogue_Unfolding.Lemma_Sub_All` (one variable everywhere): where `Declared_Hold` holds, a polynomial and its substitution by a declared variable's form have the same value.
- `Catalogue_Unfolding.Lemma_Closed`: two polynomials whose difference has the empty normal form have the same value at every V; so, where the forms hold and the constant is one, a claim that closes has the value zero.
- `Catalogue_Hash.Lemma_Witness_At`: a valid witness gives, at every V where `Facts_Hold` and the constant is one, each bound point's equality and each required assertion's zero.

**One per template, linking its equalities to block 2's statements:**
- `Lemma_Is_Bit_At`: the template's v − v · v is `Bit_Assertion`, and its zero makes v a bit (`Lemma_Output_Is_Bit`). For `Bits`, `find_len` and G1.
- `Lemma_Pluck_At`, with `Lemma_Powers_At` and `Lemma_Pluck_Row_At`: the template of `pluck` is `Gadgets.Bits`'s polynomial at the element, so the four assertions give `Witness_Bits`.
- `Lemma_Unpack_At`, through `Gadgets.Bits.Lemma_Unpack`: the 32 bits of a word from its 8 elements, as `Bits_Of`.
- `Lemma_Afe_At` and `Lemma_Afe_Word`: the template's product tree is the product of `Factor (I, B)`.
- `Lemma_Add_At`: `BitAdder::add` is the product of the summands' elements.
- **`Lemma_Eqmod_Grouping`, with `Lemma_Eqm_At`, the grouping of T1:** the template of `assert_eqmod`, with the generator's grouping of the sum T1, equals `Assertion` in the model's in-a-row order (chapter 10, the note under G4). The most delicate lemma of the block.
- One lemma per function, `Lemma_Not_At`, `Lemma_And_At`, `Lemma_Xor_At`, `Lemma_Or_At`, `Lemma_Ch_At` and `Lemma_Maj_At`: over bits, `land`, `lxor`, `lor`, `lor_exclusive`, `xor3` are their Boolean functions, and `lCh`, `lmajority` are `Ch_Bit` and `Maj_Bit`.
- `Blocks.Lemma_Xor3_At`, with the rotations in `Blocks.Lemma_Sched_At` and `Blocks.Lemma_Round_At`: `Sigma0`, `Sigma1`, `sigma0`, `sigma1` are the rotations of `Sha256`, as `Xor3` of bits.
- `Blocks.Lemma_Transform_Block`: an instance of `assert_transform_block` gives `Lemma_Block`'s premises (the message and state bits as `Bits_Of`, `Witness_Bits`, `Assertions_Hold`). With `Lemma_Block` and `Lemma_Holds_Unique`, the block's output is `Compress_Spec` of its inputs.
- `Chain.Lemma_Assert_Hash`: the selection by `veq` over the 40 blocks makes e the state after block nb, and nb is in 1 to 40. nb's bits are bits by `Bits`, so each `veq` is 1 exactly at b + 1 = nb (`Lemma_Veq_At`), and the selected value is the h1 element of block nb − 1, or 0 when nb is outside 1 to 40. At 0 the plucker gives its constant terms, none of which is 0 or 1 (the conjunct `Plucker_Ok` of `Witness_Valid`). They would then equal the bits of e, which `Bits` makes bits, a contradiction. So nb is in 1 to 40, and the selected value's bits are those G1 plucked from that element, bits by G1. The 256 assertions that each bit of the selected state is a bit, which `pluck` makes and upstream's circuit has, are not needed and are not in the required set.
- `Lemma_Imp_At`: a · (1 − b) = 0 over bits is a ⇒ b.
- `Tail.Lemma_Zero_Padding`: the 2,560 assertions give that every byte from block nb on is zero.
- `Tail.Lemma_Find_Len`: the length's 64 bits are the bits of block nb's length field.
- `Tail.Lemma_Extract_Vind`: the zero bits give `Length_Ok`.

**The comparisons over bits, new:**
- `Lemma_Eq_At` (the tree of `eq_reduce`) and `Lemma_Veq_At`: `veq` of n bits and a constant is 1 exactly when their value is the constant, and 0 otherwise.
- `Lemma_Lt_At` (the tree of `lt_reduce`) and `Lemma_Lt_Split`: `vlt` is the comparison of the values, through the tree of `lt_reduce`.
- `Lemma_Vleq_At`: `vleq` is `vlt` or `veq`, as `logic.h` 948 to 954 writes it.

**The clauses:**
- `Chain.Lemma_Chain_Blocks`, with `Chain.Lemma_Assert_Hash` for the clause: block by block over the 40 blocks, the state after block nb is `Signed_Digest`'s, since `State_After` recomputes it with `Sha256.Trace.Compress`, whose postcondition is `Compress_Spec`. So `Chain` holds.
- `Lemma_Hash_Bits` (in `Catalogue_Hash`): every instance of `assert_is_bit` gives the clause `Bits`.
- The records' lemmas of `Catalogue_Hash.Steps`: what the run keeps of `assert_hash`, `assert_zero_padding`, `find_len` and `extract_vind`, the inputs of the clauses' lemmas.
- `Theorem.Lemma_Hash_Circuit`, the theorem above.

### What the catalogue does not use

- **`Local_Check`**, the regrouping of ADR 0093: the unfolding replaces it for the gadgets. It stays in main, used by no catalogue claim.
- **The generator's labels:** no emitter of upstream's C++ is built, patched or pinned.

### The run on the registered circuit, row T9

The register's row T9 lists two runs of proved code on the registered hash circuit, by `longfellow_check_circuit` in the release build. Each run gives:
- the SHA-256 of the circuit file, and of the certificate;
- the digest of the checker's sources at the commit;
- the command, which anyone repeats:
  `longfellow_check_circuit --field gf2_128 --circuit tests/vectors/upstream/mdoc/8d079211…_hash.lfc2 --certificate tests/vectors/certificates/8d079211…_hash.lfck`;
- who runs it: the step `cli` of `make check` at every gate, on the proving machine.

| Run | What it establishes |
| --- | --- |
| The walk | The registered hash circuit is accepted with the certificate's counts. With `Lemma_Accepts`, every fact holds at the values of an evaluation that is OK. |
| The catalogue | `Check` returned `Accepted` on the registered pair; by its proved postcondition a valid witness exists; by `Lemma_Hash_Circuit` the four clauses `Bits`, `Chain`, `Zero_Tail` and `Length` hold on every evaluation of that circuit that is OK. |

Both runs read the same files in one invocation, so their digests are the same. The program prints `walk: accepted` and `catalogue: accepted`, and the line "proved:" names the four clauses.

## Alternatives considered

- **Step-by-step matching:** each template step against one wire's meaning, as the template writes it. Rejected: the generator's grouping breaks it on 56.5 % of the claims (inlined bits, absorbed `land`, shared factors). The matcher would need the grouping as data.
- **A fixed set of rewrites, each with its lemma.** Five rewrites cover 99 % of the claims. The sixth, the regrouping of the `lt` and `lor` chains of `vleq` and `assert_implies`, has 30 shapes and up to 20 substitutions. The rewrites describe the compiler's grouping rather than upstream's source, and each needs a bridge lemma back to block 2's statements. Rejected for the unfolding, whose one generic lemma rests on `Declared_Hold` itself.
- **The generator's labels**, ADR 0091's piece 3: a patched copy of upstream's generator that records each wire's gadget and role. Rejected, for three reasons:
  - the values find every binding without it;
  - every port is a fixed position or a role of an earlier instance, by reading;
  - it would add a build of upstream's C++ at a release, and a patch, to the evidence.
- **The order of substitution as a hint in the certificate.** Sound, since every substitution is. It costs one variable per substitution, 5.6 million, about 16 MB. A hint per shape has no name for the compiler's intermediates other than the fixed rule. Rejected for the rule.
- **The greedy order:** the substitution that leaves the smallest difference. Measured: 1,589 claims do not close within 40 substitutions. Rejected.
- **A variable for every step:** the certificate binding each product to a declared variable or to a meaning built for it. The circuit has no variable for 626,952 products, and a meaning built for one would be a second copy of the gate that reads it. Rejected for "none", the expression carried.
- **`Run_Shape` as a replay of the templates over the witness:** a ghost recursive function that walks the templates with two cursors into the witness, recomputes the tests for constant and short operands, and compares each point. Rejected: it is the second program of a model of the run, about twice the work, and `Run_Shape` would no longer be a predicate an evaluator reads beside upstream's source.
- **A point at every place that may be one:** the engine making a point with binding none wherever it now skips one, so that each instance's positions are closed functions of the layout. Rejected: the rule of the binding points, `bindings.py`, the certificate's section and its size would change, and the index functions would still count each template's points by hand.
- **The values check as the evidence** (row V15): a tested polynomial identity at two points, 2^-77. For the four clauses it is replaced by the proof. The script stays (Consequences).
- **One bit assertion per element for G1,** since the four are proportional. A weaker hypothesis on the circuit, and further from upstream's source. Rejected for the four.
- **The certificate's size: four ways to bring it under the 10 MB of ADR 0093,** measured on the registered circuit (12,016,644 bytes with the plucker's rule above; 13,726,020 without it). Each was rejected for committing the file as it is:
  - **A run-length coding of the section:** a run of none and a run of consecutive variables, each as a value and a length. It is larger: 15,665,954 bytes. Consecutive variables almost never follow each other, and of 3,251,654 runs of bound points 3,186,584 have length one.
  - **A coding of each variable from the walk:** an offset from the variable the circuit gives the operands' product. Not measured. Rejected because the reader would depend on the walk.
  - **The certificate committed compressed,** decompressed by a standard tool before the checker, with the digest on the uncompressed bytes: 3,453,853 bytes with gzip. It is sound, since no decompressor is linked into the proved program. It saves nothing, since git stores the raw file compressed at 3,461,038 bytes. It also costs more at each regeneration, since the raw file's unchanged walk part is stored as a delta and a compressed file is not, and it adds a step for every reader.
  - **The certificate produced in the gate by `scripts/bindings.py`,** about 25 minutes at each gate, and a script in the path of the evidence that is otherwise only checked.

## Consequences

- **ADR 0091's piece 3 is superseded.** Its Status line gets a note: the instances are bindings written by `scripts/bindings.py` from the relation's side, untrusted; the generator is not instrumented.
- **The certificate grows** by the bindings, about 5 MB, to about 8 MB. It is still committed beside the circuit and pinned by its digest.
- **The time and memory of the check**, measured on the proving machine on 2 December 2026, release build, three runs, the median:
  - `longfellow_check_circuit` on the registered pair takes 52.5 seconds and 565 MB at peak, against 3.1 seconds and 125 MB for the walk alone. The 5.6 million substitutions take about 39 seconds of it, most of them in the claims of the plucker.
  - **The peak is reached while the table of forms is built.** The walk's own pool is freed when the walk returns. What is held then, from the sizes of the types and the counts of the registered circuit:
    - the table of forms at its capacity, 2^23 slots of 24 bytes: 201 MB;
    - the start of each form, sized to the walk's bound of 2^22 variables: 17 MB;
    - the table of the 284,453 assertions with their meanings, 184 bytes each: 52 MB;
    - the build's own pass over the layers, as the walk's: the products and coefficients of one layer at the walk's bound of 2^22 slots, 101 MB, and the shapes and coefficients of two consecutive layers, up to 1,600,469 wires at 85 bytes, 136 MB;
    - the two files, the packed circuit and the certificate with its bindings, about 60 MB.
  - **Against the estimate.** The estimate from the types was about 320 MB: the used slots and starts (187 MB), the walk's pool and the claims' buffers. The rest is the slack of the capacities over the used counts (about 30 MB), the assertion table, which the estimate left out, and the build's pass over the layers, which holds the coefficients of each wire as well as its shape. The claims' buffers, four polynomials of 3.1 MB, are allocated after the build's pass is freed and do not add to the peak.
- **The values check changes its job.**
  - For the four clauses it leaves the gate when the code merges. The proved check replaces it, and the second computation is the exact check `scripts/bindings.py` makes in Python on every claim.
  - The script is not deleted. For the clauses not yet proved it can be interim evidence in block 5, with row V15 saying which clauses it covers. Block 5's design decides.
- **Block 5** adds the templates of G5 to G8, with the same check, its own measured bounds and the maintainer's OK on any change of a limit.
- **Chapter 10** gains the catalogue's section:
  - the templates beside upstream's code;
  - the binding points and the rule for absorbed products;
  - the unfolding, with a worked example (a round's Ch with its two absorbed `land`);
  - the observation on G1's four assertions;
  - what an evaluator need not trust, and the rows left, as listed under the theorem;
  - the run of T9.

## Verification impact

- **New units,** proved in two new partitions:
  - `catalogue`: the generic units of the check, each with its GF(2^128) instance, `Catalogue_Polynomials` and `Catalogue_Unfolding` (Gold on the verdict, Silver on the statuses), `Catalogue_Forms` (Gold on `Forms_Match` and `Lemma_Forms_Hold`), `Catalogue_Values` and `Catalogue_Engine` (Silver, with the postconditions the witness reads); and `Catalogue_Hash` (the templates, the required set, `Run_Shape`, `Check`, `Lemma_Hash_Bits`): Silver on the run, the witness on acceptance proved, Gold over Lean lemmas on the lemmas that use block 2's bridges;
  - `catalogue-clauses`: the children of `Catalogue_Hash`, `Blocks`, `Chain`, `Steps` and `Tail` (the lemmas of the clauses) and `Theorem` (`Lemma_Hash_Circuit`): Gold over Lean lemmas, through `Lemma_Output_Is_Bit` and `Lemma_Assert_Eqmod` (rows L3 and L4). Their headers say so.
- **Why two partitions.** The generation of `Catalogue_Hash`'s proof is long and serial; the lemmas of the clauses are in child units so that their proof is generated and run apart from it, in parallel.
- **`Circuit_Certificates.Read`** reads the bindings' section: Silver on any bytes.
- **No existing contract changes, and no prover setting.**
- **The gate's step `cli`** prints both verdicts on the registered circuit. It requires a refusal on a changed binding of the certificate and, in the circuit, on a changed coefficient of the plucker and a changed round constant; and it requires the catalogue not to run on a header whose count of public inputs is not the relation's.
- **The register.** After the merge:
  - **T9** is written with both runs and their digests.
  - **R2** reads, for the hash circuit:
    - the clauses `Bits`, `Chain`, `Zero_Tail` and `Length` are proved, cited to `Lemma_Hash_Circuit` and the run of T9, over the rows named under the theorem (R4, T8, L1 to L4, T6, T1 to T3, T7) and for an evaluation that is OK (S1);
    - the other clauses of `Hash_Relation` are tested, by `relation_cases` and, where block 5 decides so, by the values check.
  - **V15** covers no proved clause. It is removed, or narrowed to the clauses block 5 assigns to it.
  - The trust model's row on the circuits' semantics says the same, with the same list of rows.

## References

- ADR 0091 (the milestone, piece 3), ADR 0093 (the model, the facts, the limits), ADR 0094 (the certificate without hints).
- Chapter 10 Sections 2 (block 2's lemmas), 3 (the checker) and 5.3 (the values check).
- Upstream at 0d92f80c: `circuits/logic/logic.h`, `circuits/logic/bit_plucker.h`, `circuits/logic/bit_adder.h`, `circuits/sha/flatsha256_circuit.h`, `circuits/mdoc/mdoc_hash.h`.
- #222, #171, #224.
