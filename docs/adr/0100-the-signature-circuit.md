# 0100 The signature circuit: the P-256 catalogue, G9 to G12, and the bridge to upstream's ECDSA model

## Status

Proposed while block 6 (#173) is open; Accepted with the pull request of its last step.

## Date

(the day it is accepted)

## Context

ADR 0091 gives block 6 the signature circuit of the version 7 pair, with the gadget types G9 to G12. The circuit checks two ECDSA signatures over P-256 and three MACs (chapter 9 Section 3.5):
- the issuer's signature on the digest e;
- the device's signature on e2;
- the MACs that tie e and the device key to the hash circuit.

Each figure below says what gives it. "Measured before the implementation" marks a figure from a prototype outside the repository, run on the registered circuit. The last pull request of this record replaces each one with the figure of the Ada check or of a repository script.

- **The census.** The registered signature circuit has 21 layers, 481,833 terms, 158,159 variables and 234 outputs.
- **The limits.** The prototype of the bindings, instrumented, gives these maxima on the registered circuit (measured before the implementation):
  - 224,657 binding points;
  - a degree of 10 before cancellation;
  - values of 1,027 terms at their insertion.
- **The values' size.** Only nine values exceed 45 terms: the reconstructions of the scalars, the end of the curve's loop, and the sums of the MAC. Every other value has at most 27 terms (measured before the implementation). With GNAT on the author's laptop, a P-256 value of 1,027 terms takes 82,168 bytes, and one of 27 terms takes 2,168 (measured).
- **Upstream's Lean.** Upstream's ECDSA model at fde2947a states the circuit's soundness under hypotheses that upstream's pull request 215 corrects. Neither 215 nor 225 is merged, and 225 does not build as it stands.
- **The inverse.** `P256_Field.Inv` is Silver only: no contract states `E * Inv (E) = One` (ADR 0016, register row V3). No law of the field proved in SPARK excludes zero divisors.

## Decision

**1. The checker and the catalogue over P-256.** They are instantiated over the base field of P-256, with the limits of the table below as generic parameters of each instance. The instances showed that three generic bodies must change: `circuit_checker-lemma_accepts.adb`, `catalogue_forms.adb` and `catalogue_values.adb`. Over P-256 the provers did not prove three of their lemmas within the step limit, because the field's contracts make each goal heavier. Their proofs are split into smaller steps. No contract, generic parameter or prover setting changes, and the GF(2^128) instances are proved again with the new bodies (chapter 10 Section 4.4). Two instances of the values share one instance of the polynomials:
- a wide one, of 1,027 terms, for the nine large values;
- a narrow one, of 27 terms, for the templates' vectors.

| Limit | GF(2^128) | P-256 |
| --- | ---: | ---: |
| `Max_Form` | 3 | 2 |
| Terms and slots of a wire | 128 | 1,024 |
| Layer slots, variables | 2^22 | 2^18 |
| `Max_Degree` | 18 | 10 |
| `Max_Claim_Terms` | 15,300 | 2,048 |
| `Max_Substitutions` | 20 | 1,025 |
| `Max_Form_Pool` | 2^23 | 2^19 |
| `Max_Value_Terms` | 129 | 1,027 |

**2. The templates.** A unit `Catalogue_Sig` holds the templates of the signature circuit, as upstream's code writes them at 0d92f80c:
- the bit inputs and the plucker of two bits;
- `verify_mac`, with the GF(2^128) product computed over P-256 (G9);
- `EltMuxer` and the scalar multiplication's steps (G10, G11);
- the comparisons with n (G12).

**3. The relation.** `Mdoc_Relation.Sig` states the circuit's checks as the circuit makes them (chapter 10 Section 7):
- the public bits and the plucked elements;
- the two ECDSA checks of `verify_signature3`, condition by condition;
- the messages below n, equal to their inputs modulo p;
- the tag equation.

`Mdoc_Relation.Sig.Conditions` states the hypotheses that give the relation its meaning.

**4. The pair's theorem.** `Lemma_Pair` joins the signature relation with the hash relation through the tags. It does so under the named hypothesis that the MAC binds the messages. It needs every clause of the hash relation, so it depends on block 5's whole theorem: block 6's last pull request comes after block 5's last.

**5. G9 and G11 are proved in Lean.**
- **G9** is this project's own proof: upstream's `gf2_128_mul` over a field computes the GF(2^128) product of the repository's model `GF128.mul`.
- **G11** uses a declared copy of upstream's `formal/circuits/ECDSA` at fde2947a, with upstream's pull request 215 applied. Before anything builds on it, a test shows that the copied theorem is not vacuous: a real signature among the repository's test vectors meets every hypothesis, checked by the kernel.
- **The link** between the model's scalar and the circuit's e modulo p is this project's lemma.

**6. The order of the points of P-256.** The copied theorem needs every point of the curve to have order n. This is proved in Lean from three facts:
- n is prime, by a Pratt certificate;
- n · G = O, computed by the kernel;
- Hasse's bound on the number of points.

Hasse's bound is a hypothesis of the Lean theorem, not proved here. The record says it in words: it is trusted.

**7. No zero divisors over P-256** (register row L7). A SPARK lemma `Lemma_No_Zero_Divisors` states that a product of P-256 field elements is zero only if one factor is zero. Its body is outside SPARK, like those of the bridges L3 and L4. It cites a Lean theorem over `ZMod p256_p`, which follows from p's primality. What the bridge leaves to reading is that the SPARK statement is the Lean one: `P256_Field.Mul` is the product modulo p (proved Gold), and `Zero` is 0.

**8. The certificate.** One certificate per circuit, format version 4, pinned beside the circuit (row T10).

**9. New rows of the trusted base:**
- Hasse's bound (point 6);
- the bridges L5 (G9), L6 (G11) and L7 (point 7);
- T10, the run of the check on the registered signature circuit.

## Alternatives considered

- **Adopting upstream's pull request 225.** It does not build, and its content is supplied otherwise.
- **This project's own proof of G11, without the model.** It costs 4 to 7 weeks more. It is kept as the plan B, if the copy shows a vacuity that a lemma cannot close.
- **The relation in the circuit's form, with the ECDSA meaning trusted.** This contradicts ADR 0091.
- **The cofactor of P-256 taken from NIST SP 800-186 and SEC 2,** instead of Hasse's bound. This trusts a figure, not a theorem. The author chose Hasse's bound.
- **"No zero divisors" derived in SPARK.** It needs a proved law of the inverse for every nonzero element. `Inv` has none (ADR 0016), and `Field_P256.Checked_Inv` checks its result at run time only.
- **A point in two parts,** instead of `Max_Value_Terms` 1,027. It changes the witness's predicates to save a few seconds of the check program.
- **One wide instance of the values.** Every vector of a template would then take about 82 KB per element, and the check's stack about 42 MB instead of less than 3 MB.
- **One certificate for the pair.** It binds nothing more.

## Consequences

- The check program gains a P-256 path.
- The gate's proof grows by the P-256 instances and `Catalogue_Sig`. The estimate is 1,780 to 4,270 minutes of work, to be measured by the early experiment.
- Chapter 10 gains the signature circuit's sections, and chapter 9's conditions table gains its rows (#289).
- Block 6's last pull request waits for block 5's last.

## Verification impact

- **Gold:** the P-256 instances, `Catalogue_Sig`, the relation's lemmas and `Lemma_Pair`. The relation and its conditions are Silver, as for the hash circuit.
- **Proved in Lean,** under rows L5, L6 and L7: G9, G11 and the absence of zero divisors.
- **Trusted:** Hasse's bound.

## References

- ADR 0016, 0091, 0093, 0094, 0095, 0096, 0098, 0099.
- Upstream at 0d92f80c: `lib/circuits/mdoc/mdoc_signature.h`, `lib/circuits/ecdsa/verify_circuit.h`, `lib/circuits/mac/mac_circuit.h`, `lib/circuits/logic/bit_plucker.h`.
- Upstream at fde2947a: `formal/circuits/ECDSA`; upstream's pull requests 215 and 225.
- NIST SP 800-186, Section 3.2.1.3; SEC 2 v2.0, Section 2.4.2.
- J. H. Silverman, *The Arithmetic of Elliptic Curves*, Theorem V.1.1 (Hasse's bound).
