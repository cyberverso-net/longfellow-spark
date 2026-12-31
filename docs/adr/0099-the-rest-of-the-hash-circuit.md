# 0099 The rest of the hash circuit: the item's blocks in `Catalogue_Hash`, a second unit, and the amendments to the catalogue

## Status

Proposed while #172 is open; Accepted with the pull request of its last step. Amends ADR 0095 (the binding points, the table of limits, the units, what an entry of the table of assertions names, the premises of `Lemma_Hash_Circuit`) and ADR 0094 (the format's version).

## Date

(the day it is accepted)

## Context

ADR 0095's check proves four clauses of the hash relation on the registered circuit: `Bits`, `Chain`, `Zero_Tail` and `Length`. The others need the gadgets G5 to G8 and two more SHA-256 blocks, those of the digest of the disclosed item. Chapter 10 explains the circuit's parts for a reader who is not a cryptographer.

Each figure below says what gives it. "Measured before the implementation" marks a figure given by a prototype outside the repository, on the registered circuit; the last pull request of this record replaces each one with the figure of the Ada check or of a repository script.

- **The required assertions.** The values check, extended to the ten clauses, finds 284,984 assertions of the circuit that the relation requires, and none of the circuit is left over. Measured before the implementation; replaced by the figure of `scripts/values-check.py` once it holds the ten clauses.
- **The certificate's entries.** The final certificate holds 284,600 of them. The difference is 256 plucked bits of the selected state in `assert_hash`, which the catalogue leaves out on purpose, and 128 assertions of the item's padding that are identically zero. Measured before the implementation; replaced by the count of `scripts/bindings.py` for the final certificate.
- **The binding points.** The item's two blocks add 195,142 binding points, 732 more than `Max_Bindings` leaves (`scripts/bindings.py`, with this record's first pull request). The rest of the relation adds about 360,000 (measured before the implementation).
- **The values' size.** The sum of the MAC is a value of 128 terms, and the claim of its point one of 129, above `Max_Value_Terms` (measured before the implementation).
- **The outputs.** Two required assertions are outputs of the circuit, which the table of assertions does not hold (measured before the implementation).
- **Exact unfolding.** With the outputs as entries (point 7), every required assertion of the new part closes by exact unfolding: 3,364 of 3,364, the two outputs included (measured before the implementation, 24 December 2026).
- **The places.** Four places of the new templates need a binding point that the rule of ADR 0095 does not give (measured before the implementation; point 6).

## Decision

**1. The item's blocks in `Catalogue_Hash`.** `Catalogue_Hash` checks every SHA-256 block of the circuit: the 40 of the message's chain and the 2 of the item, numbered 40 and 41. Block 40 starts from SHA-256's initial state, as block 0 does. The new index is `Hash_Block`, 0 to 41; `Block_Index` stays 0 to 39 for the chain.

**2. What this costs in applicability.** The five parts of the shape (`Shape_G1`, `Shape_Words`, `Shape_Sched`, `Shape_Rounds`, `Shape_Final`) now quantify over 42 blocks. So the premise of `Lemma_Hash_Circuit` asks for a shape valid on 42 blocks, not 40. The theorem applies to fewer shapes. What an accepted check gives is not reduced: `Run` builds all 42 blocks, and `Check` gives the premise. A certificate of the four clauses alone, the one pinned before this record, no longer satisfies it. The author agreed to this change of a merged theorem's contract. The same premise grows, for the same reason, in these declarations, all ghost:
- `Catalogue_Hash`: `Run_Shape`, `Witness_Valid`, `Lemma_Words_Done`, `Lemma_Witness_At`, `Lemma_Hash_Bits`;
- `Catalogue_Hash.Blocks`: `Shape_Block_Ok`, `Lemma_Word_Bits_At`, `Lemma_H0_Bits_At`, `Lemma_X_Bits_At`, `Lemma_Block_Assertions`, `Lemma_Transform_Block`;
- `Catalogue_Hash.Chain`: `Lemma_Same_Unpack`, `Lemma_H0_Next`, `Lemma_Chain_Blocks`, `Lemma_Assert_Hash`;
- `Catalogue_Hash.Steps`: `Lemma_Ends_Put`;
- in bodies only: `Close_Blocks`, `Lemma_Chain_Step`, `Lemma_E_State_Bit`.

The bound on the block in their contracts does not change. Inside this repository nothing relies on a shape valid for 40 blocks alone; the loss is for a future user of these lemmas.

**3. `Run` hands out the length's bits.** `Catalogue_Hash.Run` gets a parameter `Lb : out Len_Values` and one clause more in its postcondition: when the run is not refused, `Lengths_Are (Lb, Shape)`, bits 3 to 14 of the length as `Shape_Length` records them. This adds a parameter and a clause, and removes nothing. `Run` with `Lb` was proved: 138 checks, the slowest 46.9 s, proved alone. A second clause states that the values handed out in `Lb` are valid, refused run or not; `Catalogue_Mso.Run` requires it. It adds a clause and removes nothing.

**4. A second unit, `Catalogue_Mso`, for the rest.** It checks five `check_index`, the two dates, the device key, the value digests, the item's fields and the MAC, in a second run on the same engine, after the first. Its `Run` takes `Lb` and requires `Lengths_Are`; it reads `Catalogue_Hash.Shape` and does not write it, so `Catalogue_Hash.Run_Shape` still holds after it. When the first run is refused, the second leaves the status as it is: a refusal stays a refusal. `Catalogue_Mso.Check` accepts only when both runs are done, the engine is still running and the whole section has been read.

**5. One theorem for the relation.** `Catalogue_Mso.Theorem.Lemma_Hash_Relation`: with both witnesses valid, every evaluation of the circuit that is OK satisfies `Hash_Relation`, which is `Bits` and ten members of `Clause`. To apply the lemmas of every clause at one valuation, `Lemma_Facts` moves from the body of `Catalogue_Hash.Theorem` to its spec, with one clause more: the public inputs at V (`X_Is_V`), beside the private ones. `Lemma_Hash_Circuit` is split: `Lemma_Hash_Circuit_At` takes V with those facts; `Lemma_Hash_Circuit` calls `Lemma_Facts` and then it. Its contract does not change.

**6. A third kind of binding point.** To the two kinds of ADR 0095 is added: a place that a template names, whatever the value's length. At this record's date there are four, each with its reason:
- the leaf of the comparison in `check_index` (`logic.h` `lt_reduce`; `mdoc_hash.h` 316 to 320): without it the five `index < length` do not close;
- the twelve length bits it reads, at their definition (`mdoc_hash.h` 299 to 312): without it the same five carry values of 74,088 terms;
- the output of the comparison `j < len` (`mdoc_hash.h` 457 and 471): without it sixteen assertions of elementValue do not close;
- the bits of the CBOR head and of the byte after it, and the field's length, where `check_cbor_length` takes them (`mdoc_hash.h` 351 to 388): without it a value of 6,561 terms is carried.

This record gives the rule and the four places at its date. The list as it stands afterwards lives in the headers of the templates that name a place and in chapter 10.

Soundness does not depend on where a point is. `Point` accepts any valid value, and each point leaves `Point_Closes` in the witness: the claim is checked by exact unfolding. A value with no point is the template's own expression. If the script and the template disagree on the places, the check may refuse; it cannot accept a false equality. Reproducing the intended places is a check of reproducibility, apart from soundness.

**7. The outputs of the circuit are entries of the table of assertions.** Each output G becomes one entry after the terms. Its first meaning is that of output wire G on layer 0; its second is the constant one, a meaning of one entry, variable 0, coefficient one. Its number in the layer is `Len (P, 0) + 1 + G`; its number in the circuit, the one the certificate names, is the count of terms plus one plus G. `Catalogue_Forms.Asserts_Match` allows one more case, `Output_Is`: it is the one predicate that allows more. The author agreed to this change of a merged predicate, as to the premise of point 2. Nothing is lost: its only use is `Lemma_Entry_Zero`, whose conclusion, the entry's product is zero where the facts hold, follows for an output from `Outputs_Zero`, which the walk proves.

Every required assertion closes by exact unfolding, the two outputs included (3,364 of 3,364, measured before the implementation, 24 December 2026); this does not rest on a comparison of values. The Ada check of the outputs is shown by tests: a nonzero output, a zero output, terms that are not assertions before the outputs, the first and the last output named; and by the hostile case where the term of an output is replaced.

**8. The limits.**

| Constant | What it bounds | Measured, bound | Status when exceeded |
| --- | --- | --- | --- |
| `Max_Bindings` | binding points with a variable or none | 4,195,036 with the item's blocks (`scripts/bindings.py`), 2^23 | `Too_Many_Bindings` |
| `Max_Value_Terms` | terms of one template value, the claim of a point included | 129, 129 | `Claim_Too_Large` |

2^23 is the next power of two above the count, as ADR 0095 sizes its counts. `Max_Value_Terms` is 129 and not the next power of two: the bound is exact by construction (the MAC's sum of 128 bits, and the variable of its point), and a value's size is paid in the check program's time, about a fifth more at 129. The table of ADR 0095 lacked `Max_Value_Terms`, though it said it had every constant whose excess is refused. The other limits do not change. Where each is named:
- `Max_Bindings`: a type, `Catalogue_Engine.Point_Array`; one executable guard, in `Circuit_Certificates.Section`, giving `Too_Many_Bindings`; proof contracts in `Circuit_Certificates` (`Read`'s postcondition, `Section`'s and `Scan`'s, two loop invariants), `Catalogue_Engine` (`Witness_Ok`, `Points_Valid`, `Run_Ok`, `Point`) and `Catalogue_Hash` (`Check`'s and `Check_Built`'s preconditions). All read the constant; no text changes.
- `Max_Value_Terms`: the generic parameter of `Catalogue_Values`, 64 in the instance `Catalogue_Values_GF2_128`, now 129; the types `Value_Count` and `Value_Index`; executable guards in `Catalogue_Values` (a value full is refused) and two in `Catalogue_Engine`; proof contracts, most of the 63 places that name it in `Catalogue_Values`, and four in `Catalogue_Engine`. The test instance in `Catalogue_Kat_Cases` keeps 64.

**9. The certificate's format is version 4.** The layout is that of version 3. A number in the section of assertions may name an output. The reader refuses versions 2 and 3 (`Old_Version`). One certificate, one section, read by the two runs one after the other.

**10. The subfield boundary is pinned.** The combined check, `Check_Files`, refuses a circuit whose subfield boundary is not `Public_Count + W_Pads`, 85,112. The theorem does not need it. Upstream's zero-knowledge theorem assumes it, and the check is where a changed boundary would otherwise pass unseen.

**11. Two steps.** The first pull request carries the changes of points 1 to 3, 5 (`Lemma_Facts` and the split), 6 to 9 to merged units. It keeps the four-clause verdict and row T9 as they are: `Catalogue_Hash.Check` accepts the new certificate, since its one run reads the whole section. In that step the outputs' entries and the values of 129 terms are exercised by tests only, not by the registered certificate. The last pull request carries `Catalogue_Mso`, the combined check with the subfield boundary, the theorem, the final certificate and the wording on the whole relation. Between the two, main holds a version 4 certificate with the four-clause verdict.

## Alternatives considered

- **A copy of the compression in the new unit.** `Catalogue_Hash` would not change and no premise would grow. It proves the compression twice at every gate, about two and a half hours by analogy with the partitions that prove it today, and keeps two texts of it. Measured for the chosen way, the item's blocks in `Catalogue_Hash`: the partitions `catalogue` and `catalogue-clauses` take 400 and 96 minutes, against 391 and 86 before, with nothing unproved and no check above 60 s.
- **The compression in a unit of its own.** Ghost records cannot leave a procedure that is not ghost except through state its caller names, so the spec changes too, with new proof in the run.
- **The new unit computes the length's bits again.** About 760 binding points and a new lemma at V over 40 blocks that ties them to `Shape_Length`. Not needed: `Run` with `Lb` was proved (point 3).
- **A second derivation of the valuation in the new unit.** About 50 lines of proof copied, and the split still needed for the same V.
- **A second certificate for the new unit.** Two files, two pins, and a verdict that rests on both.
- **`Max_Value_Terms` kept, with a binding point inside the MAC's sum.** The circuit has no variable there.
- **`Max_Value_Terms` kept, with a point given in two parts.** It changes the witness's predicates.
- **Splitting the loops of `Run` so that the first bindings stay a prefix of the certificate.** More text in `Run`, and the repository grows by the same amount.

## Consequences

- An evaluator reads one certificate and one theorem for the hash circuit. The header of `Catalogue_Hash` says that it holds two blocks of a clause whose proof ends in `Catalogue_Mso`.
- Row T9 rests on the new certificate. The clauses that rows R2 and V15 left to reading and test are proved.
- What stays as it is: the correspondence of the reader (R4), the protocol's soundness (S1), the public decoding, and the conditions on the issuer and the relying party, which are apart from the circuit's implication.
- Whether a second theorem proves what the relation means against a model of the MSO is decided at the milestone's close (ADR 0091).
- The lint for issuers takes the document `Parse` takes. An unlisted complete `58 20` head gives a warning with its offset; `No_Digest_Head_At_End` gives a refusal.
- The check program takes about a fifth more time, from the values of 129 terms.
- The gate from scratch becomes longer. By how much is filled in when the last step of #172 is merged, from that step's gate.

## Verification impact

The checks of each unit, the slowest of them, and what is proved at Gold over the Lean lemmas are filled in when the last step of #172 is merged, from that step's gate. The second step changes them.

- No assumption is added.
- **Two changes to merged contracts that are not additions,** both agreed by the author:
  - the premise of `Lemma_Hash_Circuit` and of the lemmas of point 2 asks for a shape valid on 42 blocks, not 40;
  - `Catalogue_Forms.Asserts_Match` also allows an output; the lemma that reads it, `Lemma_Entry_Zero`, has the same conclusion.
- `Run`'s postcondition says more. Two capacities grow.
- **Proof constructs.** One `pragma Assert_And_Cut` in `Run`, after the loop of the blocks, the first in the repository: proved like an assertion, after which the provers know only what it states; it adds no assumption (chapter 10 Section 4.3). `Lemma_Pad_Byte` hides the body of `Bit_Set`, as `Lemma_Above_Count` does. Both are in bodies; no contract and no prover setting changes.
- **The hostile cases,** each a pair that the walk accepts and the check must refuse (`scripts/catalogue-hostile.py`):
  - the four of ADR 0095 stay: a binding changed, the plucker changed, a round constant changed, the public inputs changed;
  - the term of an output replaced: the output's entry no longer names an output, so the check refuses where it would otherwise close an assertion the circuit does not make;
  - a version 3 certificate: the reader refuses it (`Old_Version`), so no certificate of the old meaning is read under the new one;
  - with the last pull request: one binding of the item's blocks changed, and one constant of a key changed, each showing that the new templates read the circuit and not the certificate's claims; the subfield boundary changed and the identifier recomputed, showing point 10.

## References

ADR 0091, 0093, 0094, 0095; chapter 10; upstream at 0d92f80c: `mdoc_hash.h`, `logic.h`, `routing.h`, `cbor_byte_decoder.h`, `memcmp.h`, `mac_circuit.h`, `compiler.h`.
