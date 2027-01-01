# Chapter 10: certified circuits

The milestone Certified circuits ([ADR 0091](../adr/0091-certified-circuits-milestone.md)) replaces the trust in the registered circuit files (register row R2) with a proof. A checker, written and proved in SPARK, will read a circuit file with a certificate from upstream's generator and accept it only if the circuit implies a relation stated here. This chapter states the relations and their conditions, and the checker as the blocks add it.

What the chapter holds today, blocks 1 (#168) to 3 (#170):

- the conditions for certifying the circuit and their names in the specification (the opening section);
- the relation of the version 7 hash circuit, clause by clause, its public interface, the hypotheses that give it its meaning, and what the circuit does not read (Section 1);
- block 2 (#169): the compression of one block as the circuit computes it, the reference netlist and the three gadgets, with the two facts proved in Lean (Section 2);
- block 3 (#170): the circuit checker's core, the certificate, the walk and its theorem (Section 3);
- what the proofs guarantee (Section 4);
- the test of the relation against the registered circuit, case by case, and the checker's harness (Section 5);
- what stays trusted (Section 6).
- block 6 (#173): the checker and the catalogue over P-256, and the logic of bits over P-256 (Sections 4.4 and 4.5); the relation of the version 7 signature circuit, its hypotheses and its limits (Section 7).

The relation is in `src/mdoc_relation.ads`, `src/mdoc_relation-hash.ads` and `src/mdoc_relation-hash-conditions.ads`, with the ghost compression function of `src/sha256-trace.ads`. All of it is ghost: it is never compiled into the library.

**Before reading:** the primer's account of what a circuit and a witness are ([A6](00-primer-cryptography.md#a6-circuits)), of SHA-256 and the credential ([A4](00-primer-cryptography.md#a4-hashes-and-merkle-trees), [A10](00-primer-cryptography.md#a10-signatures-cbor-and-the-mdoc)) and of the two circuits of the proof of age ([A11.2](00-primer-cryptography.md#a112-the-two-circuits-of-the-proof-of-age)); ghost code and contracts ([B3](00-primer-spark.md#b3-contracts), [B4](00-primer-spark.md#b4-ghost-code-assertion-levels-and-builds)); chapter 9 Sections 1.4, 1.6 and 6.

## The conditions and their names in the specification

The conditions for certifying the circuit are the table of [chapter 9 Section 6](09-mdoc.md#6-what-stays-trusted-and-the-limits). Each row has a kind, and the kind decides where the row goes in the specification:

- **A soundness row** is a named hypothesis, kept outside the relation. If it fails, a proof can be accepted for a statement that is false of the credential, so the circuit cannot be blamed for it and the relation cannot contain it.
- **A completeness row** is a constraint inside a clause of the relation, written as the circuit checks it. It narrows what is accepted, so it cannot make a false statement true.

The prefix of a name says what kind of thing it is:

- `H_`, a hypothesis on the issuer, the relying party or SHA-256, which neither the circuit nor this project can establish;
- `Fact_`, a fact about the circuit, proved here or later by the checker;
- `Limit_`, a known limit of the circuit, stated, not assumed.

The rows of the hash circuit:

| Row of chapter 9 Section 6 | Kind | Name in the specification | Where it is |
|---|---|---|---|
| Matching by content | Soundness | `H_Matching_By_Content` | a predicate, `Mdoc_Relation.Hash.Conditions`, executed by the harness |
| The SHA-256 padding | Soundness | `Fact_Padding` | a lemma, proved, under `H_Sha256` |
| The wrapper lengths | Soundness | `Fact_Wrapper_Lengths` | stated on paper (the row's argument); every byte read lies in the padded preimage of e or in the zero blocks |
| The types in an item | Soundness | `H_Types_In_Item` | a predicate, executed by the harness |
| The namespace | Soundness | `H_Namespace` | block 5: the parse's outputs do not record an item's namespace |
| The separators of the dates | Soundness | `Limit_Date_Separators` | stated as text, the issuer's side of the form |
| The form of now | Soundness | `H_Now_Form` | stated as text, the relying party's side of the form |
| H_Sha256 | Soundness | `H_Sha256` | stated as text |
| H_Digest_Preimage | Soundness | `H_Digest_Preimage` | stated as text |
| ES256 on P-256 only | Completeness | the constant `Prefix` | part of the decoding: the circuit builds the preimage with it |
| The COSE_Key in one form | Completeness | the clause `Device_Key` | its 33 bytes, then x, `22 58 20`, y |
| SHA-256 for the value digests | Completeness | the clause `Value_Digest` | its head `58 20` |
| Identifiers below 24 characters at version 7 | Completeness | the clause `Item` | the slot's length against the public length |
| The docType | Soundness | none in block 1 | the hash circuit reads no docType; the signature circuit's block |

The rows of the signature circuit (the issuer's digest below n and bound modulo p, x(R) and the device key's coordinates below n, e2 bound modulo p, e2 not 0 modulo n, the issuer's key) belong to its own relation, block 6. The row of the version 6 order is out of the milestone's scope.

## 1. The relation of the version 7 hash circuit

### 1.1 What a relation is, and the direction of the theorem

A circuit is a list of arithmetic checks over its inputs: the public inputs X, which the verifier knows, and the private inputs W, the witness, which only the prover knows ([A6](00-primer-cryptography.md#a6-circuits)). The verifier is convinced that some W exists for which every check holds. What that means depends entirely on what the checks are. The circuit file is the only description of them, and it is millions of gates.

The **relation** is a short statement of the same checks, readable and written in SPARK: a function `Hash_Relation (X, W)` that is true or false. The checker proves one direction, for the registered circuit: if the circuit accepts X and W, then `Hash_Relation (X, W)` holds. Block 4b proves it for four of the clauses (Section 3.9); block 5 for the others. The other direction, that every honest credential gives a witness the circuit accepts, is completeness. It stays tested (register row V6).

Two consequences for how the relation is written:

- **It must not claim more than the circuit checks.** No checker could prove such a relation. The test of Section 5 is the early warning: the relation must hold on every witness the circuit accepts.
- **It must not claim less than the guarantee drawn from it.** The same test shows that each clause fails on a witness made to violate it, so that no clause is vacuous.

The relation is a transcription of the generator of the registered circuit, not of a description of it: upstream's `lib/circuits/mdoc/mdoc_hash.h`, `assert_valid_hash_mdoc`, at longfellow-zk/longfellow-zk 0d92f80c, which regenerates the registered file byte for byte, and the three MAC checks of `mdoc_generate_circuit.cc` 166 to 169. Every clause cites its lines.

```mermaid
flowchart TB
  D8_1["D8.1 the public inputs X, 952 elements, as the verifier builds them<br/>Mdoc_Inputs.Hash_Inputs"]
  D8_2["D8.2 the witness W, 84,166 elements, as the builder makes it<br/>Mdoc_Witness.Hash_Witness"]
  D8_3["D8.3 the decodings: bytes from bits, the request, the signed message, the indices, the item<br/>Mdoc_Relation.Hash.Decode_Public, Mdoc_Relation.Hash.Decode_Private"]
  D8_4["D8.4 the clauses, one per check of the generator, over the ghost compression function<br/>Mdoc_Relation.Hash.Clause_Holds, Sha256.Trace.Compress"]
  D8_5["D8.5 the relation: Bits and every clause<br/>Mdoc_Relation.Hash.Hash_Relation"]
  D8_6["D8.6 the hypotheses, outside the relation: what makes it a statement about a credential<br/>Mdoc_Relation.Hash.Conditions.H_Matching_By_Content, Mdoc_Relation.Hash.Conditions.H_Types_In_Item"]
  D8_1 --> D8_3
  D8_2 --> D8_3
  D8_3 --> D8_4 --> D8_5
  D8_5 --> D8_6
```

*D8. The relation of the version 7 hash circuit. The inputs are decoded as the circuit reads them; the clauses are stated over the decoded parts; the relation is their conjunction. The checker of the later blocks proves that an accepting evaluation of the registered circuit implies the relation; the hypotheses are what an evaluator adds to read it as a statement about a credential. What it simplifies: `H_Sha256`, `H_Digest_Preimage` and `H_Now_Form` are stated as text, not as predicates, and the root package `Mdoc_Relation` holds no declaration of its own.*

Where it is in the code:

| Box | Units | Key subprograms | Assurance | Harnesses and vectors | Draft and records | Upstream |
|---|---|---|---|---|---|---|
| D8.1, D8.2 | [`Mdoc_Inputs`](../../src/mdoc_inputs.ads), [`Mdoc_Witness`](../../src/mdoc_witness.ads) | `Hash_Inputs`, `Hash_Witness` | chapter 9 Section 4; partitions `mdoc` and `mdoc-parse` | `mdoc_kat`, `mdoc_witness_kat`, `relation_cases` | ADR 0058, ADR 0086 | `push_input_hash`, `push_witness_hash` |
| D8.3, D8.4, D8.5 | [`Mdoc_Relation`](../../src/mdoc_relation.ads), [`Mdoc_Relation.Hash`](../../src/mdoc_relation-hash.ads), [`Sha256.Trace`](../../src/sha256-trace.ads) | `Decode_Public`, `Decode_Private`, `Clause_Holds`, `Hash_Relation`, `Compress` | Silver; the lemmas and `Compress` Gold; partition `relation` | `relation_cases` | ADR 0091 | `assert_valid_hash_mdoc` (`mdoc_hash.h` at 0d92f80c) |
| D8.6 | [`Mdoc_Relation.Hash.Conditions`](../../src/mdoc_relation-hash-conditions.ads) | `H_Matching_By_Content`, `H_Types_In_Item`, `Fact_Padding` | Silver; `Fact_Padding` Gold; partition `relation` | `relation_cases` | ADR 0091 | none: the conditions table of chapter 9 Section 6 |

### 1.2 The decoding

The relation reads the inputs as the circuit reads them, through two decodings.

`Decode_Public (X)` reads the 952 public elements, in the order of the circuit file and of `Mdoc_Inputs.Hash_Inputs` (register row R8):

- the constant one;
- the requested identifier, 32 bytes, and its value, 64 bytes;
- the two lengths the clause `Item` compares over: the identifier's entry and the value's entry;
- `now`, 20 bytes;
- the six tags and av.

`Decode_Private (W)` reads the 84,166 private elements in the order of register row R14:

- e, the digest the issuer signed, and the device key's x and y, 256 bits each;
- the signed message after its 18-byte prefix, and the number of SHA-256 blocks it takes;
- the five indices into the MSO the prover chooses;
- the issuer-signed item, 128 bytes, with its layout: three offsets, four lengths and the order of its four entries;
- the six MAC pads.

The 40 block traces and the item's two are not read by the relation: they are how the circuit computes SHA-256, and the checker will relate them to the compression function.

A byte is read from eight elements, least significant bit first, an element counting as 1 when it equals one. That reading is faithful only if every such element is 0 or 1, which is the first clause, `Bits`. The circuit asserts it of every bit input it creates, public ones included (`lib/circuits/logic/logic.h` 976 to 980), so no hypothesis is needed on the verifier's public inputs being bits.

`Lemma_Byte_At` proves that the decoding of a byte is faithful: eight elements laid out as the bits of a byte V, each One or Zero, read as V.

### 1.3 The clauses

One expression function each, over the decoded parts. "The signed message" is the 18 constant bytes of the COSE `Sig_structure` up to the payload's head, then the message of the witness.

| Clause | What it states | Generator, `mdoc_hash.h` unless named |
|---|---|---|
| `Bits` | every element the circuit takes as a bit is 0 or 1 | `logic.h` 976 to 980 |
| `Chain` | the SHA-256 compression, iterated from the initial value over the first nb blocks of the signed message, gives e | 187, 188; `flatsha256_circuit.h` 192 to 262 |
| `Zero_Tail` | every block from nb on is zero | `flatsha256_circuit.h` 267 to 278 |
| `Length` | the length read from the last 8 bytes of block nb is whole bytes, below 4,096 | 191, 299 to 312 |
| `Valid_From`, `Valid_Until` | at their index, below the length: the key, tag 0 and its text head, then 20 bytes, compared byte for byte with `now` | 202 to 216 |
| `Device_Key` | at its index: the 33 bytes of `deviceKeyInfo` up to x's head, x, `22 58 20`, y, equal to the device key | 218 to 227, 492 to 498 |
| `Value_Digests` | at its index: the key `valueDigests` | 229 to 234 |
| `Value_Digest` | at its index: `58 20` and 32 bytes equal to the SHA-256 of the item's two blocks | 258 to 275 |
| `Item` | the item is `D8 18 58`, a length byte, `A4`, then four contiguous entries: `digestID` and `random`, each with its key and a length that agrees with its CBOR head, and `elementIdentifier` and `elementValue` followed by the public identifier and value over the public lengths | 278 to 282, 392 to 476 |
| `Tags` | for e, x and y, each split in two 128-bit halves, tag = (av + pad) · half in GF(2^128) | `mac_circuit.h` 164 to 186 |

`Hash_Relation (X, W)` is `Bits` and every other clause. It names no public value outside `Decode_Public`. The constant one is a precondition, not a clause: it is the evaluator's and the verifier's convention.

The ghost function `Sha256.Trace.Compress` is the compression function of FIPS 180-4, stated over a recursive specification of its message schedule and rounds (`Compress_Spec`), and proved equal to it. `Compress_Traced`, the procedure the witness builder uses, is proved to end in the same state.

### 1.4 The clause `Item` without its arithmetic modulo 4,096

The circuit computes the item's offsets modulo 4,096, its 12-bit index, and compares the identifier's and the value's lengths modulo 256, a byte. As written, the clause would leave an evaluator to check that no choice of lengths wraps around. `Lemma_Item_No_Wrap` removes the "modulo". Its premises:

1. the clause `Item`;
2. the public lengths between 1 and 128, which the encoder gives (19 to 50 and 13 to 77);
3. the item's length at most 128 bytes.

Its conclusion: the four entries are in four different slots; the starts increase from 5, below 128; every sum is exact; and the identifier's and the value's lengths are exactly the public lengths.

The argument. Each entry starts with its key, whose first byte is not zero, and a byte at 128 or beyond reads as zero, so every entry starts inside the item, and in its own slot since the keys differ. The lengths of `digestID` and `random` are exact, at most 14 and 264. An entry in one of the first three slots ends where the next starts, below 128.

**The third premise is not given by the clauses.** The last slot ends at the length read from the item's last eight bytes, which the circuit bounds only by 4,096. Without the premise, an entry in the last slot has its public length modulo 256 and no more; the bytes past 128 read as zero, so nothing more is compared, but the statement is weaker. `H_Sha256` gives the premise: the item's two blocks are then the issuer's padded item, at most 119 bytes. The item is always two blocks: the smallest item the clause admits is 56 bytes, 72 with the 16 bytes of `random` that ISO/IEC 18013-5 requires (9.1.2.5).

`Lemma_Count_In_Range` proves another fact the circuit leaves implicit: nb is between 1 and 40 whenever the relation holds. The circuit computes the comparison nb ≤ 40 and discards it (`mdoc_hash.h` 186). A count outside gives a signed length of zero, and the clause `Value_Digests` needs an index below it.

The circuit does not need that comparison either. For a count outside 1 to 40, no selector of the mux in `assert_hash` is one, so the packed value it unpacks is 0 (`flatsha256_circuit.h` 236 to 262). The plucker then refuses it: its four polynomials give, at 0, their constant terms, and none of the four is 0 or 1, so the assertion that each output is a bit fails (`BitPlucker`, Section 2). The relation's `Signed_Digest` states a zero digest there, which no witness the circuit accepts reaches. The registered circuit, on the reference test case with only the count changed (`relation_cases`, the option `count`):

| nb | Circuit | Relation | The assertions that fail |
|---|---|---|---|
| 0 | refuses | false | 256 bit assertions of the plucker, 256 comparisons of `assert_hash` with e, 5 of `check_index`, 1,756 of `assert_zero_padding` |
| 41 | refuses | false | 256 of the plucker, 256 of `assert_hash`, 5 of `check_index` |
| 255 | refuses | false | as for 41 |

nb is eight bits the circuit asserts, so no other value is possible. The 256 failures of the plucker alone refuse every such witness, whatever its other wires hold.

### 1.5 The public interface

Every clause reads the public part through `Decode_Public`. The claim the relation makes is therefore about an X that the verifier built with `Mdoc_Inputs.Hash_Inputs`, the same code as upstream's encoder. A verifier that passed other lengths would change what is compared: an identifier's length of 18 would make the clause `Item` compare the key `elementIdentifier` alone.

That `Decode_Public` of the encoder's output is the request it encoded is **proved** at version 7 with one attribute, the case of the registered circuit (`Lemma_Decode_Public`, from the postcondition of `Mdoc_Inputs.Hash_Inputs`, which states the layout it writes): the identifier's 32 bytes and the value's 64, the two lengths, the date, the tags and av. It is also **tested** on every honest test document (Section 5).

The same holds of `now`, under `H_Now_Form`: its 20 bytes are the relying party's current time in the form `YYYY-MM-DDThh:mm:ssZ`, upper-case T and Z. The clauses compare bytes, and their reading as times holds for that form on both sides. `Limit_Date_Separators` is the same form on the issuer's side.

### 1.6 The hypotheses

The checker's theorem needs no hypothesis: an evaluation of the circuit that accepts implies `Hash_Relation`. The relation speaks of bytes at offsets the prover chose, inside the bytes the issuer signed. The circuit does not parse the MSO: it looks for fixed byte patterns at those offsets, the **matching by content**. To read the relation as a statement about a credential ("the issuer signed a credential, valid now, bound to this device key, with this attribute"), an evaluator adds the hypotheses.

| Hypothesis | Binds | What it says |
|---|---|---|
| `H_Sha256` | SHA-256 | No one can find blocks other than the issuer's padded MSO whose chain from SHA-256's initial value gives e, nor two blocks other than an item the issuer hashed whose chain gives one of its value digests. Second-preimage resistance of the iterated compression. |
| `H_Digest_Preimage` | SHA-256 and P-256 | The value digest the circuit compares is one the issuer computed. The clause `Value_Digest` takes any `58 20` and its 32 bytes in the signed message. The device key's x and y have that head, and the holder chose the key before issuance: using one as a digest needs two blocks whose chain is that coordinate, a preimage of SHA-256, or a key whose coordinate is a chosen digest and whose private key is known, a discrete logarithm on P-256. Other strings the issuer wrote are `H_Matching_By_Content`'s. |
| `H_Matching_By_Content` | Issuer | Each pattern the clauses search for occurs in the MSO only where its structure puts it: the keys of `validFrom` and `validUntil` with their tag and head, `deviceKeyInfo` with its COSE_Key, `valueDigests`, and `58 20` with the requested item's digest only at that item's entry; and no head `58 20` in the MSO's last 33 bytes, whose 32 bytes would run into the SHA-256 padding. With the relation, it makes every index of the witness the parse's offset. |
| `H_Types_In_Item` | Issuer | In the item, `digestID` is an unsigned integer and `random` a byte string: the major types of their heads, which the circuit does not read. |
| `H_Namespace` | Issuer, scheme | An identifier has one meaning in every namespace of the MSO (block 5). |
| `H_Now_Form` | Relying party | `now` is the current time in the canonical form. |

**The model the hypotheses are written over.** No proved model of the MSO's CBOR structure exists. The parse (`Mdoc_Parse`, over the table of `Cbor_Parse`) is proved safe and in bounds; what it extracts, and where, is trusted as upstream's code specifies it (register row R12). The hypotheses are predicates over the parse's outputs, the offsets of `Parsed_Mdoc` and the item's locator: those outputs are the model, by name. So the meaning of a hypothesis rests on R12. A second theorem, that the relation and the hypotheses imply a claim on the parsed MSO, would rest on it too; whether to prove one is decided at block 5.

The hypotheses that are predicates are executable: the harness of Section 5 evaluates them on every test document, and the lint for issuers of block 5 will be a program around them.

### 1.7 What the circuit does not read

The clauses note, one by one, what the circuit leaves out. Gathered here, each with what covers it:

| Not read | The clause that would read it | What covers it |
|---|---|---|
| The padding of the signed message: 16#80#, the zeros, and whether the length is the message's | `Chain`, `Length` | `H_Sha256`; `Fact_Padding` for the patterns |
| The padding of the item, and its length beyond "whole bytes below 4,096" | `Value_Digest`, `Item` | `H_Sha256`; the third premise of `Lemma_Item_No_Wrap` |
| The two bytes of the payload's length and the five of the MSO's tag-24 head, skipped | the windows into the MSO | `Fact_Wrapper_Lengths` |
| The comparison nb ≤ 40, computed and discarded | `Zero_Tail` | `Lemma_Count_In_Range`; in the circuit, the plucker of `assert_hash` refuses such a count (Section 1.4) |
| Byte 3 of the item, the length of its byte string | `Item` | `H_Sha256`: the item is then the issuer's |
| The size of the map after `valueDigests` | `Value_Digests` | nothing needed: the clause uses only the key |
| The link between the digest's index and the map of `valueDigests` | `Value_Digest` | `H_Matching_By_Content` (the issuer's own bytes) and `H_Digest_Preimage` (the device key's coordinates) |
| The namespace of the digest | `Value_Digest` | `H_Namespace` |
| `digestID`'s value against the key of its entry in `valueDigests` | `Value_Digest`, `Item` | `H_Matching_By_Content` |
| The major types of the heads of `digestID` and `random` | `Item` | `H_Types_In_Item` |
| `digestAlgorithm` | `Value_Digest` | the row "SHA-256 for the value digests" (completeness) |
| The docType | none | the docType row (the signature circuit's block) |
| The positions `attr_ei_` and `attr_ev_` at version 7 | none | nothing: the version 7 circuit does not use them |
| The constant one | none, a precondition | the evaluator's and the verifier's convention |
| The protected header and the external data | none: constants of the preimage | the row "ES256 on P-256 only" (completeness) |

### 1.8 Why the hypotheses exist: three worked examples

Three witnesses made by the harness of Section 5, the first two from the reference test case (FAMILYNAME_MUSTERMANN_MDOC_3). In each, the circuit accepts and the relation holds: they agree, as they must. Yet each proves something false of the credential, or of an item the issuer did not list. Only a hypothesis, evaluated on the same witness, says so.

**A second `validUntil`.** The MSO holds the value digests of the other items, 32 bytes each, which the issuer computed. Suppose one of them happened to read as the key of `validUntil` followed by a date in 9999; the chance is negligible, and the harness writes those bytes in to make the case. The prover sets the witness's index of `validUntil` to that place and the relying party's `now` to 2099, past the credential's real `validUntil`. The circuit accepts: every pattern it searches for is where the index says. The relation holds: it states what the circuit checks. The statement "the credential is valid in 2099" is false. `H_Matching_By_Content` is false on this witness, since the key of `validUntil` occurs twice in the MSO, and it is the hypothesis that excludes the case.

**`random` as a text string.** In the requested item, the head of `random` is changed from a byte string of 16 bytes (16#50#) to a text string of the same length (16#70#), and the item's digest recomputed. The layout is unchanged, so every key the circuit checks is where it was, and the circuit accepts. The attribute is still the one compared, so what is proved is not wrong in itself. What fails is that the item is not one a conforming issuer writes. `H_Types_In_Item` is false on this witness: the circuit does not read the major type, and the hypothesis is the condition that issuers write well-typed items.

**A digest that runs into the padding.** The signed message ends with the MSO, and SHA-256's padding follows it, starting with the byte 16#80#. Suppose the MSO ends with a byte string the issuer chose whose last 33 bytes are `58 20` and 31 bytes. The clause `Value_Digest` reads 32 bytes after `58 20`, so its last byte is the padding's 16#80#. An issuer that wants to sign an item without listing it in `valueDigests` finds, by trial, a version of the item whose digest ends with 16#80# (one try in 256 succeeds on average) and writes the first 31 bytes of that digest at the MSO's end. The harness builds the case on MT_PROD_AGE_OVER_18_MDOC_12, whose MSO ends with `expectedUpdate`, a field the circuit does not read: it varies two bytes of the item's `random` until the digest ends with 16#80#, writes `58 20` and the digest's first 31 bytes over the MSO's last 33 bytes, and points the witness's digest index there. The circuit accepts and the relation holds. This needs no preimage and no discrete logarithm, only the issuer's bytes: `H_Matching_By_Content` excludes it with its last part (no head `58 20` in the MSO's last 33 bytes) and is false on this witness. `Fact_Padding` cannot exclude it, since a digest may end with the padding's bytes; it excludes the keys only.

The last part of `H_Matching_By_Content` is a sufficient condition, not a necessary one. It also excludes an honest MSO in whose last 33 bytes the pair `58 20` happens to occur, for example inside its last value digest (about one document in 2,100 when the MSO ends with `valueDigests`; none of the 38 test documents does). That document is not attackable: the issuer chose the bytes after the pair before anyone could fit an item to them, so a matching item is a preimage of SHA-256. The meaning stated by the relation leaves it out all the same; whether a tighter condition is worth its cost is a question of the second theorem's design.

### 1.9 The witness builder and the relation

The relation says what the circuit accepts. The witness builder decides what this project's prover will try. They agree in one direction, on the requests the document holds: when the document holds the requested attribute with the requested value, in the forms the builder admits, the witness it builds satisfies the relation, tested on every positive case of Section 3. The builder is not a check of the request: it locates the item by its identifier and does not compare the value, so for a value the document does not hold (the `FAIL_` documents) it builds a witness, and the relation is false on it; the prover then finds the circuit not satisfied (`Not_Satisfied`) and makes no proof. The same holds for the two completeness rows the builder does not yet refuse, below. On the other side, the builder refuses some documents the relation admits, on purpose.

| The builder's status | The relation | Agreement |
|---|---|---|
| `Attribute_Not_Found` | no item with the identifier: no witness exists | the same; a value the item does not hold is not refused here, but by the prover's `Not_Satisfied` |
| `Attribute_Too_Long` | the item must fit two SHA-256 blocks, 119 bytes at most | the same limit |
| `Validity_Form_Unsupported` | the dates compared byte for byte; a lower-case `t` satisfies it | the builder is narrower: it closes `Limit_Date_Separators` for this project's prover |
| `Device_Key_Form_Unsupported` | the clause `Device_Key`, its exact bytes | the same |
| `Random_Form_Unsupported` | the clause `Item` does not read the type of `random` | the builder is narrower: `H_Types_In_Item` stays a hypothesis on the issuer |

Two completeness rows are refused only by the circuit today: `digestAlgorithm` other than SHA-256, and an identifier of 24 to 30 characters. For both, the builder builds a witness on which the relation is false (tested for the identifiers, Section 3). Issue #195 is to refuse both in the builder, before any work.

### 1.10 The author's review

The clauses are the generator's checks by reading. The author reviewed the six clauses that read the MSO and the item (`Valid_From`, `Valid_Until`, `Device_Key`, `Value_Digests`, `Value_Digest`, `Item`) against the generator at 0d92f80c, ISO/IEC 18013-5:2021 (first edition, September 2021) and Annex A of the EU Age Verification technical specification at commit 014dc2f (the AV profile, as chapter 9 Section 6 cites it), and the four rows the block adds to the conditions table: `H_Sha256`, `H_Digest_Preimage`, "SHA-256 for the value digests" and "identifiers below 24 characters at version 7".

The review was made on 24 November 2026, on the sources of block 1 (#168) before their commit. Its outcome: the six clauses and the four rows accepted as stated here and in chapter 9 Section 6.

## 2. The compression in the circuit: the netlist and the gadgets

The relation of Section 1 says that the chain of SHA-256 compressions over the signed message gives the signed digest (`Chain`, over `Sha256.Trace.Compress`). The circuit does not compute SHA-256 the way the library does. It holds every word of the computation as field elements and asserts, one equation at a time, that the words fit together. This section states what those equations are, in SPARK, and proves that when they all hold the words are those of FIPS 180-4's compression. It is the second piece of the milestone ([ADR 0091](../adr/0091-certified-circuits-milestone.md)): the checker of the later blocks matches the registered circuit against the statements here.

The units: [`Sha256.Trace.Netlist`](../../src/sha256-trace-netlist.ads), [`Gadgets`](../../src/gadgets.ads), [`Gadgets.Bits`](../../src/gadgets-bits.ads), [`Gadgets.Words`](../../src/gadgets-words.ads) and [`Sha256.Trace.Netlist.Gadget`](../../src/sha256-trace-netlist-gadget.ads), all in the proof partition `netlist`, and the Lean development of [`lean/`](../../lean/). None is named by a unit of the library: they are linked into the library's archive with every unit of `src/`, and no program links them unless it names them.

```mermaid
flowchart TB
  D9_1["D9.1 the reference netlist: the 560 values of one block, each one operation on earlier values<br/>Sha256.Trace.Netlist.Generate, Sha256.Trace.Netlist.Interpret, Sha256.Trace.Netlist.Holds"]
  D9_2["D9.2 G1, the plucker: four bits from one field element<br/>Gadgets.Bits.Unpack, Gadgets.Bits.Lemma_Unpack"]
  D9_3["D9.3 G3, words as powers of x: the assertion assert_eqmod<br/>Gadgets.Words.Assertion, Gadgets.Words.Lemma_Assert_Eqmod"]
  D9_4["D9.4 G4, the assertions of one block, and the theorem: they give the netlist<br/>Sha256.Trace.Netlist.Gadget.Assertions_Hold, Sha256.Trace.Netlist.Gadget.Lemma_Block"]
  D9_5["D9.5 the Lean proofs of lean/: a bit from v - v v, assert_eqmod, the order of x"]
  D9_2 --> D9_4
  D9_3 --> D9_4
  D9_4 --> D9_1
  D9_5 --> D9_2
  D9_5 --> D9_3
```

*D9. The compression of one block in the circuit. The gadget's assertions (D9.4), with the outputs of the plucker bits (D9.2) and each sum a G3 assertion (D9.3), give the values of the netlist (D9.1), whose state after the block is FIPS 180-4's. The two facts of the product of GF(2^128) come from Lean (D9.5), through bridges.*

Where it is in the code:

| Box | Units | Key subprograms | Assurance | Harnesses and vectors | Draft and records | Upstream |
|---|---|---|---|---|---|---|
| D9.1 | [`Sha256.Trace.Netlist`](../../src/sha256-trace-netlist.ads) | `Generate`, `Interpret`, `Holds`, `Lemma_Holds_Unique` | Gold; partition `netlist` | `gadgets_kat`, `relation_cases` | ADR 0091 | `flatsha256_circuit.h` 91 to 150 |
| D9.2 | [`Gadgets`](../../src/gadgets.ads), [`Gadgets.Bits`](../../src/gadgets-bits.ads) | `Value`, `Bits_Of`, `Unpack`, `Decode`, `Lemma_Output_Is_Bit`, `Lemma_Unpack`, `Interpolate` | Gold over Lean lemmas; `Interpolate` Silver; partition `netlist` | `gadgets_kat`, `relation_cases` | ADR 0091; register rows L3, V14 | `bit_plucker.h` 125 to 168 |
| D9.3 | [`Gadgets.Words`](../../src/gadgets-words.ads) | `Encode`, `Assertion`, `Lemma_Assert_Eqmod` | Gold over Lean lemmas; partition `netlist` | `gadgets_kat`, `lean_gf2_128.txt` | ADR 0091; register row L4 | `bit_adder.h` 83 to 147 |
| D9.4 | [`Sha256.Trace.Netlist.Gadget`](../../src/sha256-trace-netlist-gadget.ads) | `Assertions_Hold`, `Decoded`, `Lemma_Block` | Gold over Lean lemmas; partition `netlist` | `gadgets_kat`, `relation_cases` | ADR 0091 | `assert_transform_block` |

D9.5 is the Lean development of `lean/`: `LongfellowSpark.Model.output_is_bit` and `LongfellowSpark.Model.assert_eqmod`, the two theorems the bridges state, and `LongfellowSpark.GF128.alpha_order`, the order of x, over the declarations ported from upstream's `formal/lfzk-v2/LfzkV2/Current/GeneratorChecks.lean` at 6ef3c750 into `lean/Upstream/` (register rows L1 to L4).

### 2.1 What the circuit computes for one block

SHA-256 compresses a block of 64 bytes into a state of eight words of 32 bits (FIPS 180-4 Section 6.2.2). It extends the block's sixteen words into a schedule of 64 words, then runs 64 rounds over eight working variables a to h, each round adding words modulo 2^32 and mixing them with six bit functions: Ch, Maj, Sigma_0, Sigma_1 and the two small sigmas ([A4](00-primer-cryptography.md#a4-hashes-and-merkle-trees)). The library computes this with machine words (`Sha256`, chapter 4).

The circuit cannot add machine words: its wires are elements of GF(2^128). Upstream's generator writes the compression as a gadget, `FlatSHA256Circuit::assert_transform_block`, in three layers:

- **Bits.** Each word is 32 field elements, its bits, each 0 or 1. The bit functions are polynomials of the field that agree with them on 0 and 1: xor is the field's addition (in characteristic 2, 1 + 1 = 0), not x is 1 + x, and is the product. So Ch (x, y, z) = x y + (1 + x) z and Maj (x, y, z) = x y + (x + y) z. A rotation or a shift only chooses which wires to read.
- **Sums.** A sum of words modulo 2^32 is not a polynomial of their bits of low degree. The generator turns it into a product: G3 below.
- **The witness.** The prover supplies, per block, the schedule words 16 to 63, the e and the a after each round and the state after the block, 184 words. The circuit does not compute them; it asserts that they fit. Each sum of the compression is one assertion: a schedule word is the sum of four words, the new e of six (h, Sigma_1 (e), Ch (e, f, g), the round constant K_t, the schedule word w_t and d), the new a of seven (the five of T1, Sigma_0 (a), Maj (a, b, c)), and a word of the new state of two. The other working variables are renamings: b is the a of the round before, and so on.

The witness holds the 184 words in a packed form, 8 field elements per word (G1 below), which this project's witness builder writes (`Mdoc_Witness`, chapter 9).

### 2.2 The reference netlist

`Sha256.Trace.Netlist` writes the compression of one block in the gadget's grouping, as a list of 560 named values, each defined by one operation on earlier values: the eight words of the state before the block (H0), the sixteen words of the block, then three values per schedule word (small sigma 0, small sigma 1, the word), six per round (Sigma_1, Ch, Sigma_0, Maj, the new e, the new a) and the eight words of the new state. A value is an input, a bit function of earlier values, or a sum modulo 2^32 of up to six earlier values and a constant. `Def (I)` gives the definition of value I; `Generate` returns the list.

Two readings of the list:

- **`Interpret`** evaluates it in order, as code. It is what the tests run.
- **`Holds (V, H0, Block)`** says of 560 given words that each equals its definition over the words before it. It is the form the checker will meet: an accepting circuit gives words, not an evaluation.

The theorems, proved by GNATprove (Gold):

- `Interpret`'s values are the words FIPS 180-4 names: the schedule words, the e and the a after each round, and, as the last eight, `Compress_Spec (H0, Block)`, the state after the block. `Compress_Spec` is the specification of `Sha256.Trace` that `Compress` is proved equal to (Section 3).
- **Uniqueness** (`Lemma_Holds_Unique`): any 560 words that satisfy `Holds` are `Interpret`'s. Each definition reads only earlier values, so the words are forced one by one.

The netlist is a child of `Sha256.Trace` so that its private part sees the round functions and constants of `Sha256`, which are private there: it uses the functions the library computes with, not copies.

The executable compression of the library, `Sha256`, is tied to `Compress_Spec` by test, not by proof (register row V1): the NIST vectors, and `Compress_Traced` against `Sha256` on every block of the test documents.

### 2.3 G1: four bits from one field element

A word of the witness is 8 field elements, each carrying 4 bits. The generator's plucker reads an element e through four polynomials p_0 to p_3 of degree 15: bit k of e is p_k (e). It asserts, for each output v, that v - v v = 0. The polynomials are those with p_k (P_i) = bit k of i at the 16 points P_i of the subfield basis (`(2 i) xor 15`, as `Mdoc_Witness` packs a nibble). `Gadgets.Bits` states the model:

- `Pluck (C, K, E)`, p_K (E) as the sum of C (K, J) E^J, for any coefficients C;
- `Unpack (C, P)`, the 32 outputs of a packed word, bit 4 i + k the output k of element i;
- `Decode (C, P)`, the value of the 32 outputs. It is defined for every element, and it is the one decoding of the packed words in this project: the relation of Section 1 decodes the signed message, not the traces.

**What soundness needs.** Whatever element the witness holds, the outputs are bits: in any field, v - v v = 0 only for v = 0 and v = 1, since v (1 - v) = 0 and a field has no divisors of zero. That is `Lemma_Output_Is_Bit`, proved in Lean (Section 2.6), and `Lemma_Unpack` for a whole word. The coefficients play no part: they are a parameter of every statement, so the theorem holds for the circuit's own coefficients, whatever they are.

**What completeness needs.** That an honest witness decodes to the word it was packed from: p_k (P_i) is bit k of i. `Interpolate` computes the coefficients by Lagrange interpolation at the 16 points; that they interpolate is **tested** at the 64 pairs of point and bit (`gadgets_kat`; register row V14). The solvers do not evaluate a polynomial of degree 15 over GF(2^128) symbolically, and soundness does not rest on it.

**A fact of the coefficients.** The constant term of each of the four polynomials is neither 0 nor 1. Its consequence is the answer of Section 1.4: the element 0 decodes to no bits, so a count of blocks outside 1 to 40, for which the mux of `assert_hash` gives 0, is refused by the plucker. It is tested two ways: on `Interpolate`'s coefficients (`gadgets_kat`), and on the registered circuit, whose plucker gives on the element 0 the four constant terms, 64 times each, in the 256 failing assertions of the counts 0, 41 and 255 (`relation_cases`, the option `count`, Section 4).

### 2.4 G3: a sum of words as a product

In the multiplicative group of the field, a word of value n can be written as x^n, where x is the polynomial x, the element 2 of `GF2_128`. Then adding words is multiplying their elements: x^a x^b = x^(a + b). The generator builds x^n from the bits b_i of the word without computing n:

  x^n = the product over i of (1 + b_i (x^(2^i) + 1)),

since each factor is x^(2^i) when the bit is 1 and 1 when it is 0 (`as_field_element`; `Gadgets.Words.Encode`). The constants x^(2^i) are x squared i times.

The assertion `assert_eqmod (a, b, k)` says that b, the product of the elements of k words, is x^(value of a) up to a whole number of turns of 2^32: it asserts that the product over i < k of (b - x^(i 2^32) x^a) is zero. A product in a field is zero only when one factor is, so the assertion holds when b = x^(a + i 2^32) for some i < k. The sum of k words of 32 bits is below k 2^32, so this says exactly that the sum, modulo 2^32, is a, provided that the powers x^m for m below k 2^32 are all different, that is, x^m is not 1 for 0 < m < k 2^32. The generator assumes it (`bit_adder.h` 97, "assume that X is a root of unity of order large enough"); the largest k it uses is 7.

`Gadgets.Words.Lemma_Assert_Eqmod` states it for 1 to 7 words whose bits are 0 or 1 and a word a whose bits are 0 or 1: the assertion is zero exactly when the sum of the words modulo 2^32 is the value of a. It is the Lean theorem `LongfellowSpark.Model.assert_eqmod`, with the order of x, below, as its foundation.

### 2.5 The order of x, from first principles

The **order** of an element g of a finite group is the smallest m > 0 with g^m = 1. The nonzero elements of GF(2^128) form a group of 2^128 - 1 elements under multiplication, so every element's order divides 2^128 - 1 (Lagrange's theorem). G3 needs the order of x to be at least 7 2^32. The specification says more: x generates the group, so its order is 2^128 - 1 (draft-irtf-cfrg-longfellow-00, Section 2.2.2).

How to check it. If the order of x were a proper divisor d of 2^128 - 1, then d would divide (2^128 - 1) / q for some prime q of 2^128 - 1, and x^((2^128 - 1) / q) would be 1. So x has order 2^128 - 1 exactly when x^(2^128 - 1) = 1 and x^((2^128 - 1) / q) is not 1 for each prime q. The primes are nine:

  2^128 - 1 = 3 · 5 · 17 · 257 · 641 · 65537 · 274177 · 6700417 · 67280421310721.

The check is ten exponentiations in the field, about 1,700 products, and nine proofs of primality.

How Lean checks it. `lean/LongfellowSpark/GF128.lean` defines the field's product on numbers below 2^128 (the carry-less product of the two polynomials, then reduction by x^128 = x^7 + x^2 + x + 1) and the power by square-and-multiply. Each of the ten facts is proved by `decide +kernel`: Lean's kernel, the small trusted core that checks every proof, evaluates the computation itself and confirms the answer. No compiled code is trusted (`native_decide` is not used). The whole check takes about ten seconds of kernel time. The primality of the nine and the step from "the ten facts" to "the order is 2^128 - 1" in any field of 2^128 elements are upstream's (`orderFactors_prime` and `primitive_order_of_check`, ported with their provenance into `lean/Upstream/`). After the pin, upstream proves the same fact for the same field in its own development, also by `decide +kernel` and without `native_decide`: `ConcreteGF128.polynomialX_order` in `formal/lfzk-v2/LfzkV2/Current/ConcreteGF128.lean`, added by its pull request 232 (fde2947a). The file then proves that its model of numbers is the field Mathlib builds, `AdjoinRoot` of the polynomial over GF(2): an injective map that respects the sum and the product, from which the polynomial is irreducible and the quotient a field (`isField_R`), and x has order 2^128 - 1 there (`alpha_order`).

### 2.6 How a Lean lemma enters a SPARK proof

GNATprove cannot use a Lean theorem directly. A theorem enters through a **bridge**: a ghost procedure whose contract states it, with a null body outside SPARK (`SPARK_Mode => Off`). GNATprove proves the callers using the contract and does not look at the body, so the contract is taken as given, as for `Same` (register row T6). There is no `pragma Assume`: the statement is in the declaration, named, with the name of the Lean theorem.

A bridge is an assumption by construction. Three things check it:

- **the Lean proof**, run with its axioms checked in the step `lean` of `make check`: each cited theorem depends only on Lean's three standard axioms (`lean/scripts/Axioms.lean`);
- **a reading**, kept short: the Lean theorems are stated over a model of the field in the same bit-level terms as `GF2_128` (an element is a number below 2^128, the sum is xor, the product the carry-less product reduced), and every hypothesis of the theorem is a precondition of the bridge. The tables of the [correspondence page](lean-correspondence.md#this-projects-own-lean-proofs) give the reading, one row per definition. The step from the model to Mathlib's field is Lean's own;
- **tests**: the vectors of the Lean model (`tests/vectors/lean_gf2_128.txt`) agree with `GF2_128.Mul`, and `gadgets_kat` evaluates each bridged statement, premise and conclusion, on random and adversarial inputs.

The two bridges are `Gadgets.Bits.Lemma_Output_Is_Bit` and `Gadgets.Words.Lemma_Assert_Eqmod` (register rows L3 and L4). A lint of `make check` lists every body of `src/` outside SPARK and fails on one without a register row (`scripts/check-spark-off.py`).

A unit proved with a bridge is **Gold over Lean lemmas** ([glossary](glossary.md#gold-over-lean-lemmas)): GNATprove proves its contracts given the named lemmas, each proved in Lean and bridged by reading.

### 2.7 G4: the assertions of one block give the compression

`Sha256.Trace.Netlist.Gadget` writes the assertions of one block as the generator lists them (`flatsha256_circuit.h` 101 to 149), over words of bits: the bit forms of the six functions, and one G3 assertion per sum, with the words in the generator's order. The model takes each product of elements in a row, one factor at a time. The generator computes T1 first and multiplies it in, which is the same element by the laws of the product; relating the two groupings is the checker's.

**The theorem** (`Lemma_Block`, Gold over Lean lemmas). Suppose that the words of the state before the block and of the block are given as bits, that every word of the witness is bits, and that every assertion of the block holds. Then the words the witness decodes to satisfy every definition of the netlist (`Holds`), so by uniqueness they are `Interpret`'s, and the state after the block is `Compress_Spec (H0, Block)`.

The proof, value by value:

- the bit forms over bits give the bits of the word functions: each bit of Sigma_1, Ch or Maj is a sum or product of three bits, and the sum and the product of 0 and 1 in the field are their xor and their and;
- each sum is the G3 bridge with its k, which gives the definition of the value modulo 2^32;
- the inputs decode to themselves.

The outputs of the packed words are bits by G1; the theorem takes "every word of the witness is bits" as its hypothesis, so that the checker can chain the two.

### 2.8 The Lean step of the gate

`lean/` is a Lake project: Lean 4.31.0 (`lean-toolchain`), Mathlib v4.31.0 at rev fabf563a (`lake-manifest.json`), two libraries (`Upstream`, the ported declarations, and `LongfellowSpark`, this project's, built with warnings as errors). The step `lean` of `make check` fetches Mathlib's compiled files from its cache, builds the project, checks the axioms of the cited theorems, replays every declaration of the environment in the kernel with `leanchecker --fresh` (Mathlib's cached files included), and checks that the committed vectors are the model's output. It runs on the proving machine, where `lean/.lake` is kept between runs, and on GitHub Actions as the job `lean`, a check of the gate of its own. At a release, `make lean-source` builds the same proofs in a copy of `lean/` with Mathlib built from source, without its cache. `scripts/remote-check.sh` keeps a digest of the Lean proofs' inputs apart from that of the SPARK proof: the tree of `lean/`, the committed vectors the step compares with the model's output, and the text of the step. A change to any of them runs the step `lean` again, and only it: GNATprove reads nothing there, so the SPARK proof of the ancestor is reused. A change to the SPARK proof's inputs runs that proof and reuses the Lean proofs the same way ([ADR 0088](../adr/0088-proof-inputs-and-the-reuse-of-a-proof.md)).

Mathlib's cached files are compiled elsewhere, and importing them does not check them. `leanchecker`, shipped with the pinned toolchain, replays every declaration in the kernel, those of the cached files included: about 5 minutes on the proving machine. Before it was relied on, it was tested once on a module compiled with the kernel's check skipped, holding a theorem `False` whose proof is the number zero: the build accepts it and `#print axioms` reports no axiom, and `leanchecker` refuses it. It does not show that the cached files are what Mathlib's source gives. The source build at each release does not use them (`make lean-source`): it compiles the imported Mathlib modules from source and checks the proofs over those, without comparing them with the cache. Register row L2 says what each of the three ways shows.

To reproduce:

```
cd lean && lake exe cache get && lake build && lake env lean scripts/Axioms.lean
cd lean && lake env leanchecker --fresh LongfellowSpark
```

## 3. The circuit checker

Block 3 (#170) adds the core of the checker: the certificate and its reader, the walk over a circuit, and the theorem of the walk. The record is [ADR 0093](../adr/0093-the-checker-model.md). The checker is generic over the field, as the protocol code is (chapter 3), and instantiated for GF(2^128), the hash circuit's field. Its instances over P-256, for the signature circuit, are in Section 4.4.

The question the checker answers is the one this chapter's relations need: what does a circuit file compute? A proof the verifier accepts says that the prover holds wires on which the circuit's outputs are zero (chapter 3), but the file itself is a list of terms, millions of them, written by upstream's generator. The checker reads that list and states, for every wire, a polynomial identity that holds whenever the evaluation succeeds. These identities are the circuit's facts. The later blocks match them against the gadgets of Section 2 and the clauses of Section 1.

The units: [`Circuit_Certificates`](../../src/circuit_certificates.ads), [`Circuit_Checker`](../../src/circuit_checker.ads), [`Circuit_Check`](../../src/circuit_check.ads) and [`Local_Check`](../../src/local_check.ads), with their instances over GF(2^128). Block 4b (#222) adds the catalogue's check (Sections 3.6 to 3.10): [`Catalogue_Polynomials`](../../src/catalogue_polynomials.ads), [`Catalogue_Unfolding`](../../src/catalogue_unfolding.ads), [`Catalogue_Forms`](../../src/catalogue_forms.ads), [`Catalogue_Values`](../../src/catalogue_values.ads), [`Catalogue_Engine`](../../src/catalogue_engine.ads), [`Catalogue_Hash`](../../src/catalogue_hash.ads) and its child units.

```mermaid
flowchart TB
  D10_1["D10.1 the certificate as data, read from bytes<br/>Circuit_Certificates.Read"]
  D10_2["D10.2 the checker on two files: the identifiers compared, then the walk<br/>Circuit_Check.Check"]
  D10_3["D10.3 the walk: each pair's slot found, each wire's kind<br/>Circuit_Checker.Walk"]
  D10_4["D10.4 the theorem: every fact holds at the home wires' values<br/>Circuit_Checker.Lemma_Accepts"]
  D10_5["D10.5 the coefficients of a layer and the meanings of its wires<br/>Circuit_Checker.Layer_Coefficients, Circuit_Checker.Next_Layer"]
  D10_6["D10.6 a product of two linear forms checked against a wire's terms<br/>Local_Check.Check_Product, Local_Check.Lemma_Product"]
  D10_7["D10.7 the command-line program: two files, the verdict, the digests<br/>Longfellow_Check_Circuit"]
  D10_8["D10.8 polynomials in normal form, and one substitution of a variable by its form<br/>Catalogue_Polynomials.Substitute_Once"]
  D10_9["D10.9 a claim unfolded to zero within the limits, and its value zero where the forms hold<br/>Catalogue_Unfolding.Unfold, Catalogue_Unfolding.Lemma_Closed"]
  D10_10["D10.10 the forms of the declared variables, from the walk's slots<br/>Catalogue_Forms.Build, Catalogue_Forms.Lemma_Forms_Hold"]
  D10_11["D10.11 the values of the templates: small polynomials and their arithmetic<br/>Catalogue_Values.Mul, Catalogue_Values.Add"]
  D10_12["D10.12 the engine: the binding points and the required assertions, each claim unfolded<br/>Catalogue_Engine.Point, Catalogue_Engine.Times, Catalogue_Engine.Assert0"]
  D10_13["D10.13 the templates, the required set of the four clauses, and the check of the hash circuit<br/>Catalogue_Hash.Templates, Catalogue_Hash.Run, Catalogue_Hash.Check, Catalogue_Hash.Check_Files"]
  D10_14["D10.14 the clauses from the records, and the theorem<br/>Catalogue_Hash.Blocks.Lemma_Transform_Block, Catalogue_Hash.Chain.Lemma_Assert_Hash, Catalogue_Hash.Steps, Catalogue_Hash.Tail.Lemma_Zero_Padding, Catalogue_Hash.Theorem.Lemma_Hash_Circuit"]
  D10_7 --> D10_2
  D10_1 --> D10_2
  D10_2 --> D10_3
  D10_3 --> D10_4
  D10_4 --> D10_5
  D10_8 --> D10_9
  D10_10 --> D10_9
  D10_4 --> D10_10
  D10_11 --> D10_12
  D10_9 --> D10_12
  D10_12 --> D10_13
  D10_7 --> D10_13
  D10_13 --> D10_14
  D10_4 --> D10_14
```

*D10. The circuit checker. The program (D10.7) reads two files and calls the driver (D10.2), which reads the certificate (D10.1) and the circuit, and walks (D10.3); the walk accepts exactly when the model `Accepts` holds, and the theorem (D10.4) gives the facts under `Accepts`, with the coefficients D10.5 computes. D10.6 stands apart: the walk does not need it, and a gadget lemma that asks for a factoring of a wire's polynomial can. D10.8 to D10.14 are the catalogue (Sections 3.6 to 3.10): the forms of the declared variables, built from the walk and holding where its facts hold (D10.10), the unfolding of a claim by them (D10.8, D10.9), the engine that runs the templates on values (D10.11, D10.12), the check of the hash circuit (D10.13), and the lemmas of the clauses with the theorem (D10.14), which use the walk's theorem (D10.4).*

Where it is in the code:

| Box | Units | Key subprograms | Assurance | Harnesses and vectors | Draft and records | Upstream |
|---|---|---|---|---|---|---|
| D10.1 | [`Circuit_Certificates`](../../src/circuit_certificates.ads) | `Read`, `Spans_Ok` | Silver; partition `checker` | `checker_kat`, `checker.txt` | ADR 0093, ADR 0094 | none: the certificate is this project's |
| D10.2 | [`Circuit_Check`](../../src/circuit_check.ads) | `Check` | Silver; partition `checker` | `checker_kat`, `checker_census` | ADR 0093 | none |
| D10.3 | [`Circuit_Checker`](../../src/circuit_checker.ads) | `Walk`, `Accepts`, `Lemma_Slots` | Gold against `Accepts`, Silver on its statuses; partition `checker` | `checker_kat`, `checker_census` | ADR 0093, ADR 0094, ADR 0091 | `eval_quad`, the layer's sum |
| D10.4 | [`Circuit_Checker`](../../src/circuit_checker.ads) | `Lemma_Accepts`, `Facts_Hold`, `Homes_Hold` | Gold; partition `checker` | none: a theorem | ADR 0093 | none |
| D10.5 | [`Circuit_Checker`](../../src/circuit_checker.ads) | `Layer_Coefficients`, `Next_Layer` | Gold against the model; partition `checker` | `checker_kat`, `checker_census`, `scripts/census.py` | ADR 0093 | none |
| D10.6 | [`Local_Check`](../../src/local_check.ads) | `Check_Product`, `Lemma_Product` | Gold; partition `local-check` | `checker_kat` | ADR 0091 | none |
| D10.7 | [`Longfellow_Check_Circuit`](../../cli/src/longfellow_check_circuit.adb) | the main program | outside the proofs (register row C2) | the `cli` step on the registered hash circuit and two mutations | ADR 0094 | none |
| D10.8 | [`Catalogue_Polynomials`](../../src/catalogue_polynomials.ads) | `Substitute_Once` | Gold against `Sub_M`; partition `catalogue` | through the check: `catalogue_kat`, the `cli` step | ADR 0095 | none |
| D10.9 | [`Catalogue_Unfolding`](../../src/catalogue_unfolding.ads) | `Unfold`, `Closes`, `Lemma_Closed` | Gold against `Unfold_M`; partition `catalogue` | `catalogue_kat` (the limits), the `cli` step | ADR 0095 | none |
| D10.10 | [`Catalogue_Forms`](../../src/catalogue_forms.ads) | `Build`, `Lemma_Forms_Hold` | Gold; partition `catalogue` | through the check: `catalogue_kat`, the `cli` step | ADR 0095 | none |
| D10.11 | [`Catalogue_Values`](../../src/catalogue_values.ads) | `Add`, `Scale`, `Mul`, `Is_Short` | Silver; partition `catalogue` | through the check: `catalogue_kat`, the `cli` step | ADR 0095 | none |
| D10.12 | [`Catalogue_Engine`](../../src/catalogue_engine.ads) | `Point`, `Times`, `Assert0` | Silver; partition `catalogue` | `catalogue_kat` (one case per status) | ADR 0095 | none |
| D10.13 | [`Catalogue_Hash`](../../src/catalogue_hash.ads), [`Catalogue_Hash.Templates`](../../src/catalogue_hash-templates.ads) | `Run`, `Check`, `Check_Files`, `Lemma_Hash_Bits`; the templates that read no shape | Silver on the run; `Check`'s postcondition proved (Gold); the lemmas at V Gold, over Lean lemmas where they use G1 (row L3); partition `catalogue` | the `cli` step: the registered pair accepted, four hostile cases refused (Section 5.4) | ADR 0095 | `logic.h`, `bit_adder.h`, `bit_plucker.h`, `polynomial.h`, `flatsha256_circuit.h`, `mdoc_hash.h` at 0d92f80c |
| D10.14 | [`Catalogue_Hash.Blocks`](../../src/catalogue_hash-blocks.ads), [`Catalogue_Hash.Chain`](../../src/catalogue_hash-chain.ads), [`Catalogue_Hash.Steps`](../../src/catalogue_hash-steps.ads), [`Catalogue_Hash.Tail`](../../src/catalogue_hash-tail.ads), [`Catalogue_Hash.Theorem`](../../src/catalogue_hash-theorem.ads) | `Lemma_Transform_Block`, `Lemma_Assert_Hash`, `Lemma_Zero_Padding`, `Lemma_Extract_Vind`, `Lemma_Hash_Circuit` | Gold over Lean lemmas (rows L3, L4); partition `catalogue-clauses` | none: lemmas; their premises shown satisfiable by the `cli` step and `relation_cases` (Section 3.9) | ADR 0095 | `flatsha256_circuit.h`, `mdoc_hash.h` at 0d92f80c |
| D10.15 | [`Catalogue_Sig`](../../src/catalogue_sig.ads), [`Catalogue_Sig.Templates`](../../src/catalogue_sig-templates.ads), [`Catalogue_Sig.Lt_Cells`](../../src/catalogue_sig-lt_cells.ads), [`Catalogue_Sig.Par_Cells`](../../src/catalogue_sig-par_cells.ads), [`Catalogue_Sig.Pluck_Cells`](../../src/catalogue_sig-pluck_cells.ads), [`Catalogue_Sig.Compare`](../../src/catalogue_sig-compare.ads) | `Lemma_Xor_At`, `Lemma_Lt_At`, `Lemma_Par_At`, `Lemma_Pluck_At`; the templates `Lxor`, `Vlt`, `Parity`, `Pluck` | the lemmas Gold, Silver on the templates; partition `catalogue-sig` (Section 4.5) | `sig_templates_kat`, `sig_templates.txt` (Section 5.5) | ADR 0100 | `logic.h`, `bit_plucker.h`, `polynomial.h` at 0d92f80c |

### 3.1 What the checker computes

**A layer of a circuit** (chapter 3) computes each of its output wires as a sum of terms k · w(h1) · w(h0): a constant times the product of two wires of the layer below. The last layer reads the inputs. Input wire 0 is the constant one, so a term with h0 = 0 is linear, k · w(h1), and a term with h1 = h0 = 0 is the constant k. A term with k = 0 is an assertion: the evaluation fails unless w(h1) · w(h0) is zero.

**The meaning of a wire** is a polynomial over named variables that the wire's value equals. The checker walks the layers from the inputs:
- input wire i is variable i, with variable 0 the constant one;
- for each term k · w(h1) · w(h0) with k ≠ 0, the meanings of h1 and h0 are multiplied out into pairs of entries, and each pair adds k times its two coefficients to the slot of its monomial, a product of at most two variables;
- at the end of the layer, each wire's slots, in the order their monomials first appeared, are its polynomial Q.

**The kind of a wire** decides its meaning, by a rule that looks at the monomials only:
- **linear:** every slot has degree at most 1, and the slots name at most `Max_Form` variables besides the constant (3 on GF(2^128)). Its meaning is Q itself;
- **declared:** otherwise. The wire becomes a new variable, numbered in the order of the walk, its meaning is that variable, and its fact is d = Q.

So every meaning is short, at most four entries, and the expansion of a term has at most 16 pairs. A wire whose degree-2 contributions cancel keeps their slots with the coefficient zero and is declared: the rule does not compare field elements.

**The facts** are of three kinds:
- each assertion: the product of the meanings of h1 and h0 is zero;
- each declared wire: its variable equals its polynomial Q;
- each output of layer 0: its meaning is zero.

**Where Ch and Maj are.** A reader of Section 2 will look for SHA-256's functions Ch and Maj among the facts, and will not find them as wires. In the hash circuit no wire computes them: Ch, Maj and the Sigmas are GF(2)-linear combinations of plucked bits (Section 2.3), and they enter the circuit as the bits b_i of the factors 1 + b_i (x^(2^i) + 1) of `as_field_element` (Section 2.4). The wires of the compression that are neither linear nor a product of two forms, 85,856 of them, all have one shape: two linear terms plus two squares of packed elements, which is how the plucker's bits enter.

### 3.2 The certificate

The walk needs, for every pair, the slot of its monomial among the slots the wire already has. It finds it by a search of those slots (ADR 0094). The certificate gives what the search cannot know in advance, the room each wire takes in the pool of the layer:
- for each layer, the number of its wires;
- for each wire, the number of its slots.

The catalogue's bindings come after the counts, in a section of their own (version 3 of the format, ADR 0095, now version 4, ADR 0099): for each binding point of the required set a declared variable or none, and for each required assertion the circuit's term that realises it, or one of its outputs. The walk reads none of it; the catalogue's check does, and a wrong binding makes it refuse.

It carries no coefficient, no meaning, no kind and no fact: those are computed from the circuit. A wrong count makes the walk refuse; it cannot make a false fact, because a fact is what the circuit's own terms collect.

The certificate also carries the identifier of the circuit it was made for. The checker's driver, `Circuit_Check`, compares it with the circuit's and refuses a mismatch (`Wrong_Circuit`): a guard against passing the wrong file, no part of the theorem. The link between certificate and circuit that the statement rests on is the structure the walk checks and the digests of register row T9.

The bytes are in `src/circuit_certificates.ads`: the magic `LFCK`, version 4, the identifier, then each layer in the order of the walk with its counts, then the section of bindings, all integers in ULEB128 as in the circuit file, the bindings as differences from the previous one. `Circuit_Certificates.Read` refuses any other bytes with a status of its own. Version 2, the counts without the section, is refused with `Old_Version`, so a certificate without bindings is never taken for one with an empty section. Version 3 is refused the same way: its layout is version 4's, but its numbers cannot name an output, and its section does not hold the item's blocks.

**Why there is no hint.** ADR 0093 had the certificate name each pair's slot as well, to spare the search. On the registered hash circuit, all but 32 of the 7,666,061 pairs open a new slot. That certificate was 14.4 MB, and the search it spared costs 1.5 comparisons per pair. ADR 0094 withdrew the hint.

### 3.3 The walk and what it accepts

`Circuit_Checker.Walk` goes over the layers from the last to layer 0. For each pair it searches the wire's used slots for the pair's monomial:
- found, the pair adds to that slot;
- not found, the pair opens the next slot, which must be below the wire's count (otherwise `Count_Exceeded`).

At the end of each layer, every slot the certificate counts is reached (otherwise `Empty_Slot`). So a wire's slots are the distinct monomials of its expansion in the order they first appear: one normal form, and the counts are exactly the circuit's.

The limits are those of ADR 0093, measured on the registered pair: the terms of one wire (`Too_Many_Terms`), the slots of one wire (`Too_Many_Slots`), the slots of one layer (`Pool_Full`), the declared variables (`Too_Many_Vars`). A certificate whose layers or wires are not the circuit's is refused with `Cert_Mismatch`.

`Accepts (P, K)` is the model of all of this: a ghost function of the packed circuit P and the certificate K, defined by recursive functions over the position of the walk in a layer. Whether a wire already has a monomial (`Present`) and at which slot (`Index_Of`) are two of them, and a lemma, `Lemma_Slots`, states what the search relies on: a monomial the wire has is at a used slot, and a used slot's monomial is one the wire has, at that slot. The model depends on the circuit's terms and on the variables and monomials of the meanings, never on a coefficient. The walk's postcondition is that it accepts exactly when the model does: `(St = Accepted) = Accepts (P, K)`.

### 3.4 The theorem

`Lemma_Accepts` is the theorem of the walk. Its hypotheses:
- `Accepts (P, K)`;
- wires that satisfy the circuit, given as segments: every layer holds, every assertion is zero and the outputs are zero, as `Packed_Eval.Eval_Circuit` (chapter 3) gives them when it returns OK;
- input wire 0 equal to one.

Its conclusion: there are values V of the declared variables, each the value of its home wire in that evaluation (`Homes_Hold`), at which every fact holds (`Facts_Hold`).

The proof goes layer by layer from the inputs, each step a lemma of its own:
1. **One term:** the pairs of its expansion, valued at V and summed in the walk's order, are k · meaning (h1) · meaning (h0).
2. **One pair:** adding it to its slot raises the value of the wire's slots by the pair's value.
3. **One layer:** the evaluation's sum of a wire, `Acc_Ref` of chapter 3, is the value of its slots at the end of the layer.
4. **The meanings and the facts of one layer:** a linear wire's meaning is its slots, so its value is its meaning; a declared wire's variable holds its value, which is its slots'; each assertion's product is zero.
5. **V and the layers in turn:** V is built from the home wires, each layer's variables above those of the layers before it, and the layers are taken from the last to layer 0.

The proof does not depend on the circuit's size: it is an induction, not a computation. The equalities of field elements are stated with `Same`, the logical equality of the field (register row T6), which lets the provers substitute one element for another; the ring laws come from the field's signature (chapter 3).

**What is a hypothesis and what is proved.** The theorem is conditional on a satisfying evaluation of the circuit. The verifier does not compute one: the prover does, with `Packed_Eval.Eval_Circuit`, and the verifier checks a proof of it. That a verifier which accepts a proof implies a satisfying evaluation exists is the soundness of the protocol, register row S1, trusted and outside this theorem. Nothing about the gadgets enters here: the facts are what the circuit's terms collect, whatever the generator meant.

### 3.5 The coefficients

`Accepts` is structural; the coefficients of the facts are ghost. They are given by a model of the coefficients, a function of the circuit and the certificate, and `Lemma_Accepts` states the facts with them. Two executable procedures compute them:
- **`Layer_Coefficients`:** the slots of one layer, their monomials and the coefficients they collect, from the certificate's counts, each pair placed by the walk's search. It checks nothing, and is proved to give the model's values, `Same` to them, for any certificate whose counts fit: the used count of a wire is kept up to its count, and a pair whose slot falls at or beyond it changes no slot of the pool, in the program as in the model.
- **`Next_Layer`:** the meanings of the layer's wires from its slots, and the kinds, proved to be the model's.

They serve the comparison with `scripts/census.py`, a test, and the checks of the later blocks, which compare a wire's coefficient with the constant its gadget expects.

**What acceptance says and does not say.** That the walk accepts a circuit says that every wire's expansion has the slots the certificate gives, distinct and all reached, and that the variables fit. With `Lemma_Accepts`, every fact holds at the values of the evaluation, with the coefficients the circuit's own constants produce. It says nothing about what those coefficients are. A circuit whose constants were changed is still accepted, with other facts (the harness shows it, Section 5.2); that a wire's coefficient is its gadget's constant is the catalogue's check (Section 3.6).

### 3.6 The catalogue: what the coefficients must be

Block 4b (#222) adds the catalogue's check, the step after the walk. The record is [ADR 0095](../adr/0095-the-catalogue.md).

The walk says that every fact of the circuit holds at the values of an evaluation that is OK, with the coefficients the circuit's own constants produce. It does not say that those coefficients are the right ones: a circuit with a changed constant is still accepted, with other facts (Section 5.2). The catalogue says it. It checks that the registered hash circuit makes the assertions that four clauses of the relation need, `Bits`, `Chain`, `Zero_Tail` and `Length` (Section 1.3), and proves that they then hold.

The idea, in three parts:
- **The templates.** Upstream's gadget functions, written again in SPARK as they are written in upstream's code at 0d92f80c: `assert_is_bit`, the plucker, `as_field_element`, `BitAdder::add`, `assert_eqmod`, the bit operations, Ch and Maj, the rotations, the comparisons, `assert_hash`, `assert_zero_padding`, `find_len`, `extract_vind`. ADR 0095 lists each beside the lines of upstream's source it follows. A template computes over polynomials in the circuit's variables, not over field elements.

  The templates that read no shape (Logic, BitAdder and the plucker's powers and bits) are in a unit of their own, `Catalogue_Hash.Templates`, so that each has one source for every unit that needs it. It is a generic package: `Run` instantiates it on its own engine (`package Gd is new Catalogue_Hash.Templates (E)`), and calls them as `Gd.Land`, `Gd.Vbit` and so on. Each instance keeps the record of its last instance of each template as its own ghost state. The proof is per instance: the templates are proved where they are instantiated, and block 5's unit proves them again in its own instance. The templates that write the shape, the compression's, are still local to `Run`.
- **The required set.** The instances of the templates the four clauses need, each with its ports: an input at its place in block 1's layout (Section 1.2), or the output of an earlier instance. `Catalogue_Hash.Run` calls them in that order. Nothing in it comes from the circuit file or the certificate. For the four clauses it makes 269,092 required assertions; with the item's two blocks (below), 281,236.
- **The check.** Each template's polynomial is compared with the circuit's own facts, exactly, by unfolding (Section 3.8). If every comparison closes, the run returns `Accepted`.

An acceptance proves the clauses for every evaluation of that circuit that is OK: that is the theorem of Section 3.9.

**The item's two blocks (block 5, [ADR 0099](../adr/0099-the-rest-of-the-hash-circuit.md)).** The circuit hashes two things with SHA-256: the signed message, in up to 40 blocks, and the disclosed item, in 2 blocks, whose digest the MSO must list (the clause `Value_Digest`, Section 1.3). The item's blocks are the same compression as the message's, so `Catalogue_Hash` checks them in the same loops, numbered 40 and 41; block 40 starts from SHA-256's initial state, as block 0 does. The rest of `Value_Digest`, and the other clauses, are the work of a second unit in the last step of block 5. The cost is in the theorem's premise: it now asks for a shape valid on all 42 blocks, so a certificate of the four clauses alone no longer satisfies it. What an accepted check gives is not reduced, since `Run` builds all 42 blocks. `Run` also hands out the bits of the message's length (`Lb`), which the second unit reads.

**The outputs as assertions.** A circuit's output is a wire of its last layer that the verifier requires to be zero. The compiler moves some of the circuit's assertions there (upstream's `compiler.h` 427 to 436): an assertion "a times b is zero" becomes the output wire "a times b", required zero. Two assertions the clause `Item` needs are outputs of the registered circuit. So the table of assertions holds the outputs too, after the terms: output G is numbered as the count of terms plus one plus G, its first meaning is the output wire's and its second the constant one. The walk proves that every output is zero where the facts hold (`Outputs_Zero`), so an output's entry closes like an assertion term's. In this step no required assertion is an output yet; the tests of Section 5.4 exercise them.

### 3.7 The binding points and the certificate's section

The generator does not lay out a gadget one wire per step. It inlines bits into products, absorbs a product into the gate that reads it, and shares factors between comparisons. So a template does not meet the circuit's wires one to one. It meets them modulo the definitions of the declared variables: a declared variable w of the walk (Section 3.3) is the value of its form, a sum of the circuit's terms, at every evaluation that is OK (`Declared_Hold`).

**A binding point** is a place where the template's value may be replaced by a variable of the circuit:
- after each product the template writes;
- before an operand of a product, when the operand is not a short linear form.

The certificate's section (Section 3.2, version 4 of the format) gives, for each binding point in the order of the run, a declared variable or none, and for each required assertion the circuit's assertion term that realises it:
- **a variable w:** the step's claim is that w equals the template's value there. The value the later steps read is then w;
- **none:** the value stays the template's polynomial and is carried into the steps that read it. This is the rule for a product the circuit absorbs: the two `land` of Ch and Maj, the square v · v of a bit assertion, a third of the products of `BitAdder::add`. The circuit has no variable for 626,952 such products.

The section is written by `scripts/bindings.py`, which finds each binding by evaluating the template and the circuit at the values of a test document. Nothing in it is trusted. A wrong binding, or a missing one, can only make a claim fail to close, so the check refuses; it cannot make it accept.

**Where the engine decides at run time.** Whether a place is a point depends on the bindings before it: a constant operand is a scaling, with no point; an operand that an earlier point bound is short and needs none; a value that is zero reads no term. So the position of an instance's points in the run is data of the run, not a function of the layout. The witness of Section 3.9 records it per instance.

### 3.8 The unfolding, with an example

A claim is a difference that must be zero where the facts hold:
- **at a bound point,** the variable w minus the template's value there;
- **at a required assertion,** the required polynomial P minus c times A, the product of the circuit's assertion term. The check computes c, a constant other than zero; for any c, P - c A zero and A zero give P zero, so a wrong c can only make the check refuse.

The claim is a polynomial in normal form: a sorted list of monomials with coefficients other than zero. It is zero exactly when the list is empty. The check repeats one step: **substitute the highest declared variable of the difference by its form**, every occurrence of it together. Each substitution keeps the value wherever the forms hold, so the difference keeps its value. When the list is empty, the claim closes: it was zero at every evaluation that is OK. The order is a fixed rule, the highest variable first, not a hint from the certificate; it terminates, since a variable's form reads only lower variables.

**An example, Ch of one round** (`logic.h` 286 to 290 at 0d92f80c): `lor_exclusive (land (x, y), land (lnot (x), z))`, here on the bits e, f, g of the round's working variables. In the field of the hash circuit, GF(2^128), `lnot (e)` is 1 + e, `land` is the product and `lor_exclusive` the sum. The template runs:
1. `land (e, f)`: a product, so a binding point. The circuit absorbs it: the binding is none, and the value is the polynomial e f.
2. `lnot (e)`: 1 + e, a short linear form, no point.
3. `land (1 + e, g)`: a product, a binding point, absorbed again: the value is g + e g.
4. `lor_exclusive`: the sum, e f + g + e g, carried.

No binding was made inside Ch: its polynomial, of degree 2, is carried. The round's sum reads Ch's bit through `as_field_element`, whose factor for bit i is x^(2^i) v + (1 - v) with v the bit (`bit_adder.h` 107 to 113), and the factors are multiplied. With v the polynomial of Ch, the factor is not a short linear form, so it is a binding point as an operand of that product. Where the certificate gives a variable w of the circuit at such a point, the claim is w minus a polynomial that contains Ch's, e f + g + e g.

The unfolding substitutes w by its form, a sum of the circuit's terms in lower variables; then the highest variable left by its form; and so on. When the bits e, f, g and the products the generator made of them are reached on both sides, the difference cancels to the empty list, and the claim closes. The two `land` of Ch are checked inside this claim, where the circuit's own gate holds them, though the circuit never had a wire for either.

**The limits.** The unfolding refuses when a claim grows past a bound (ADR 0095, the table of limits), with a status of its own: `Claim_Too_Large` (15,300 monomials after a substitution, 2^15 terms during one), `Claim_Too_Deep` (18 variables in a monomial), `Too_Many_Substitutions` (20 for one claim), and `Claim_Mismatch` when the difference is not zero and no declared variable is left. Each bound is the maximum measured on the registered circuit over the required set, as ADR 0091 asks: a later generator that exceeds one is refused, not accepted silently. The maxima are the measurement of `scripts/bindings.py`, which unfolds every claim by the same rule as the check. The Ada check does not count them: its acceptance of the registered pair confirms only the upper bound, that no claim goes past a limit. Every limit is a refusal, so none can make a false acceptance.

**The plucker's constant terms.** `Check` also compares the constant term of each of the four plucking polynomials with 0 and with 1, and refuses with `Bad_Plucker` if one is either. The proof of `Chain` uses that fact (Section 3.9).

### 3.9 The witness and the theorem

**What the check keeps.** As it runs, `Check` writes into ghost state, at the level `Proof_Only` and so never compiled:
- `Catalogue_Engine.Run`: at each binding point the template's expression and the variable bound, at each required assertion its polynomial, the entry named and c, each with the values its claim was built of;
- `Catalogue_Hash.Shape`: for each required instance, indexed as in the layout (block, round, bit), a record of what the engine did there, its points copied in.

**What an acceptance gives.** `Check`'s postcondition: if it returns `Accepted`, then `Witness_Valid (P, K, Cx, CE.Run, Shape)`, a predicate with no quantifier over the values:
- `Forms_Of`: the forms and the assertion table are those `Catalogue_Forms.Build` computes from the circuit and the walk's certificate;
- `Points_Valid` and `Asserts_Valid`: every binding and every term of the section was read, and every claim closes under the forms;
- `Run_Shape`: each instance's record is its template's arithmetic over its ports, each port fixed by the layout or by a named earlier instance. It is organised as the templates are, one part per function of upstream's code;
- `Plucker_Ok`: the four constant terms are not 0 or 1.

It is an implication, not an equality: a refusal is not proved justified. Soundness needs only this direction.

**The theorem,** `Catalogue_Hash.Theorem.Lemma_Hash_Circuit`:

```ada
procedure Lemma_Hash_Circuit
  (P  : PC.Packed_Circuit; K : CC.Certificate; Cx : CE.Context;
   Wt : CE.Witness; Sh : Shape_State;
   X, W : SA.Element_Array; Wr : SA.Seg_Array;
   V  : out SA.Element_Array)
with
  Pre  => PC.Valid (P) and then SA.Well_Formed (PC.Expand (P))
          and then CK.Accepts (P, K) and then CE.Context_Ok (Cx)
          and then Witness_Valid (P, K, Cx, Wt, Sh)
          and then Evaluated_Ok (P, X, W, Wr)
          and then V'First = 0 and then V'Length = Max_Vars,
  Post => MH.Shape_Ok (X, W) and then MH.Bits (X, W)
          and then MH.Chain (MH.Decode_Private (W))
          and then MH.Zero_Tail (MH.Decode_Private (W))
          and then MH.Length (MH.Decode_Private (W));
```

In words: for the circuit and certificate the walk accepts, a valid witness, and inputs X (public) and W (private) on which the circuit's evaluation is OK, the four clauses of block 1's relation hold on X and on the decoding of W. `MH` is `Mdoc_Relation.Hash`, the relation of Section 1; the conclusion uses its clauses, not statements local to the catalogue.

**Where each premise comes from.** The program `longfellow_check_circuit` runs `Check_Files`, which reads the circuit, reads the certificate, walks, builds the forms and calls `Check`. Every call has its precondition proved, and each premise is a postcondition of one of them:

| Premise | From |
|---|---|
| `Valid`, `Well_Formed` | the circuit reader, `Read_Packed`, when it returns `Ok` |
| `Accepts` | the walk: `(St = Accepted) = Accepts (P, K)` |
| `Context_Ok`, and `Forms_Of` inside `Witness_Valid` | `Catalogue_Forms.Build`, when it returns `Built` |
| `Witness_Valid` | `Check`, when it returns `Accepted`: `Wt` is `CE.Run` and `Sh` is `Shape` |
| `Evaluated_Ok` | none here: the evaluation the prover makes, and the verifier checks a proof of (register row S1) |

So the theorem has one premise that nothing in this project proves, `Evaluated_Ok`: that the circuit's evaluation on X and W is OK. On the prover's side, `Packed_Eval.Eval_Circuit` gives exactly `Evaluated_Ok` when it returns OK; on the verifier's side, that an accepted proof comes with such an evaluation is the soundness of the protocol, row S1, as for the walk's theorem (Section 3.4). The fact that `Check` returned `Accepted` on the registered pair is a fact of a run, row T9 (below).

**The premises are satisfiable.** Two checks of `make check` show it on the registered circuit with honest inputs, so the theorem is not vacuous. The step `cli` requires `longfellow_check_circuit` to accept the registered pair: the program exits 0 only when the walk accepts and the catalogue returns `Accepted`. `relation_cases` (Section 5) evaluates the registered circuit with `Eval_Circuit` on the honest inputs of every test document and requires OK, which is `Evaluated_Ok`; it also requires the relation to hold on them. Both requirements fail a run only since 26 December 2026 (Section 5, #291).

**The proof.** The theorem's body:
1. `Circuit_Checker.Lemma_Accepts` (block 3) gives values V of the declared variables at which every fact holds, V tied to the inputs; `Catalogue_Forms.Lemma_Forms_Hold` gives the forms at V.
2. `Lemma_Witness_At` gives, at V, each bound point's equality and each required assertion's zero, by `Catalogue_Unfolding.Lemma_Closed` at each claim.
3. One lemma per clause reads the records of `Run_Shape` at V and turns them into block 2's statements, then into the clause:
   - `Lemma_Hash_Bits`: every `assert_is_bit` makes its input a bit, by G1 (Section 2.3, `Lemma_Output_Is_Bit`), so `Bits`;
   - `Chain.Lemma_Assert_Hash`: each block's records give G4's premises (`Blocks.Lemma_Transform_Block`), so the state after each block is FIPS 180-4's compression of the one before (Section 2.7, through G3); the selection by `veq` makes e the state after block nb. When nb is outside 1 to 40, the selected value is 0, and the plucker gives at 0 its constant terms, which `Plucker_Ok` says are not bits, while `Bits` says e's are: so nb is in range, and `Chain` holds;
   - `Tail.Lemma_Zero_Padding`: every byte from block nb on is zero, `Zero_Tail`;
   - `Tail.Lemma_Extract_Vind`: the length's bits from block nb, with the low 3 and high 49 zero, `Length`.

Each lemma is proved once, as an induction over the layout, not computed on the circuit: the proof does not depend on the circuit's size.

### 3.10 What an evaluator need not trust

The templates, the required set and the bindings are means of the proof, not premises of the theorem:
- **A template that misstated upstream's function,** or a required set too small, makes the check refuse the registered circuit or `Lemma_Hash_Circuit` fail to prove. Neither can make a false statement about the circuit: the conclusion is the relation of Section 1, and the premises are the circuit, the certificate, the inputs and the evaluation.
- **`Run_Shape`** is no premise to trust either: if it misstated a gadget, the theorem would not prove.
- **The bindings** can only make the check refuse.
- **Fidelity to upstream's source** is a matter of reading, and bears on whether the check accepts, not on what an acceptance means.

What is left for the four clauses, by the rows of the [trusted base](trusted-base.md):
- **T9, the run:** `Check` returned `Accepted` on the registered pair, by `longfellow_check_circuit` in the release build, in the step `cli` of every gate. The digests of both files are printed with the verdict;
- **R4 and T8,** as for the walk: upstream's reader defines the format, and the contracts at `Proof_Only` are not compiled;
- **L1 to L4:** the proof reaches G1 (row L3) and G3 (row L4), the Lean bridges of Section 2.6;
- **T6:** `Same` is the equality of the field;
- **S1:** the evaluation that is OK;
- **T1 to T3 and T7,** under every proof and run of the project.

The plucker's constant terms are not on the list: `Check` compares them at each run.

## 4. What the proofs guarantee

The specification is proved in the partition `relation`: `Mdoc_Relation`, `Mdoc_Relation.Hash`, `Mdoc_Relation.Hash.Conditions` and `Sha256.Trace`. For every input that meets the preconditions, GNATprove proves:

- **Silver for the whole specification:** no run-time error in the decoding, the clauses and the predicates, for any X and W of the right lengths; every recursive function terminates.
- **`Sha256.Trace`:** `Compress` equals `Compress_Spec`, the recursive specification of FIPS 180-4's schedule and rounds; `Compress_Traced` ends in the state `Compress` gives (Gold).
- **The lemmas** (Gold): `Lemma_Byte_At` (Section 1.2), `Lemma_Decode_Public` (Section 1.5), `Lemma_Count_In_Range` and `Lemma_Item_No_Wrap` (Section 1.4), and `Fact_Padding`: when the preimage from the message's end on is SHA-256's padding, a pattern of the clauses (the four keys and the key of y in the device key) can match only inside the message. The digest's `58 20` and 32 bytes are not among them: a digest may hold any byte, the padding's included, so a window that starts in the MSO and runs into the padding can match. `H_Matching_By_Content` excludes it on the issuer's side (Section 1.8, the third example).
- **`Counts_Agree`:** the shape the relation reads is the count of `Mdoc_Inputs` and `Mdoc_Witness`.

What the proofs of this partition do not say: that the clauses are the generator's (four of them are proved by the catalogue, Section 4.3; the others by reading, Section 1.10); that the hypotheses hold (they are hypotheses). `Lemma_Decode_Public` proves that `Decode_Public` inverts the encoder at version 7 with one attribute (Section 1.5).

The verification conditions of the partition, from a run on the proving machine:

- **sources** the final sources of #222, which added `Lemma_Decode_Public` and the layout of the public inputs to `Mdoc_Relation.Hash`;
- **toolchain** GNATprove 16.1.0 with gnat_native 16.1.0 (Alire); the prover configuration of `package Prove` in the project file, CVC5, Z3 and Alt-Ergo with `--steps=600000` and `--timeout=120` ([ADR 0020](../adr/0020-prover-configuration-step-budget.md)), unchanged by the block;
- **command** `make check` (the gate, which proves every partition), then `python3 -I scripts/vc-count.py mdoc_relation mdoc_relation-hash mdoc_relation-hash-conditions sha256-trace`; `make prove-partition PARTITION=relation`, then `python3 -I scripts/vc-count.py --partition relation`, proves the partition alone and gives the same table;
- **run** the gate of the pull request of #222, 13 and 14 December 2026, on the proving machine, from scratch: proved, not reused from an earlier proof.

How to read the table: [B6.4](00-primer-spark.md#b64-reading-the-summary-table).

| Check | `Mdoc_Relation` | `Mdoc_Relation.Hash` | `Mdoc_Relation.Hash.Conditions` | `Sha256.Trace` | Discharged by |
|---|---|---|---|---|---|
| Data dependencies (`Global`) | 0 | 61 | 15 | 10 | flow analysis |
| Initialisation | 0 | 0 | 0 | 24 | flow analysis |
| Termination | 0 | 56 | 11 | 8 | flow analysis |
| Range checks | 0 | 29 | 31 | 23 | provers |
| Division checks (`/`, `mod`) | 0 | 15 | 15 | 1 | provers |
| Overflow checks | 0 | 72 | 14 | 29 | provers |
| Index checks | 0 | 54 | 13 | 31 | provers |
| Length checks | 0 | 0 | 0 | 3 | provers |
| Preconditions of the calls | 0 | 86 | 32 | 27 | provers |
| Assertions | 0 | 57 | 11 | 13 | provers |
| Loop invariants (base case and preservation) | 0 | 8 | 0 | 26 | provers |
| Postconditions | 0 | 6 | 4 | 3 | provers |
| Variants of the recursive functions | 0 | 1 | 0 | 5 | provers |
| **Total** | **0** | **445** | **146** | **203** | all proved: none justified, none unproved, no `pragma Assume` |

In all, 794 checks, 609 discharged by the provers; the highest step count of a successful proof in the whole run is 507,250, within the budget. `Mdoc_Relation` is the parent package, ghost, with no check. The flow analysis prints no warning for the partition.

### 4.1 The netlist and the gadgets

The partition `netlist` holds `Sha256.Trace.Netlist`, `Sha256.Trace.Netlist.Gadget`, `Gadgets`, `Gadgets.Bits` and `Gadgets.Words` (Section 2). For every input that meets the preconditions, GNATprove proves:

- **Silver** for all five: no run-time error, every recursive function terminates;
- **`Sha256.Trace.Netlist`** (Gold): `Interpret` gives the words FIPS 180-4 names and `Compress_Spec` as its last eight; `Lemma_Holds_Unique`;
- **`Gadgets`** (Gold): the value of a word and its bits are inverse; the laws of the equality of elements and of the product the other proofs use;
- **`Gadgets.Bits`, `Gadgets.Words` and `Sha256.Trace.Netlist.Gadget`** (Gold over Lean lemmas): `Lemma_Unpack` and `Lemma_Block`, given the two bridges, whose contracts GNATprove takes as given (Section 2.6). `Interpolate` is Silver.

The verification conditions, from a run on the proving machine on 25 November 2026, the block's final sources, with the same toolchain and prover configuration as above; command `make prove-partition PARTITION=netlist`, then `python3 -I scripts/vc-count.py --partition netlist`:

| Check | `Sha256.Trace.Netlist` | `Sha256.Trace.Netlist.Gadget` | `Gadgets` | `Gadgets.Bits` | `Gadgets.Words` | Discharged by |
|---|---|---|---|---|---|---|
| Data dependencies (`Global`) | 11 | 27 | 5 | 1 | 0 | flow analysis |
| Initialisation | 0 | 0 | 0 | 1 | 0 | flow analysis |
| Termination | 20 | 26 | 7 | 9 | 11 | flow analysis |
| Range checks | 58 | 54 | 3 | 5 | 8 | provers |
| Division checks (`/`, `mod`) | 17 | 62 | 0 | 4 | 0 | provers |
| Overflow checks | 9 | 8 | 0 | 0 | 0 | provers |
| Index checks | 17 | 27 | 2 | 3 | 4 | provers |
| Preconditions of the calls | 48 | 55 | 0 | 1 | 0 | provers |
| Assertions | 47 | 120 | 8 | 0 | 0 | provers |
| Loop invariants (base case and preservation) | 12 | 28 | 10 | 2 | 0 | provers |
| Postconditions | 10 | 27 | 7 | 1 | 0 | provers |
| Variants of the recursive functions | 1 | 0 | 1 | 2 | 6 | provers |
| **Total** | **250** | **434** | **43** | **29** | **29** | all proved: none justified, none unproved, no `pragma Assume` |

In all, 785 checks, 667 discharged by the provers; the highest step count of a successful proof is 106,731, within the budget. The two bridges are not checks: their bodies are outside SPARK, and their contracts are assumed (register rows L3 and L4).

### 4.2 The circuit checker

The partition `checker` holds `Circuit_Certificates`, the instance `Circuit_Checker_GF2_128` of `Circuit_Checker` and the instance `Circuit_Check_GF2_128` of `Circuit_Check` (Section 3). For every circuit and certificate that meet the preconditions, GNATprove proves:

- **Silver** for all three: no run-time error on any bytes and any circuit the reader accepts, every recursive function terminates, every allocation freed;
- **`Walk`** (Gold): it accepts exactly when the model does, `(St = Accepted) = Accepts (P, K)`;
- **`Lemma_Accepts`** (Gold): when `Accepts` holds and the wires satisfy the circuit, with input wire 0 equal to one, the values of the home wires satisfy every fact;
- **`Layer_Coefficients` and `Next_Layer`** (Gold): a layer's slots, coefficients and meanings are the model's;
- **`Circuit_Certificates.Read`:** when it returns `Ok`, the spans of the certificate tile its arrays from the first entry to the last (`Spans_Ok`).

The partition `local-check` holds the instance `Local_Check_GF2_128` of `Local_Check`: its lemma, Gold, 281 checks, all proved.

The verification conditions of the partition `checker`, from a run on the proving machine on 28 November 2026, the final sources of #171, with the same toolchain and prover configuration as above; command `make prove-partition PARTITION=checker`, then `python3 -I scripts/vc-count.py --partition checker`:

| Check | `Circuit_Certificates` | `Circuit_Checker_GF2_128` | `Circuit_Check_GF2_128` | Discharged by |
|---|---|---|---|---|
| Data dependencies (`Global`) | 7 | 72 | 1 | flow analysis |
| Initialisation | 22 | 48 | 7 | flow analysis |
| Termination | 1 | 73 | 0 | flow analysis |
| Range checks | 17 | 220 | 0 | provers |
| Division checks (`/`, `mod`) | 0 | 10 | 0 | provers |
| Overflow checks | 13 | 325 | 0 | provers |
| Index checks | 21 | 416 | 0 | provers |
| Length checks | 3 | 3 | 0 | provers |
| Discriminant checks | 2 | 0 | 0 | provers |
| Null dereferences | 2 | 170 | 4 | provers |
| Type predicates | 0 | 14 | 0 | provers |
| Preconditions of the calls | 10 | 1,532 | 4 | provers |
| Assertions | 0 | 167 | 0 | provers |
| Loop invariants (base case and preservation) | 8 | 154 | 0 | provers |
| Postconditions | 6 | 80 | 1 | provers |
| Variants of the recursive functions | 0 | 38 | 0 | provers |
| Memory leaks (an allocation freed) | 2 | 21 | 4 | provers |
| **Total** | **114** | **3,343** | **21** | all proved: none justified, none unproved, no `pragma Assume` |

In all, 3,478 checks, 3,247 discharged by the provers. The flow analysis prints 15 warnings, none about a check: statements that free memory and have no effect after the return (the lesson of `Circuit_Reader`, [verification approach](verification-approach.md#lessons-of-the-proofs)), an output of a deallocation not used after it, and initial values overwritten before they are read; #221 diagnoses each.

### 4.3 The catalogue

The partition `catalogue` holds the instances over GF(2^128) of `Catalogue_Polynomials`, `Catalogue_Unfolding`, `Catalogue_Forms`, `Catalogue_Values` and `Catalogue_Engine`, and `Catalogue_Hash`. The partition `catalogue-clauses` holds the child units of `Catalogue_Hash`: `Blocks`, `Chain`, `Steps`, `Tail` and `Theorem`. They are two partitions because the generation of `Catalogue_Hash`'s proof is long and serial; the lemmas of the clauses are generated and proved apart from it, in parallel. For every circuit, certificate and input that meet the preconditions, GNATprove proves:

- **Silver** for every unit: no run-time error on any circuit the walk accepts and any certificate the reader accepts, every recursive function terminates, every allocation freed;
- **`Substitute_Once` and `Unfold`** (Gold): one substitution and the unfolding compute their models, and a claim that closes has the value zero where the forms hold (`Lemma_Closed`);
- **`Build` and `Lemma_Forms_Hold`** (Gold): the forms are the walk's slots, and they hold at the walk's values;
- **`Check`** (Gold on its postcondition): an acceptance gives `Witness_Valid` (Section 3.9);
- **the lemmas at V and of the clauses** (Gold, over Lean lemmas where they use G1 or G3, rows L3 and L4): each template's record gives, at values where the facts hold, block 2's statement; each clause follows from the records;
- **`Lemma_Hash_Circuit`** (Gold over Lean lemmas): the theorem of Section 3.9.

The verification conditions of the two partitions, from the gate of the pull request of #261 on the proving machine, 19 December 2026, the final sources of the move of the templates (Section 3.6), with the same toolchain and prover configuration as above, from scratch; command `make check`, then `python3 -I scripts/vc-count.py` with the units of each partition (`make prove-partition PARTITION=catalogue`, then `python3 -I scripts/vc-count.py --partition catalogue`, proves one partition alone and gives the same table). The partition `catalogue`:

| Check | `Catalogue_Polynomials` | `Catalogue_Unfolding` | `Catalogue_Forms` | `Catalogue_Values` | `Catalogue_Engine` | `Catalogue_Hash` | Discharged by |
|---|---|---|---|---|---|---|---|
| Data dependencies (`Global`) | 61 | 30 | 32 | 58 | 32 | 273 | flow analysis |
| Initialisation | 7 | 9 | 17 | 11 | 36 | 138 | flow analysis |
| Non-aliasing | 0 | 0 | 0 | 0 | 9 | 12 | flow analysis |
| Termination | 27 | 11 | 10 | 33 | 24 | 172 | flow analysis |
| Range checks | 59 | 55 | 47 | 71 | 12 | 392 | provers |
| Division checks (`/`, `mod`) | 0 | 0 | 0 | 0 | 1 | 75 | provers |
| Overflow checks | 19 | 33 | 163 | 8 | 7 | 239 | provers |
| Index checks | 117 | 35 | 154 | 96 | 75 | 434 | provers |
| Length checks | 0 | 0 | 0 | 0 | 0 | 6 | provers |
| Null dereferences | 0 | 0 | 72 | 0 | 87 | 203 | provers |
| Type predicates | 0 | 0 | 0 | 0 | 0 | 2 | provers |
| Preconditions of the calls | 367 | 277 | 329 | 271 | 170 | 1,892 | provers |
| Assertions | 13 | 5 | 23 | 27 | 15 | 308 | provers |
| Loop invariants (base case and preservation) | 56 | 28 | 54 | 32 | 14 | 276 | provers |
| Loop variants | 0 | 0 | 0 | 0 | 1 | 0 | provers |
| Postconditions | 41 | 21 | 21 | 30 | 21 | 192 | provers |
| Variants of the recursive functions | 9 | 7 | 1 | 15 | 3 | 60 | provers |
| Memory leaks (an allocation freed) | 0 | 0 | 28 | 0 | 1 | 16 | provers |
| **Total** | **776** | **511** | **951** | **652** | **508** | **4,690** | all proved: none justified, none unproved, no `pragma Assume` |

The first five columns are the instances over GF(2^128) (`Catalogue_Polynomials_GF2_128` and so on). In all, 8,088 checks, 7,086 discharged by the provers. The flow analysis prints 64 warnings, none about a check: 57 in `Catalogue_Hash`, outputs of calls not read after them (the last rows of the templates at the end of a run, the frees), initial values overwritten before they are read, statements with no effect and one variable not used; 4 in `Catalogue_Values` and 3 in `Catalogue_Engine`, statements with no effect.

The partition `catalogue-clauses`:

| Check | `Catalogue_Hash.Blocks` | `.Chain` | `.Steps` | `.Tail` | `.Theorem` | Discharged by |
|---|---|---|---|---|---|---|
| Data dependencies (`Global`) | 46 | 29 | 51 | 15 | 2 | flow analysis |
| Initialisation | 14 | 0 | 0 | 0 | 2 | flow analysis |
| Termination | 13 | 5 | 20 | 2 | 0 | flow analysis |
| Range checks | 30 | 34 | 20 | 14 | 1 | provers |
| Division checks (`/`, `mod`) | 4 | 44 | 0 | 12 | 0 | provers |
| Overflow checks | 5 | 76 | 0 | 5 | 1 | provers |
| Index checks | 32 | 69 | 35 | 11 | 20 | provers |
| Length checks | 0 | 0 | 0 | 0 | 1 | provers |
| Null dereferences | 0 | 0 | 0 | 0 | 16 | provers |
| Preconditions of the calls | 429 | 285 | 186 | 133 | 29 | provers |
| Assertions | 80 | 88 | 3 | 18 | 18 | provers |
| Loop invariants (base case and preservation) | 32 | 30 | 36 | 18 | 2 | provers |
| Postconditions | 36 | 26 | 31 | 13 | 2 | provers |
| Variants of the recursive functions | 6 | 0 | 0 | 0 | 0 | provers |
| **Total** | **727** | **686** | **382** | **241** | **94** | all proved: none justified, none unproved, no `pragma Assume` |

In all, 2,130 checks, 1,931 discharged by the provers. The flow analysis prints 3 warnings in `Theorem`'s body, none about a check: a postcondition conjunct of a local lemma that does not name its output, and an initial value overwritten before it is read.

**Which prover proves what.** In the end of `Catalogue_Hash.Run`, where the context of the proof is largest, only CVC5 proves anything: Z3 runs out of memory and Alt-Ergo out of time on every goal. Four checks took more than 100 seconds of CVC5's processor time in the block's runs, where a prover is stopped at 241 ([B9.5 of the primer](00-primer-spark.md#b95-a-slower-machine)): two in `Run` (the precondition of `Transform` and an invariant of the loop over the bits of the message) and two in `Lemma_Add_Node_Cells`. Their proofs were split into smaller steps (procedures of their own for the bytes of the message and for the records of the state before each block, and lemmas for the cells of a node), each proved in a smaller context; after the split, no check of `Run` takes more than 65 seconds. The checks above 70 seconds that remained in the partition were split at the move of the templates (#261); in that change's gate the slowest check of the two partitions took 56 seconds. Two loops of `Tail.Lemma_Find_Len`, whose invariants only Alt-Ergo proved, one of them among the slowest, were split the same way. They rest on CVC5, so they are the first to watch at a change of toolchain.

**A cut after the loop of the blocks.** A prover proves one check at a time, from everything it knows at that point of the program: the precondition, the facts of every statement before, the invariants of the loops it has left. At the end of `Run` that is a great deal, and each check there paid for it, the simplest included: every check after the loop of the blocks took 40 to 44 seconds proved alone, already before block 5. Block 5 adds one line right after that loop, `pragma Assert_And_Cut`, the first in the repository. It is an assertion like the others, proved from everything before it. What it adds is that past it the provers forget everything else: they know only what it states and what the types say. What it states is what the end of the run needs, and nothing more: the engine and the context are still sound (`Ok`), the witness still holds (`Wit`), the two allocations are still there, and every word of every block is recorded (`Chain_Kept`). Forgetting cannot make a false check pass. If the cut left out a fact a later check needs, that check would fail and the proof would say so. So it is not an assumption, and it changes no contract. With it, no check after the loop takes more than 17 seconds proved alone.

### 4.4 The checker and the catalogue over P-256

The signature circuit computes in the base field of P-256, so block 6 (#173) checks it with the same generic units as the hash circuit, instantiated over that field. The first step adds the seven instances, in a partition of their own, `p256-instances`:
- `Local_Check_P256`;
- `Circuit_Checker_P256`;
- `Catalogue_Polynomials_P256`;
- `Catalogue_Unfolding_P256`;
- `Catalogue_Forms_P256`;
- `Catalogue_Values_P256`;
- `Catalogue_Engine_P256`.

Their limits are the table of [ADR 0100](../adr/0100-the-signature-circuit.md). The layers and the forms are smaller than over GF(2^128). The values can be much longer, up to 1,027 terms: that is for the nine large values of the signature circuit, the reconstructions of the scalars, the end of the curve's loop, and the sums of the MAC.

**Why some generic proofs had to be shortened.** A generic is proved once per instance. In an instance, the provers see the actual field's operations, with their contracts. Over P-256 these contracts are much heavier than over GF(2^128):
- an element is four 64-bit limbs, with a predicate that it is below p;
- `Add`, `Sub`, `Neg` and `Mul` each state an equation between big integers modulo p.

A goal that builds twenty field terms therefore carries twenty such facts. Over P-256, three lemmas of the generic bodies were not proved within the project's step limit, which does not depend on the machine:
- `Lemma_Row`, in the checker's theorem (`circuit_checker-lemma_accepts.adb`): one row of a term's coefficients, by induction;
- `Lemma_RowF`, in `Catalogue_Values` (`catalogue_values.adb`), of the same shape;
- `Lemma_Asserts_Of`, in `Catalogue_Forms` (`catalogue_forms.adb`): the facts of one layer, taken from those of every layer.

**What changed.** Only the bodies changed: no contract, no generic parameter, no prover setting. Each fix gives the provers smaller steps:
- `Lemma_Row` states its postcondition at the end of each branch, from the facts of that branch.
- `Lemma_RowF` closes its last step in a small lemma, `Lemma_RowF_Step`. Its precondition holds only the four equalities that step uses.
- `Lemma_Asserts_Of` and its twin `Lemma_Outputs_Of` now first take the one layer's facts from the quantifier over every layer, with the layer's definition hidden. A small lemma then opens that definition, in a context without the quantifier. `Lemma_Accepted_Layer`, which had the same shape, gets the same treatment: over P-256 it was proved, but at 77 % of the step limit.

**The GF(2^128) instances, proved again with the new bodies.** Each changed lemma was proved alone, on the dedicated server, before and after:

| Lemma | Before | After |
| --- | --- | --- |
| `Lemma_Row` | 6.3 s, at most 13,915 steps | 4.8 s, at most 71,606 steps |
| `Lemma_RowF` | 0.6 s, at most 361 steps | 0.8 s, at most 223 steps |
| `Lemma_Accepted_Layer` | 1.9 s, at most 6,649 steps | 0.8 s, at most 282 steps |
| `Lemma_Asserts_Of` | 18.8 s, at most 425,680 steps | 0.2 s, at most 38 steps |
| `Lemma_Outputs_Of` | 5.1 s, at most 22,811 steps | 0.1 s, at most 2 steps |

The times are those of the fastest prover on each check. `Lemma_Row`'s most steps are now Alt-Ergo's where they were CVC5's: the provers count steps differently. `Lemma_RowF` gains 0.2 seconds and loses steps.

The verification conditions of the partition `p256-instances`, from a run on the dedicated server on 28 December 2026, with the same toolchain and prover configuration as above; command `make prove-partition PARTITION=p256-instances`:

| Check | `Local_Check_P256` | `Circuit_Checker_P256` | `Catalogue_Polynomials_P256` | `Catalogue_Unfolding_P256` | `Catalogue_Forms_P256` | `Catalogue_Values_P256` | `Catalogue_Engine_P256` | Discharged by |
|---|---|---|---|---|---|---|---|---|
| Data dependencies (`Global`) | 30 | 73 | 61 | 30 | 37 | 59 | 32 | flow analysis |
| Initialisation | 0 | 48 | 7 | 9 | 18 | 11 | 36 | flow analysis |
| Non-aliasing | 0 | 0 | 0 | 0 | 0 | 0 | 9 | flow analysis |
| Termination | 11 | 73 | 27 | 11 | 11 | 33 | 24 | flow analysis |
| Range checks | 41 | 223 | 59 | 55 | 53 | 76 | 12 | provers |
| Division checks (`/`, `mod`) | 0 | 10 | 0 | 0 | 0 | 0 | 1 | provers |
| Overflow checks | 0 | 327 | 19 | 33 | 183 | 8 | 7 | provers |
| Index checks | 82 | 414 | 117 | 35 | 159 | 96 | 75 | provers |
| Length checks | 0 | 3 | 0 | 0 | 0 | 0 | 0 | provers |
| Null dereferences | 0 | 170 | 0 | 0 | 75 | 0 | 87 | provers |
| Type predicates | 182 | 297 | 173 | 0 | 14 | 251 | 36 | provers |
| Preconditions of the calls | 71 | 1,559 | 367 | 277 | 391 | 284 | 170 | provers |
| Assertions | 8 | 172 | 13 | 5 | 27 | 30 | 15 | provers |
| Loop invariants (base case and preservation) | 2 | 154 | 56 | 28 | 58 | 32 | 14 | provers |
| Loop variants | 0 | 0 | 0 | 0 | 0 | 0 | 1 | provers |
| Postconditions | 20 | 82 | 41 | 21 | 25 | 31 | 21 | provers |
| Variants of the recursive functions | 16 | 38 | 9 | 7 | 1 | 15 | 3 | provers |
| Memory leaks (an allocation freed) | 0 | 21 | 0 | 0 | 31 | 0 | 1 | provers |
| **Total** | **463** | **3,664** | **949** | **511** | **1,083** | **926** | **544** | all proved: none justified, none unproved, no `pragma Assume` |

In all, 8,140 checks, 7,490 discharged by the provers. The flow analysis prints 12 warnings, none about a check. They are of the kinds Section 4.2 lists: initial values overwritten before they are read, and statements that have no effect after the return. The largest step counts are 270,832 in `Catalogue_Forms_P256` and 263,635 in `Circuit_Checker_P256`, 45 % and 44 % of the limit. The partition took 23.5 minutes on the server.

What the proofs guarantee for each instance is what Sections 4.2 and 4.3 state for the generic, over P-256. The instances have no user yet: the templates of the signature circuit and the driver that runs the check on it come with the next steps of block 6.

### 4.5 The bits over P-256

The signature circuit computes in the base field of P-256, a prime field. Its logic of bits is upstream's `logic.h`, `bit_plucker.h` and `polynomial.h`, at 0d92f80c. The partition `catalogue-sig` holds the templates of that logic, in the unit `Catalogue_Sig` and its children. Like the hash circuit's templates (Section 3.6), each template runs the gadget's operations on the engine in the order of upstream's code, and keeps a record of what the engine did.

**A bit in a prime field.** A bit is a field element that is 0 or 1:
- not x is 1 − x, with no gate;
- x and y is the product x · y;
- x xor y cannot be x + y, as it is over GF(2^128), because 1 + 1 is 2 here, not 0. Upstream's `lxor_aux` (`logic.h` 1071 to 1081) maps each bit to 1 − 2x, which is 1 or −1. It multiplies the two, which multiplies the signs, and maps back by 1/2 − (1/2)p. The constants −2, 1/2 and −1/2 are field elements. `P256_Field` proves that 2 is 1 + 1 and that 1/2 + 1/2 = 1 (`Lemma_P2`, `Lemma_Half`).

**The templates:**
- the operations above, and lor_exclusive, which is x + y and is used only when x and y are never both 1;
- the assertions assert1 (x is 1), assert_eq (x − y is 0), assert_eq_bit (x xor y is 0) and assert_is_bit (x − x · x is 0);
- `lt_reduce` and `vlt` (`logic.h` 698 to 707 and 1182 to 1197): A below B, on up to 256 bits, compared by halves;
- parity (`logic.h` 1200 to 1211): the xor of a vector of bits, by halves;
- the plucker of two bits (`bit_plucker.h` 140 to 152): two bits from one packed field element E. It computes x², x³ and, for each bit, a polynomial of degree 3 at E, then asserts that the result is a bit.

**What the records give.** For each template, a lemma reads the record at values V where the circuit's facts hold: the forms of the engine hold at V, and every assertion's product is zero there. If the inputs are bits at V, the output is a bit at V and is the template's Boolean function:
- `Lemma_Xor_At`: the xor;
- `Lemma_Lt_At`: Eq is "A and B agree on the range", Lt is "A is below B, with the last bit the most significant";
- `Lemma_Par_At`: the xor of the bits of the range;
- `Lemma_Pluck_At`: each output is the polynomial at E, and v · v = v.

An assertion gives the fact it asserts. For assert_is_bit the fact is v · v = v, not yet v ∈ {0, 1}: going from one to the other needs a field without zero divisors. The clause of the bits states that step.

**The narrow values.** The engine's values over P-256 have room for 1,027 terms, which makes each one about 82 KB. The entries of the vectors of bits have at most a few terms. They use a second instance of `Catalogue_Values` with room for 27 terms, about 2 KB, `Catalogue_Values_P256_Narrow`. `Widen` and `Narrow` move a value between the two, keeping its terms. `Narrow` stops the run with `Claim_Too_Large` when a value has more terms than fit.

**Why the records are opaque.** A record that holds the engine's values is large. A proof that has all of a record's components in its context can exhaust the provers' memory, even when it only moves the record from one place to another. Two rules keep the records out of the proofs that only carry them:
- a predicate on a record that the proofs pass along is an expression function whose body is hidden (`Hide_Info "Expression_Function_Body"`). A lemma opens it where it is needed (`Lemma_Xor_Intro`, `Lemma_Xor_At`);
- a record that holds other records, such as a cell of `lt_reduce`'s table, is a private type in a unit of its own, `Lt_Cells`, `Par_Cells` or `Pluck_Cells`. Its private part is hidden from clients (`Hide_Info "Private_Part"`), and clients read it only through its predicates and lemmas.

The second rule was found the hard way. The lemmas that move cells between the tables of `lt_reduce` ran out of memory, after about 140 seconds, whenever the cells' components were visible. The size of the table was not the cause, and neither was the cell's contents as such. A table of cells that hold two values proved the same lemma in under a second. With the cell made private in its own unit, the tables' lemmas take under 6 seconds.

**Not yet here.** The coefficients of the plucker are a parameter of its template. Their values over P-256, and how the proofs know them, come with the check of the circuit. Until then, one instance of the templates on a run's engine (`Templates_Instance`) has each template proved. The templates also run on a small circuit over P-256 (`sig_templates_kat`, Section 5.5). The comparison with upstream's results comes with the check of the signature circuit, which brings a real circuit.

**What the proofs guarantee.** For every circuit, certificate and input that meet the preconditions, GNATprove proves:
- **Silver** for every unit and template: no run-time error, and every recursive function terminates;
- **Gold** for the records and their lemmas: each template, when the engine is still running after it, leaves the record its postcondition states, and each lemma at V gives the Boolean function above.

The verification conditions of the partition, from a run on the proving machine on 31 December 2026, with the same toolchain and prover configuration as above; command `make prove-partition PARTITION=catalogue-sig`, then `python3 -I scripts/vc-count.py --partition catalogue-sig`:

| Check | `Catalogue_Values_P256_Narrow` | `Catalogue_Sig` | `.Lt_Cells` | `.Par_Cells` | `.Pluck_Cells` | `.Compare` | Discharged by |
|---|---|---|---|---|---|---|---|
| Data dependencies (`Global`) | 59 | 32 | 11 | 10 | 13 | 38 | flow analysis |
| Initialisation | 11 | 64 | 0 | 0 | 0 | 0 | flow analysis |
| Termination | 33 | 18 | 6 | 5 | 8 | 20 | flow analysis |
| Range checks | 76 | 33 | 0 | 0 | 0 | 25 | provers |
| Division checks (`/`, `mod`) | 0 | 2 | 0 | 0 | 0 | 1 | provers |
| Overflow checks | 8 | 11 | 0 | 0 | 0 | 7 | provers |
| Index checks | 96 | 41 | 0 | 0 | 0 | 34 | provers |
| Null dereferences | 0 | 6 | 0 | 0 | 0 | 0 | provers |
| Type predicates | 251 | 198 | 25 | 10 | 49 | 19 | provers |
| Preconditions of the calls | 284 | 312 | 56 | 23 | 78 | 249 | provers |
| Assertions | 30 | 29 | 0 | 0 | 0 | 44 | provers |
| Loop invariants (base case and preservation) | 32 | 0 | 0 | 0 | 0 | 6 | provers |
| Postconditions | 31 | 46 | 7 | 7 | 7 | 18 | provers |
| Variants of the recursive functions | 15 | 4 | 0 | 0 | 0 | 18 | provers |
| **Total** | **926** | **796** | **105** | **55** | **155** | **479** | all proved: none justified, none unproved, no `pragma Assume` |

The templates are generic, so their checks are counted in the unit that instantiates them, `Catalogue_Sig`. In all, 2,516 checks, 2,188 discharged by the provers. The flow analysis prints 49 warnings, none about a check: 4 in `Catalogue_Values_P256_Narrow`, statements with no effect; 45 in `Catalogue_Sig`, most of them initial values of the templates' records overwritten before they are read, and records set by a template and not read after it. The largest check took 24 seconds, the largest of the tables' lemmas 6 seconds. The partition took 9 minutes.

## 5. What is only tested

`tests/relation/relation_cases.adb` evaluates the registered circuit `8d079211…_hash.lfc2` on a witness and evaluates the relation on the same witness, case by case. The relation is ghost code, compiled and executed in this harness with assertions on. The harness has its own project file (`tests/relation/relation_cases.gpr`): the test project's flags make one evaluation of the circuit take about 21 minutes, these about 0.7 seconds. It is not the constant-time build. The cases are in `tests/vectors/relation_cases.txt`, and the `cli` step of `make check` runs them on the proving machine (skipped on GitHub Actions, as the proofs of age from every test document are).

The cases:

- **Honest:** every test document of upstream at version 7, with the request of `scripts/mdoc-cases.sh`, and the witness this project's builder makes.
- **Mutations:** thirteen on each of three documents (the reference test case, a short MSO and the longest), each aimed at one clause. After each, the harness recomputes the SHA-256 traces, e and the tags, so the circuit's verdict depends on the clause aimed at alone.
- **Neutral:** changes to what the circuit does not read (the positions `attr_ei_` and `attr_ev_`, the pads and av together with the tags, byte 3 of the item, the map's size after `valueDigests`): both must accept.
- **Synthetic:** the three cases of Section 1.8, and the documents rewritten under a new identifier of 23, 24 and 30 characters (below).
- **Counts:** the reference test case with only the count of blocks changed, to 0, 41 and 255 (Section 1.4): both must refuse, and the registered plucker must give the four constant terms on the element 0 (Section 2.3). Below each failing assertion the harness reads the term v * v it finds: 64 reads of each constant term, and 256 others, as many as the failing comparisons of `assert_hash`. The 256 is a count: the harness does not map each read to its assertion.

A case fails if the circuit accepts and the relation is false, or if the verdict is not the one expected. On the honest positive cases, the harness also runs the netlist and G4 on every block (Section 5.1), evaluates `H_Matching_By_Content` and `H_Types_In_Item`, runs the lemmas, `Fact_Padding` at every index from 0 to 4,095 and `Lemma_Byte_At` on the identifier's 32 bytes, with their preconditions and assertions checked, and checks that `Decode_Public` of the public inputs is the request they encode.

**Until 26 December 2026 no case could fail** (#291). The six calls that record why a case fails were compiled to nothing. The unit sees `Bytes.Append`, a ghost function of a level this build does not enable, and GNAT 16.1 dropped with it the calls to the procedure `Append` of `Ada.Strings.Unbounded`. Every earlier run printed the real values of the circuit and of the relation, and they were those of the table below. But no case could be counted as failed, so each of those runs passed whatever the cases gave. The program's other checks (the netlist and G4, the hypotheses, the lemmas, `Decode_Public`, the plucker) count their failures by another path, which worked. The calls are now written in full.

**The harness shows at each run that it can fail** (#295). Before the list it checks one case known to be wrong, as if it should hold: the constant one in input 0 and every other input zero. The relation is false on it and the circuit refuses it, so the case must be counted as a failure. If it is not, the harness says so and stops with exit status 1 before the list, and `make check` fails. The counts are then set back, so the summary line counts the cases of the list only. Input 0 is the constant one because the circuit's wire 0 is: with every input zero, every assertion of the circuit reads zero and holds, and the circuit accepts. The theorem of the checker assumes input wire 0 is one (Section 3.4), so that is not a defect, but it would not be a clear wrong case. Tried on the proving machine on 28 December 2026 with the form of #291 put back for the run only: the known wrong case was not counted, the harness stopped, and `make cli` failed.

The result of the first run in which the verdict was active, on the proving machine on 26 December 2026: **91 cases, none failed; none where the circuit accepts and the relation is false; none where the circuit refuses and the relation holds.**

| Cases | Number | Verdict |
|---|---|---|
| Honest, positive (32 documents and the identifier of 23 characters) | 33 | circuit accepts, relation holds; the hypotheses hold; the lemmas run |
| Honest, negative (the six `FAIL_` documents, the identifiers of 24 and 30 characters) | 8 | circuit refuses, relation false at `Item` |
| Mutations | 39 | circuit refuses, relation false at the clause aimed at |
| Neutral | 5 | circuit accepts, relation holds |
| Synthetic, Section 1.8 | 3 | circuit accepts, relation holds, the hypothesis false |
| Counts, Section 1.4 | 3 | circuit refuses, relation false; the plucker gives the constant terms on 0, 64 of each; the other squares read are 256 |

**The identifiers of 24 characters or more.** At version 7 the public length of the identifier's entry is `1 + 17 + 1 + id_len`, as upstream's encoder pushes it (`mdoc_witness.h` 501 at 0d92f80c): it assumes the identifier's CBOR head is one byte. From 24 characters the head is two bytes, the entry is one byte longer than the length compared, and the clause `Item` fails on the honest witness. The harness rewrites the requested item of the reference test case under a new identifier, with its value digest in the MSO replaced; the issuer's signature no longer verifies, which the hash circuit does not read. With `family_name_national_ch` (23 characters) the circuit accepts; with `family_name_national_cha` (24) and `family_name_national_character` (30) it refuses, and the relation is false at `Item`. `Decode_Public` is the request in all three. Above 30 characters the encoder refuses the request (`Mdoc_Inputs.Fits`).

The data elements of ISO/IEC 18013-5:2021 the limit excludes (Table 5 and 7.2.6): `family_name_national_character` (30 characters), `given_name_national_character` (29), and the biometric templates `biometric_template_xx` whose name has five letters or more, from `biometric_template_voice` (24); `face` and `iris` give 23. Every other identifier of Table 5 is at most 22 characters. Of the EU PID, `personal_administrative_number` (30). The AV profile's `age_over_NN` is 11.

To reproduce, after `make cli` or alone:

```
alr exec -- gprbuild -P tests/relation/relation_cases.gpr -p
tests/relation/bin/relation_cases tests/vectors/upstream/mdoc/8d079211715200ff06c5109639245502bfe94aa869908d31176aae4016182121_hash.lfc2 tests/vectors/relation_cases.txt tests/vectors/upstream/mdoc/testcases
```

### 5.1 The netlist and the gadgets

`tests/src/gadgets_kat.adb`, in `make test`:

- **The Lean vectors**: the 168 vectors of `tests/vectors/lean_gf2_128.txt` (products, `alpha2`, `shift`), computed by the Lean model, against `GF2_128.Mul` and the constants of `Gadgets.Words`.
- **G1**: the interpolation at the 64 pairs of point and bit; the constant terms neither 0 nor 1 and equal to p_k (0); packed words decoded to the word they were packed from; an element off the 16 points refused; the bridged statement evaluated on every element tried.
- **G3**: the bridged statement evaluated for k from 1 to 7, premise and conclusion, on random words with a equal to the sum, off by one and off in the top bit, on sums past 2^32, and on an operand that is not a bit, which fails the premise.
- **The netlist** against the traced compression on the NIST blocks and random blocks; **G4** on the three NIST blocks and one random block, and four mutated words, each failing its own assertion.

`relation_cases` (Section 5) runs the netlist and G4 on every block of every positive test document, and in the option `count` checks the fact of Section 2.3 on the registered circuit.

The result, on the proving machine on 25 November 2026: `gadgets_kat` 1,330 checks, none failed; `relation_cases` 91 cases, none failed, on 26 December 2026, the first run in which a case could fail (Section 5).

### 5.2 The circuit checker

`tests/src/checker_kat.adb`, in `make test`, runs every certificate of `tests/vectors/checker.txt` through `Circuit_Check`, the checker on two files. The vectors come from `tests/vectors/gen_checker_vectors.py`:
- **The circuit** `c1`, written by hand: four inputs (the constant one, x1, x2, x3); a first layer with the constant carried by a wire, a declared wire x1 x2, a linear wire x1 + x2 + 7 x1 whose monomial x1 appears twice, a linear wire 3 x3 and an assertion x1 x3 = 0; two outputs, a declared product and a linear wire with the constant, four slots.
- **The honest certificate** is `scripts/census.py`'s. The generator rebuilds it from its structure, the slot counts of each layer, and requires the rebuilt bytes to equal census.py's; every hostile certificate changes one thing in that structure.
- **The facts:** for each accepted certificate, the harness computes the facts with `Layer_Coefficients` and `Next_Layer`, digests them as census.py does (`tests/src/checker_facts.adb`), and compares the digest with census.py's.

The cases, one per check of `Accepts` and one per status of the certificate's reader:

| Case | What the certificate does | Refused with |
|---|---|---|
| honest | census.py's certificate | accepted, the facts census.py's |
| one layer fewer | the circuit has two layers, the certificate one | `Cert_Mismatch` |
| one wire fewer | a layer's last wire missing | `Cert_Mismatch` |
| a count below | a wire's slot count one below the true one: its second monomial opens a slot beyond it | `Count_Exceeded` |
| a count above | a wire's slot count one above the true one: a slot no pair reaches | `Empty_Slot` |
| over the terms of a wire | honest, on an instance with `Max_Terms_Per_Wire` 2 | `Too_Many_Terms` |
| over the slots of a wire | honest, on an instance with `Max_Slots` 3 | `Too_Many_Slots` |
| over the pool | honest, on an instance with `Max_Layer_Slots` 5 | `Pool_Full` |
| over the variables | honest, on an instance with `Max_Vars` 5 | `Too_Many_Vars` |
| over the inputs | honest, on an instance with `Max_Vars` 3, below the four inputs | `Too_Many_Vars` |
| another circuit | one byte of the circuit identifier changed | `Wrong_Circuit` |
| the reader | a wrong magic, a wrong version, a file cut short, an integer of five bytes, a count over its bound, a byte after the end | `Bad_Magic`, `Bad_Version`, `Truncated`, `Bad_Integer`, `Bound_Exceeded`, `Trailing` |
| the reader, version 2 | the walk's counts without the section of bindings | `Old_Version` |
| the reader, the bindings | an honest section, accepted with the counts; the section cut short, inside the bindings and inside the assertions; more binding points than `Max_Bindings`, more assertions than `Max_Required`; a bound variable below 1 and one above the reader's bound; a term numbered 0; a byte after the section | `Accepted`; `Truncated` (twice); `Too_Many_Bindings` (twice); `Bound_Exceeded` (three times); `Trailing` |

One check of `Accepts` needs a word. **`Spans_Ok`** has no hostile certificate file: `Circuit_Certificates.Read` computes the spans from the counts, and its postcondition gives `Spans_Ok` whenever it returns `Ok`. The walk's check is for a certificate built otherwise, and the harness builds one: the honest certificate of `c1` copied into a record with one wire more after the last span. `Spans_Ok` refuses it, since the spans must end at the last entry, and the walk refuses it with `Cert_Mismatch`; the copy without the tail is accepted.

The search itself is exercised by `c1`: the third pair of w2, x1 again, finds the slot of the first, and every other pair opens a slot. The five hostile certificates of ADR 0093's hints (one hint more, one fewer, a new slot out of place, another monomial, a duplicate slot) left the harness with the hint (ADR 0094).

**`Local_Check`** has its own cases, with no file: a product of two forms, 2 w1 + 3 w2 times 5 w3, against its two terms, accepted; refused with a coefficient changed, a pair mapped to the term of another monomial, and a map entry beyond the terms; and the empty form, whose product is zero, accepted with no term or a term of constant zero and refused with a term of another constant.

**Paragraph D of ADR 0093.** The circuit `c1_k` is `c1` with one constant changed, 3 to 9. Its certificate has the same counts, since a count depends on no coefficient. Both are accepted, and their facts differ: the checker's digest of each equals census.py's, and the two digests are not equal. That the coefficients are the gadgets' constants is the catalogue's check, #222.

**On the registered pair,** the step `vectors` of `make check` runs census.py on the two circuit files of the version 7 pair (`8d079211…_hash.lfc2` over GF(2^128), `8d079211…_sig.lfc2` over P-256), with the certificate it writes, and then `tests/checker/checker_census`, the checker on the same files. The checker must accept and give census.py's digest of the facts. The signature circuit is checked with an instance over P-256 declared in the test code, with the record's limits; the proved instance over P-256 comes with block 6.

**census.py's own test,** `scripts/census-test.py`, in the step `lint`: small circuits whose facts are written out by hand, byte for byte, and the certificate census.py writes for them, each named after the rule of ADR 0093 it checks (the order of the slots, zero coefficients kept, the kind from the monomials only, the limit `Max_Form`).

**The registered hash circuit and its certificate.** The certificate `tests/vectors/certificates/8d079211…_hash.lfck` (12,435,312 bytes, version 4) has two parts:
- **the walk's counts** (3,367,047 bytes), the ones `scripts/census.py` writes: the slot count of each of the circuit's 3,366,957 wires;
- **the section of bindings** (9,068,265 bytes), the one `scripts/bindings.py` writes: 4,195,036 binding points and 281,236 assertion terms for the catalogue (ADR 0095), the item's two blocks included (195,142 points and 12,144 terms, ADR 0099).

The step `vectors` writes the counts again and requires the committed file to begin with them, and to have the SHA-256 pinned beside it (`…_hash.lfck.sha256`). `make bindings` runs `bindings.py` again, about 20 minutes, and requires the same file byte for byte. No generator of upstream's is needed to make it, and nothing in it is trusted: the walk checks every count (ADR 0094), and a wrong binding can only make the catalogue's check refuse.

The step `cli` runs the checker on it in the release build, as anyone can:

```
cli/bin/longfellow_check_circuit --field gf2_128 \
  --circuit tests/vectors/upstream/mdoc/8d079211…_hash.lfc2 \
  --certificate tests/vectors/certificates/8d079211…_hash.lfck
```

It prints the circuit's identifier (`58248d20…`, the hash circuit's own; the file is named after the pair's), the SHA-256 of both files, `walk: accepted`, `catalogue: accepted` and what is proved: that the walk accepts exactly when `Circuit_Checker.Accepts` holds, that the catalogue accepts only when the four clauses hold on every evaluation that is OK (`Lemma_Hash_Circuit`, Section 3.9), and that the other clauses of the relation are not proved yet. It exits 0 only when both accept, and the step fails otherwise. The step then changes one count of the certificate and one byte of the circuit, and requires both to be refused: the first by the walk (`empty_slot`), the second by the reader (`not_well_formed`); and a certificate of version 2, without the bindings, refused by the reader (`old_version`). The catalogue's hostile cases follow (Section 5.4). On the proving machine the walk alone took 3.1 seconds and 100 MB at peak (28 November 2026), the walk and the catalogue 58.9 seconds and 554 MiB (11 December 2026, the block's executable code), reading the two files included, three runs, the median.

The results, on the proving machine on 28 November 2026: `checker_kat` 31 checks, none failed (18 certificates with their outcome and status, the facts of the two accepted ones against census.py's, paragraph D, three on the certificate built directly and seven on `Local_Check`); on the registered pair, the checker accepts both circuits and gives census.py's digest of the facts, `69a7ce55…` for the hash circuit and `e34dec13…` for the signature circuit; `census-test.py` 10 checks, none failed.

### 5.3 The values check of four clauses

Before the catalogue proved that the registered hash circuit implies the clauses `Bits`, `Chain`, `Zero_Tail` and `Length` of the relation (Section 3.9), a test said it: `scripts/values-check.py`, in the step `values` of `make check` (register row V15). For those four clauses the proof replaces it, and it leaves the gate (ADR 0095, Consequences); `make values` still runs it. The script stays for the clauses not yet proved, where block 5 may use it as interim evidence.

**What it computes.** From the relation's layout of the inputs (`Mdoc_Relation.Hash`) and from upstream's gadget code at 0d92f80c, the assertions those four clauses require the circuit to make. Each is a polynomial of the inputs:
- every input the relation says is a bit, its bit check (`Bits`);
- every plucked bit of the 40 blocks' traces, its bit check (G1);
- every word of the schedule, every round and the final state of every block, the product of `assert_eqmod` (G3, inside G4);
- the digest e equal to the state of block nb, the selection over the 40 blocks (`Chain`);
- every byte from block nb on zero (`Zero_Tail`), and the length's bits and bounds (`Length`).

That is 269,092 assertions. The set is computed from the relation's side, not read from a certificate or from the generator.

**What it checks.** Every input gets a field element at two points, derived from the SHA-256 of the circuit file, so the run is repeatable and the points are fixed only once the file is. The circuit is evaluated at both, and so is every required polynomial P. P counts as found when some assertion A of the circuit, a product of two wires that must be zero, satisfies P = c A for a constant c other than zero, tested as P (r1) A (r2) = P (r2) A (r1). Then wherever the circuit's assertion holds, the required one does.

**What it does not prove.** It is a tested polynomial identity, not a proof. If P is not a multiple of A, the test passes only at a root of a nonzero polynomial of degree at most deg P + deg A, which at uniform points has probability at most that degree over 2^128 (the Schwartz-Zippel lemma). On the registered circuit the degrees are at most 14,336 for an assertion and 28,672 for a pair compared, and the bound over all the pairs is 2^-77, the points treated as uniform. Its sufficiency for the four clauses, that these assertions imply them, is what the catalogue's proof establishes.

**Its own test,** `scripts/values-check-test.py`, in the step `lint`: the field's product, the plucker's polynomials at their points, and small circuits where a required assertion is found, also up to a constant, one is missing, and a changed constant is detected.

The result, on the proving machine on 28 November 2026: all 269,092 required assertions found, in 8 minutes 5 seconds and 1.6 GB at peak (three runs, the median).

### 5.4 The catalogue

**`tests/src/catalogue_kat.adb`,** in `make test`: one hostile case for each status `Check` adds, on the small circuit `c1` of Section 5.2 with a small template that drives the engine as the hash circuit's templates do (a product, a cube, an assertion, and the two outputs of `c1`). The honest section is accepted; each case changes one binding, one term, the section's length or one limit of the instance, and must be refused with its own status: `Claim_Too_Large`, `Claim_Too_Deep`, `Too_Many_Substitutions`, `Claim_Mismatch`, `Bad_Binding`, `Not_An_Assertion`, `Bindings_Short`, `Bindings_Left`. `Bad_Plucker` is tested on upstream's table of the plucker and on two tables with a constant term 0 or 1. The outputs as entries (ADR 0099): `c1`'s table of assertions holds its assertion term, then its two outputs, numbered 12 and 13 after its eleven terms, four of them on layer 0 and none an assertion, each with the constant one as its second meaning; a value equal to the first output and one equal to the last, each asserted with its output's number, are accepted; each with the other output's number gives `Claim_Mismatch`, and a number beyond the last output `Not_An_Assertion`. A zero output: `c2`, in the same file, is `c1` with an output between the two whose one term has the coefficient zero, so it has no slot and an empty meaning (that term is also an assertion term, and an entry of its own). The table keeps the output's entry, numbered 14 between 13 and 15; the last output named by 15 is accepted, by 14 refused with `Claim_Mismatch`. The limit of a value: in the registered instance, a sum of 129 variables is a value and a 130th term is refused.

**The hostile cases on the registered pair,** in the step `cli` (`scripts/catalogue-hostile.py`). Each is a pair the walk accepts, since the walk's counts depend on no coefficient and not on which inputs are public; the catalogue must refuse it, or not run, and the program must exit 1:

| Case | What changes | Walk | Catalogue |
|---|---|---|---|
| a binding | one binding point in the middle of the required set bound to the next variable | accepted | `claim_mismatch` |
| the plucker | in the circuit, the coefficient of x in the plucker's polynomial p_0 (`bit_plucker.h` 125 to 138), lowest bit flipped, the identifier recomputed | accepted | `claim_mismatch` |
| a round constant | in the circuit, round 0's constant x^(K_0) made x^(K_0 xor 1), the identifier recomputed | accepted | `claim_too_deep` |
| the public inputs | in the circuit's header, the count of public inputs made 0, every term as it was, the identifier recomputed | accepted | not run: the header is not the relation's layout |
| an output named | in the certificate, the last required assertion's term replaced with the number of the circuit's first output (ADR 0099) | accepted | `claim_mismatch` |

One more case is refused before the walk: the pinned certificate with its version made 3, every other byte as it was (`Old_Version`, exit status 1).

**The public inputs are checked before the catalogue runs.** The templates read the inputs at the places of the relation's layout and never read the header's count of public inputs, so a circuit that declares none, with the same terms, would match them. The protocol reads that count: with no public input, the verifier does not fix input 0 to one, and the evaluations it accepts are not those of the theorem, whose premise `Evaluated_Ok` takes the relation's layout (952 public inputs, input 0 one). `Check_Files` runs the catalogue only when the header declares that layout (`Input_Count` inputs, `Public_Count` of them public), and the program prints "catalogue: not run" otherwise.

**The round constant is refused by a limit, not by a mismatch.** The round's template builds x^(K_0) from the bits of K_0, as upstream's code does, so the claim of the round's sum carries a term that the circuit's changed constant does not cancel. The difference is never zero. The unfolding goes on substituting the highest variable by its form, the words of the round by their bits and the bits by the products the generator made of them, and the difference's monomials grow until one has more than 18 variables, the bound measured on the honest circuit. The run stops there with `claim_too_deep`, before any claim runs out of variables to substitute.

What it shows:
- **A refusal by a limit is a refusal.** The check accepts a claim only when its difference is the empty list. A claim that does not cancel is refused whichever bound it meets first, so the limits cannot turn a wrong circuit into an accepted one. This is why none of them is a premise of the theorem.
- **The status says where the unfolding stopped, not what is wrong.** A changed constant reads as "too deep", a changed binding as "mismatch". An evaluator reads any refusal as "the circuit does not realise the templates", and the status as a hint for the diagnosis.
- **The bounds are tight on the honest circuit.** The deepest honest claim has 18 variables in a monomial, the bound, and it is a product of `BitAdder::add` in block 0 (`scripts/bindings.py`, which unfolds every claim by the same rule), the gadget of the sums that the round constants enter. A difference that does not cancel in such a claim goes past it.

The results: `catalogue_kat` 18 cases, none failed; the step `cli` on the proving machine (run of 12 December 2026): the registered pair `walk: accepted`, `catalogue: accepted`; the first three hostile cases `walk: accepted` and refused as in the table, exit status 1 each; the fourth, added on 13 December 2026, `walk: accepted` and `catalogue: not run`, exit status 1, in the gate of the pull request of #222 (14 December 2026). With the item's blocks (#172, run of 24 December 2026 on the proving machine, with the certificate of version 4): `catalogue_kat` 40 checks, none failed, and `checker_kat` 45; the registered pair `walk: accepted`, `catalogue: accepted`; the four cases above refused as in the table; the output named `walk: accepted`, `catalogue: claim_mismatch`; version 3 `certificate refused: old_version`; exit status 1 each.


### 5.5 The templates over P-256

**`tests/src/sig_templates_kat.adb`,** in `make test` (#304), runs the templates of Section 4.5 on the engine over P-256, with the library's executable contracts on.

**The circuit.** The templates need a circuit that holds the variables their binding points name and the assertions they require. `tests/vectors/gen_sig_templates_vectors.py` writes one, `s1`, with the sections of its certificate (`tests/vectors/sig_templates.txt`):
- The generator follows each scenario of the harness, operation by operation, in the order of `Catalogue_Sig.Templates`, over polynomials in the circuit's variables. It uses the engine's rules for binding points: one before each operand of a product that is not short, one after the product, among those the template asks for.
- In the mode "bind", each binding point gets a new declared variable whose form is the value at that point. In the mode "none", each point gets none, and the value stays.
- Each required assertion X gets a wire whose meaning is X, and an assertion term that reads it with the constant one.
- The wires are laid out in layers from the inputs. 28 inputs, x1 to x28, six layers, 137 variables; the honest certificate is census.py's.

Nothing in the generator is trusted. The engine checks every binding and every assertion by unfolding, and the harness checks every result by its value. A wrong binding or term from the generator can only make a case fail. `make vectors` writes the file again and requires it unchanged.

**What the harness checks, for each case:**
- the engine's status at the end of the run;
- whether every entry of the section was read;
- for a run that passes, the value of each result at every input tried. The values of the declared variables come from the forms the proved walk computes, not from the generator. The expected value is the template's Boolean function: xor, and, not, the exclusive or, a < b over the bits of two vectors (bit i of weight 2^i), the parity. For the plucker, the expected values are the two bits at each of its four points -3, -1, 1 and 3. The coefficients are upstream's (`bit_plucker.h` 125 to 152), computed in the field from 1/2, 7/12, 1/12, 13/24 and 1/24.

**The cases that pass:**

| Scenario | Modes | Inputs tried |
|---|---|---|
| `lxor`, `land`, `lnot`, `lor_exclusive` | none, bind | the four pairs of bits |
| `assert_eq_bit`, `assert1`, `assert_eq`, `assert_is_bit` | none, bind | (the run, its assertions closed) |
| `vlt` over 1 and 2 bits | none, bind | every pair of vectors |
| `vlt` over 3, 4 and 5 bits | bind | every pair of vectors |
| `vlt` over 8 bits | bind | 512 pairs, a fixed sample |
| `parity` over 0, 1 and 4 bits | none | every vector |
| `parity` over 2, 5 and 8 bits | bind | every vector |
| the plucker | bind | the four points |
| a narrow value of 27 terms | none | one input; its 27 terms kept |

**The cases refused,** each one change from an honest run:

| Case | What changes | Status |
|---|---|---|
| a narrow value of 28 terms | one term more than the narrow values hold | `Claim_Too_Large` |
| `parity` over 5 bits, `vlt` over 3 and 4 bits, with no bindings | the values grow past 27 terms | `Claim_Too_Large` |
| a binding cut | the section of `vlt` over 4 bits without its last binding | `Bindings_Short` |
| a binding added | one binding more, none | passes with an entry left (`Bindings_Left`) |
| a binding to an input | the first binding names x1, which is not declared | `Bad_Binding` |
| a binding beyond the variables | the first binding names the first number with no variable | `Bad_Binding` |
| a binding to another variable | the first binding names the second binding's variable | `Claim_Mismatch` |
| a term cut | the section of the assertions without its last term | `Bindings_Short` |
| a term added | the last term once more | passes with an entry left |
| a term not an assertion | the first term names term 1, which has a constant other than zero | `Not_An_Assertion` |
| another assertion | the first term names the second assertion | `Claim_Mismatch` |
| a decoy assertion | `assert1 (x3)` named the circuit's assertion 2 - x3, whose highest monomial and coefficient are those of 1 - x3 | `Claim_Mismatch` |

**The certificate's reader** reads the section of `vlt` over 4 bits and that of the assertions whole (`Ok`), and each cut short by the file's last bytes (`Truncated`).

**The harness shows at each run that it can fail** (#295). Before the cases it runs two known wrong ones: the scenario of the logic gadgets expected to be refused with `Bad_Binding`, and xor compared with and at the bits 1, 1. Each must be counted as a failure, or the harness stops with an error.

**Each group of cases was shown able to fail.** A defect was put in the code under test, the harness was run, and the defect was taken out, on 1 January 2027:
- `lnot` computing 0 - x: 72 checks failed (the values of `lnot`, and the cases whose templates use it);
- `lt_node` reading Eq0 and Lt1: 11 (the values of `vlt` without bindings; the runs with bindings refused with `Claim_Mismatch`);
- `par_node` taking the xor of one half with itself: 28 (the values of `parity`);
- the plucker's row scaling x^3 by the coefficient of x: 1 (its run refused with `Claim_Mismatch`);
- `Narrow` refusing 27 terms: 1;
- the engine accepting a binding to a variable not declared: 2 (the two cases of `Bad_Binding`);
- the engine not closing the claim of a binding: 1 (the binding to another variable);
- the engine not closing the claim of an assertion: 1 (the decoy assertion);
- the section counted as read with entries left: 2;
- the reader given the whole section where the cut one was expected: 1.

**What it found.** The harness could not be built at first. Two assertions in the body of `Catalogue_Sig.Templates` named ghost entities of the level `Proof_Only` without being at that level (Section 4.5 says why the records are ghost). The proof accepts such an assertion; the build with assertions on refuses it, and until this harness no build with assertions on compiled the unit (`docs/guide/verification-approach.md`). The two assertions are now at the level `Proof_Only`, which changes nothing in the proof.

The result, on the laptop on 1 January 2027: 38 cases, 2,543 checks, none failed, in about 9 seconds.

To reproduce:

```
alr exec -- gprbuild -P tests/longfellow_spark_tests.gpr -p
tests/bin/sig_templates_kat tests/vectors/sig_templates.txt
python3 -I tests/vectors/gen_sig_templates_vectors.py   # the vectors again
```

## 6. What stays trusted

- **That the clauses are the generator's checks** (register row R2): for `Bits`, `Chain`, `Zero_Tail` and `Length`, proved by the catalogue (Section 3.9), over the rows of Section 3.10; for the other clauses, by reading and by `relation_cases`, until block 5's templates prove them.
- **That `Compress_Spec` is the compression function of FIPS 180-4**: by reading, and by the NIST vectors (register row V1). `Compress` is proved equal to it, and `Compress_Traced` to end in the state `Compress` gives. `Compress_Traced` is tested equal to `Sha256`, which the NIST vectors test, on the trace vectors of `mdoc_parse_kat`; and `Compress`, executed by `relation_cases`, gives on every honest test document the digest e that `Sha256` computes (the clause `Chain`).
- **`H_Sha256` and `H_Digest_Preimage`** (register rows S5 and S6): properties of SHA-256 and of P-256 that no proof here reaches.
- **The other hypotheses**, on the issuer and the relying party: the conditions table of chapter 9 Section 6 says who must make each hold and how it is checked.
- **What the parse extracts** (register row R12): the model the hypotheses are written over.
- **The two bridges** (register rows L3 and L4): the Lean theorems are proved, and that the SPARK contracts state them is checked by reading and by test (Section 2.6).
- **Lean's kernel and Mathlib** (rows L1 and L2): Mathlib's compiled files come from its cache between releases.
- **The plucker's interpolation** (row V14): completeness only, tested.
- **The layouts** of the public inputs and of the hash witness as upstream's code specifies them (rows R8 and R14): the decodings follow them; that the encoder's output decodes to the request is tested.
- **For the circuit checker** (Section 3):
  - **`Same`** is the equality of the field (row T6), as for the protocol code;
  - **the contracts at the level `Proof_Only`**, the checker's model among them, are never compiled (row T8);
  - **the reader of the circuit file and `Expand`** are the verifier's (rows R4 and T8), so the theorem is about the circuit the verifier checks proofs for;
  - **the coefficients are not checked by the walk:** it proves that the facts hold with the coefficients the circuit's own constants produce. The catalogue checks them against the gadgets' templates for the four clauses (Section 3.6); for the other clauses row R2 stays;
  - **the certificate's circuit identifier** is a guard against passing the wrong file, not part of the theorem. The statement about the registered circuit rests on the structure the walk checks and on the run of row T9, with the digests of both files.
- **For the catalogue** (Sections 3.6 to 3.10): the run of row T9, that `Check` returned `Accepted` on the registered pair; the evaluation that is OK (row S1); and the rows the walk and block 2 already have (R4, T8, T6, L1 to L4). The templates, the required set, `Run_Shape` and the bindings are not trusted (Section 3.10).

## 7. The relation of the version 7 signature circuit

Block 6 (#173). The signature circuit is the second circuit of the pair. The hash circuit shows that the disclosed attribute is in a document whose SHA-256 digest is e. The signature circuit shows three things about e, and about the device key the document holds:

- the issuer signed e, under the issuer's public key, which the verifier knows;
- the device signed the session's digest e2, under the device key, which stays private;
- e and the device key are the same as in the hash circuit. The circuits share no wire, so the tie is made by MACs: each circuit proves the same tags on its copy of the three values (chapter 9 Section 3.5).

The relation is in `src/mdoc_relation-sig.ads`, its conditions in `src/mdoc_relation-sig-conditions.ads`. Like the hash relation, it is a transcription of the generator, not of a description of it: upstream's `lib/circuits/mdoc/mdoc_signature.h`, `assert_signatures`, at 0d92f80c, with `ecdsa/verify_circuit.h` and `mac/mac_circuit.h`. Every clause cites its lines. The relation is stated today; the checker's proof that the registered circuit implies it is block 6's later work ([ADR 0100](../adr/0100-the-signature-circuit.md)).

```mermaid
flowchart TB
  D11_1["D11.1 the public inputs X, 900 elements, and the witness W, 2,839 elements<br/>Mdoc_Inputs.Sig_Inputs, Mdoc_Witness.Sig_Witness"]
  D11_2["D11.2 the decoding: the tags and av from bits, the MACs' pads and messages from plucked elements<br/>Mdoc_Relation.Sig.Decode_Public, Mdoc_Relation.Sig.Message_Limbs"]
  D11_3["D11.3 one ECDSA check as the circuit makes it: the table, 256 steps, the scalars<br/>Mdoc_Relation.Sig.Ecdsa_Circuit, Mdoc_Relation.Sig.Add_E, Mdoc_Relation.Sig.Double_E"]
  D11_4["D11.4 the relation: the bits, the two signatures, the messages, the tags<br/>Mdoc_Relation.Sig.Sig_Relation"]
  D11_5["D11.5 the hypotheses and the limits, outside the relation<br/>Mdoc_Relation.Sig.Conditions.Limit_Below_N"]
  D11_1 --> D11_2
  D11_1 --> D11_3
  D11_2 --> D11_4
  D11_3 --> D11_4
  D11_4 --> D11_5
```

*D11. The relation of the version 7 signature circuit. The relation reads the inputs as the circuit reads them. It states each ECDSA check as the circuit's own scalar multiplication, step by step, not as "the key signed e". The step to the standard meaning of ECDSA is upstream's Lean theorem, reached through a bridge (block 6). What it simplifies: the hypotheses on ECDSA, SHA-256, the MAC and the curve are stated as text, not as predicates.*

Where it is in the code:

| Box | Units | Key subprograms | Assurance | Harnesses and vectors | Draft and records | Upstream |
|---|---|---|---|---|---|---|
| D11.1 | [`Mdoc_Inputs`](../../src/mdoc_inputs.ads), [`Mdoc_Witness`](../../src/mdoc_witness.ads) | `Sig_Inputs`, `Sig_Witness` | chapter 9 Section 4; partitions `mdoc` and `mdoc-parse` | `mdoc_kat`, `mdoc_witness_kat` | ADR 0058, ADR 0086 | `push_legacy_input_sig`, `push_witness_sig` (the runtime of `rust/applications/mdoc_zk`) |
| D11.2, D11.3, D11.4 | [`Mdoc_Relation.Sig`](../../src/mdoc_relation-sig.ads) | `Decode_Public`, `Message_Limbs`, `Ecdsa_Circuit`, `Add_E`, `Double_E`, `Sig_Relation`, `Lemma_Gf_At`, `Lemma_Packed_Limb` | Silver; the lemmas Gold; partition `relation-sig` (block 6) | to come, with a machine | ADR 0091, ADR 0100 | `assert_signatures` (`mdoc_signature.h` at 0d92f80c), `verify_signature3` (`ecdsa/verify_circuit.h`), `verify_mac` (`mac/mac_circuit.h`) |
| D11.5 | [`Mdoc_Relation.Sig.Conditions`](../../src/mdoc_relation-sig-conditions.ads) | `Limit_Below_N`, `Limit_Rx_Below_N` | Silver; partition `relation-sig` (block 6) | to come | ADR 0100 | none: the conditions table of chapter 9 Section 6 |

### 7.1 The inputs and their decoding

The public inputs are 900 elements of the base field of P-256, in the order of `Mdoc_Inputs.Sig_Inputs`:

- the constant one;
- the issuer's public key, x and y;
- e2, the session's digest, taken modulo p (ADR 0098);
- seven times 128 bits: the six tags, then av.

The witness is 2,839 elements:

- e, and the device key's x and y;
- the issuer's ECDSA witness, 1,034 elements, then the device's, 1,034;
- three MAC witnesses of 256 elements each, one for e, x and y.

The tags and av are read from bits, least significant first. `Lemma_Gf_At` proves this reading faithful: 128 elements laid out as the bits of a GF(2^128) element read as that element.

The MACs' pads and messages are packed two bits to an element. A packed element E stands for the index v whose point is 2v - 3, one of -3, -1, 1 and 3. Bit K of v is the value at E of the polynomial that interpolates bit K at the four points:

- P0(E) = (E + 3)(E - 1)(E - 2) / 12;
- P1(E) = -(E + 3)(E + 1)(E - 4) / 24.

The circuit asserts that each P_K(E) is a bit, not that E is one of the four points. The relation states the same, without division: 12 P0(E) is 0 or 12, and 24 P1(E) is 0 or 24 (`Pluck_Ok`). `Lemma_Packed_Limb` proves that packed elements whose bits are those of a limb read as that limb.

### 7.2 One ECDSA check, as the circuit makes it

ECDSA verification computes the point e/s · G + r/s · Q, where G is the curve's base point and Q the signer's key. It accepts when that point's x is r. The circuit avoids the division. It multiplies through by s, and checks that the combination e · G + r · Q - s · R is the point at infinity, where R is the point whose x is r. The prover supplies R. Its y is in the witness, together with the intermediate points of the computation.

The circuit computes the combination with one loop over the 256 bits of the three scalars at once, most significant first. At each step it doubles the accumulator, then adds one of eight points chosen by three bits: one of e, one of r, and one of n - s, which stands for -s. The eight points are the sums of G, Q and R in every combination. The prover supplies four of them, and the circuit checks each against the curve's addition formula (`Ecdsa_Circuit`, the table). After each step, the accumulator must equal the next point the prover supplies. At the end it must be the point at infinity.

The relation states every condition the circuit asserts, in the circuit's own formulas:

- `Add_E` and `Double_E` are upstream's addition and doubling in projective coordinates, transcribed operation by operation: algorithms 1 and 3 of Renes, Costello and Batina;
- each index of the loop is one of the eight points (`Digit`);
- the table, each step and the end;
- the scalars e and r, read from the indices' bits, equal the field elements e and x(R) modulo p;
- the key and R are on the curve;
- x(R), n - s and the key's x are nonzero: their products with inverses the prover supplies are one;
- r and n - s are below n, as integers.

The relation says nothing more than these conditions. That they mean "the holder of the key signed e" is a theorem about the curve. It is upstream's Lean theorem on its ECDSA model, which block 6 copies and links to the relation through a bridge ([ADR 0100](../adr/0100-the-signature-circuit.md)). That theorem needs every point of P-256 to have order n. It is proved in Lean from n's primality, from n · G = O, and from Hasse's bound on the number of points. Hasse's bound is a hypothesis: it is trusted, not proved.

### 7.3 The clauses

| Clause | What it states | Generator |
|---|---|---|
| `Public_Bits` | the 896 elements of the tags and av are bits | `vinput<128>`, `mdoc_generate_circuit.cc` 97 to 99 |
| `Packed_Bits` | every packed element of the three MACs gives two bits | `bit_plucker.h` 112 to 152 |
| `Issuer_Ecdsa` | the ECDSA check of Section 7.2 on e, under the public key | `mdoc_signature.h` 95; `verify_circuit.h` 102 to 238 |
| `Device_Ecdsa` | the same on e2, under the device key | `mdoc_signature.h` 96 |
| `Messages_Ok` | each of the three MAC'd values is below n, and equals its field input modulo p | `mac_circuit.h` 108 to 132 |
| `Tags` | for e, x and y, each split in two 128-bit halves, tag = (av + pad) · half in GF(2^128) | `mac_circuit.h` 96 to 106 |

`Sig_Relation (X, W)` is the conjunction. As for the hash relation, the constant one is a precondition, not a clause.

### 7.4 The hypotheses and the limits

`Mdoc_Relation.Sig.Conditions` states what an evaluator adds to read the relation as a statement about a credential:

- **`H_Ecdsa`** (register row S7): ECDSA over P-256 with SHA-256 is unforgeable.
- **`H_Digest_Mod_P`** (row S8): the scalars are tied to e and e2 modulo p only, so a digest that differs from them by p, or by p - n, would also pass. No one can find a document or session whose digest is such a target.
- **`H_Hasse`:** Hasse's bound, as in Section 7.2.
- **`H_Mac_Binding`** (row R2): equal tags bind equal messages. This is the MAC's argument, a probability, which SPARK does not state.
- **`H_E2_Not_Zero`:** e2 is none of 0, n and p.

Two limits of completeness are predicates: a value whose integer is n or above cannot be proved, and nor can a signature whose x(R) is between n and p. Both are rare: about one in 2^32 and one in 2^130.

### 7.5 What is proved, tested and trusted, today

- **Proved:** nothing yet. The relation and its conditions are to be proved Silver, and the lemmas of the decoding Gold, in the partition `relation-sig` (block 6).
- **Tested:** to come. A harness evaluates the relation on the honest witness of every test document, and mutations make each clause fail. It runs on the proving machine. Before its cases, it shows that it can fail: it checks the mutation of `Tags` on the first document as if it were honest, a case known to be wrong. That case must be counted as a failure, with `Tags` among the clauses found false, and is then taken out of the counts. Otherwise the harness stops with an error, since it could not be trusted to report a failure.
- **Trusted:** that the clauses are the generator's checks, by reading (register row R2), until block 6's catalogue proves them.
