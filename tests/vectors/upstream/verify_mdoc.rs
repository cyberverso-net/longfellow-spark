// Cross-verification of an mDoc proof made by longfellow-spark with
// upstream's mDoc verifier (ADR 0058, block 5; ADR 0086, block 6):
// run_mdoc_verifier of upstream's crate, module mdoc::v1
// (rust/src/mdoc/runtime/v1/verifier.rs), at the interop pin fde2947a
// (ADR 0097), on the proof file, under the parameters of one of upstream's
// test cases (rust/src/mdoc/testcases/vectors.rs, ALL_TEST_CASES): by
// default the
// case the witness files of tests/vectors/upstream/mdoc/ come from
// (FAMILYNAME_MUSTERMANN_MDOC_3, "familyname_mustermann-mdoc[3].json":
// the attribute family_name with the text value "Mustermann"), or the
// case named on the command line with its requested attributes.
//
// Built as an example of upstream's crate with its feature testonly (the
// test cases and the artifacts), like scripts/measure/heap_v7_single_crate.rs:
//
//     git clone https://github.com/longfellow-zk/longfellow-zk upstream
//     git -C upstream checkout fde2947ad7d3b9a7ea603711da63739faf26ae21
//     mkdir -p upstream/rust/examples
//     cp tests/vectors/upstream/verify_mdoc.rs upstream/rust/examples/
//     cd upstream/rust
//     cargo run --release -p longfellow-zk --features testonly --example verify_mdoc -- 7 <longfellow-spark>/cli/out/mdoc_v7_proof.bin
//     cargo run --release -p longfellow-zk --features testonly --example verify_mdoc -- 6 <longfellow-spark>/cli/out/mdoc_v6_proof.bin
//     cargo run --release -p longfellow-zk --features testonly --example verify_mdoc -- 7 <proof> "age_over_18-website-mdoc[5].json" age_over_18:f5
//
// Until ADR 0097 it was built at d5e6be7, in the runtime crate of the
// workspace upstream had then (run_mdoc_verifier_inner of
// rust/applications/mdoc_zk/runtime); the program is the same but for the
// crate's paths.
//
// The first argument is the circuit version of the archive the proof was
// made for (7 or 6, one attribute); the second the proof file; the third,
// optional, the name of the test case in ALL_TEST_CASES (the issuer's
// key, the session transcript, the date and the document type are the
// case's), or a directory with transcript.bin and request.txt in their
// place (tests/vectors/e2_session/, #231), followed by the requested attributes as ID:CBORHEX, at least
// one, under the namespace upstream's own tests use (org.iso.18013.5.1
// for an mDL, the document type otherwise). The program exits with
// status 0 and prints "accepted" only if upstream's verifier accepts; a
// refusal prints upstream's error and exits with status 3; any other
// status (a missing file, an unknown case, a panic) is a failure of the
// program, not a verdict. The library is not modified.
use longfellow_zk::mdoc::v1::{req_attr, run_mdoc_verifier, RequestedAttribute, ZK_SPECS};

fn hex(s: &str) -> Vec<u8> {
    (0..s.len() / 2).map(|i| u8::from_str_radix(&s[2 * i..2 * i + 2], 16).unwrap()).collect()
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() != 3 && args.len() < 5 {
        eprintln!("usage: verify_mdoc <7|6> PROOF_FILE [CASE_NAME ID:CBORHEX...]");
        std::process::exit(2);
    }
    let version: usize = args[1].parse().expect("the version is 7 or 6");
    let proof = std::fs::read(&args[2]).expect("the proof file");
    let case_name = if args.len() > 3 {
        args[3].as_str()
    } else {
        "familyname_mustermann-mdoc[3].json"
    };
    // The case: one of upstream's test cases by name, or a directory
    // holding transcript.bin and request.txt (pkx, pky, now, doc_type,
    // one per line), as tests/vectors/e2_session/ does.
    let dir = std::path::Path::new(case_name);
    let (pkx, pky, transcript, now, doc_type): (String, String, Vec<u8>, String, String) =
        if dir.is_dir() {
            let request = std::fs::read_to_string(dir.join("request.txt")).expect("request.txt");
            let field = |k: &str| -> String {
                request
                    .lines()
                    .find_map(|l| l.strip_prefix(k).and_then(|r| r.strip_prefix(' ')))
                    .unwrap_or_else(|| panic!("no {} in request.txt", k))
                    .to_string()
            };
            (
                field("pkx"),
                field("pky"),
                std::fs::read(dir.join("transcript.bin")).expect("transcript.bin"),
                field("now"),
                field("doc_type"),
            )
        } else {
            let case = longfellow_zk::mdoc::testcases::ALL_TEST_CASES
                .iter()
                .find(|c| c.name == case_name)
                .unwrap_or_else(|| panic!("no test case named {}", case_name))
                .data;
            (
                case.pkx.to_string(),
                case.pky.to_string(),
                case.transcript.to_vec(),
                case.now.to_string(),
                case.doc_type.to_string(),
            )
        };
    let ns = if doc_type.starts_with("org.iso.18013.5.1") {
        "org.iso.18013.5.1"
    } else {
        doc_type.as_str()
    };
    let attrs: Vec<RequestedAttribute> = if args.len() > 4 {
        args[4..]
            .iter()
            .map(|a| {
                let (id, value) = a.split_once(':').expect("an attribute is ID:CBORHEX");
                req_attr(ns, id, hex(value))
            })
            .collect()
    } else {
        vec![req_attr(ns, "family_name", hex("6a4d75737465726d616e6e"))]
    };
    let spec = ZK_SPECS
        .iter()
        .find(|s| s.version == version && s.num_attributes == attrs.len())
        .expect("a specification with that many attributes at that version");
    let circuits = longfellow_zk::mdoc::artifacts::load_circuit_lfa2(&spec.combined_hash_hex());
    if let Err(e) = run_mdoc_verifier(
        spec,
        &circuits,
        &pkx,
        &pky,
        &transcript,
        &attrs,
        &now,
        &doc_type,
        &proof,
    ) {
        eprintln!(
            "verify_mdoc: {} refused by upstream's run_mdoc_verifier: {:?}",
            args[2], e
        );
        std::process::exit(3);
    }
    println!(
        "verify_mdoc: {} ({} bytes) accepted by upstream's run_mdoc_verifier, version {}",
        args[2],
        proof.len(),
        version
    );
}
