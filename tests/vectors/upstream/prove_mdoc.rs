// An mDoc proof made by upstream's prover, for this project's verifier
// (#231): run_mdoc_prover of upstream's crate, module mdoc::v1
// (rust/src/mdoc/runtime/v1/prover.rs), at the interoperability pin
// fde2947a (ADR 0097), on a case directory: mdoc.bin (the credential),
// transcript.bin (the session transcript) and request.txt (pkx, pky,
// now, doc_type, one per line), as tests/vectors/e2_session/ holds them.
//
// Built as an example of upstream's crate with its feature testonly,
// beside verify_mdoc.rs:
//
//     cp tests/vectors/upstream/prove_mdoc.rs upstream/rust/examples/
//     cd upstream/rust
//     cargo run --release -p longfellow-zk --features testonly --example prove_mdoc -- 7 <longfellow-spark>/tests/vectors/e2_session OUT family_name:6a4d75737465726d616e6e
//
// The first argument is the circuit version (7 or 6, one archive per
// number of attributes); the second the case directory; the third the
// proof file to write; then the requested attributes as ID:CBORHEX, at
// least one, under the namespace upstream's own tests use
// (org.iso.18013.5.1 for an mDL, the document type otherwise). The
// randomness is the operating system's, as run_mdoc_prover draws it.
// Exit status 0 when the proof is written; 3 with upstream's error when
// the prover refuses; any other status is a failure of the program.
// The library is not modified.
use longfellow_zk::mdoc::v1::{req_attr, run_mdoc_prover, RequestedAttribute, ZK_SPECS};

fn hex(s: &str) -> Vec<u8> {
    (0..s.len() / 2).map(|i| u8::from_str_radix(&s[2 * i..2 * i + 2], 16).unwrap()).collect()
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() < 5 {
        eprintln!("usage: prove_mdoc <7|6> CASE_DIR PROOF_FILE ID:CBORHEX...");
        std::process::exit(2);
    }
    let version: usize = args[1].parse().expect("the version is 7 or 6");
    let dir = std::path::Path::new(&args[2]);
    let request = std::fs::read_to_string(dir.join("request.txt")).expect("request.txt");
    let field = |k: &str| -> String {
        request
            .lines()
            .find_map(|l| l.strip_prefix(k).and_then(|r| r.strip_prefix(' ')))
            .unwrap_or_else(|| panic!("no {} in request.txt", k))
            .to_string()
    };
    let mdoc = std::fs::read(dir.join("mdoc.bin")).expect("mdoc.bin");
    let transcript = std::fs::read(dir.join("transcript.bin")).expect("transcript.bin");
    let doc_type = field("doc_type");
    let ns = if doc_type.starts_with("org.iso.18013.5.1") {
        "org.iso.18013.5.1".to_string()
    } else {
        doc_type.clone()
    };
    let attrs: Vec<RequestedAttribute> = args[4..]
        .iter()
        .map(|a| {
            let (id, value) = a.split_once(':').expect("an attribute is ID:CBORHEX");
            req_attr(&ns, id, hex(value))
        })
        .collect();
    let spec = ZK_SPECS
        .iter()
        .find(|s| s.version == version && s.num_attributes == attrs.len())
        .expect("a specification with that many attributes at that version");
    let circuits = longfellow_zk::mdoc::artifacts::load_circuit_lfa2(&spec.combined_hash_hex());
    match run_mdoc_prover(
        spec,
        &circuits,
        &mdoc,
        &field("pkx"),
        &field("pky"),
        &transcript,
        &attrs,
        &field("now"),
        &doc_type,
    ) {
        Ok(proof) => {
            std::fs::write(&args[3], &proof).expect("the proof file");
            println!(
                "prove_mdoc: {} ({} bytes) written by upstream's run_mdoc_prover, version {}",
                args[3],
                proof.len(),
                version
            );
        }
        Err(e) => {
            eprintln!("prove_mdoc: refused by upstream's run_mdoc_prover: {:?}", e);
            std::process::exit(3);
        }
    }
}
