# Gyre Bridge · witnessed ML-DSA issuance

A local research repository with four signer processes, a Lean certificate and artifact checker, and transferable evidence of inconsistent approvals. Read [the research note](PAPER.md) for the claims and assumptions. Do not install the experimental root into a trust store.

## Verify the shipped release

From the repository root on Linux, run the following with Lean and Lake 4.34.1, a C toolchain, Bash, GNU coreutils and OpenSSL 3.5 with ML-DSA support. The base proofs need no Mathlib or network.

```bash
bash verify.sh
.lake/build/bin/jury evidence/members evidence/issuer.raw bundle evidence Wire.lean
```

The artifact is the exact source of the wire proof. The two paths before the action are the ordered member roster and issuer public key. The example supplies both for reproducibility. In an actual audit, obtain them independently and pass those trusted paths to the checker. A directory cannot establish its own trustworthiness.

## Issue a fresh chain

Use Rust 1.99.1, Cargo, Python 3.12 with cryptography 50.0.0 and the tools above. The first Rust build needs the locked crates or a populated Cargo cache. Run from the repository root. The destination must be new.

```bash
bash demo.sh run-example Wire.lean
bash test.sh
```

The optional second argument to demo.sh selects a local file. The bundle contains a public copy. The program signs once with a new ordinary leaf key, verifies the output and exits. The CA signs both certificates through Gyre. No private keys are saved. The test suite checks stored evidence and creates fresh synthetic double approvals. It does not require the Rust build. For the additional upstream mathematical signing theorem use `bash compose.sh` with the Mathlib checkout described in PAPER.md.

## Inspect a conflict offline

The conflict directory uses disposable, deliberately inconsistent test signers. The example verifies the two candidates, extracts evidence and checks that evidence with two implementations. Use a fresh output path.

```bash
lake build jury
jury=.lake/build/bin/jury
"$jury" conflict/members conflict/issuer.raw 1 compare conflict/A3 conflict/B2 run-report.bin
cmp run-report.bin conflict/report.bin
"$jury" conflict/members conflict/issuer.raw 1 audit run-report.bin
python3 audit.py conflict/members conflict/issuer.raw 1 run-report.bin
"$jury" conflict/members conflict/issuer.raw 1 compare conflict/A3 conflict/C2 run-retry.bin
```

The last comparison reports the same TBS and creates no file. Suffixes indicate the omitted zero-based member. The certificate format stays standard. The separate approval files are required by the enhanced checker. OpenSSL alone does not enforce the approval policy.

## Source map

| Location | Role |
|---|---|
| rust/gyre/examples/process.rs | Coordinator, bounded pipe frames, four ephemeral workers and a two-approval negative control |
| issue.py, demo.sh | Certificate assembly, leaf signing and staged publication |
| Bridge.lean, Gate.lean, Compose.lean | FIPS 204 and RFC 9881 correspondence, envelope and modeled signing proofs |
| Witness.lean, Report.lean, Wire.lean | Receipt policy, extraction and serialized report proof |
| Chain.lean, Check.lean | Bundle theorem and native command line |
| audit.py, test_reports.py, test_bundle.py | Independent verifier and regression experiments |
| evidence, conflict, results | Public release, synthetic conflict fixtures and execution logs |

The initial commit retains the earlier single-process experiment. Its issuer example and support module remain as reference code. The default demo uses the new process example. Selected Anthropic source is distributed under LICENSE-MIT. See PAPER.md for provenance and modifications.

## Reproduction notes

The research note is included as GyreBridge.pdf. Rebuild with Pandoc and WeasyPrint using `bash render.sh`. The result logs are from a clean local clone with cached Cargo crates and Mathlib sources. Absolute checkout paths were shortened. Run `sha256sum -c SHA256SUMS` to check the shipped snapshot before modifying it. The manifest covers tracked files other than itself. It is an integrity convenience, not independent authentication.

The ZIP contains a checked-out local Git repository. Some archive tools omit hidden directories. If that happens, recover the identical history with `git clone GyreBridge.bundle restored` from the extracted top-level folder. No remote hosting is required.
