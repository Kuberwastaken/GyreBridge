# Gyre Bridge

**Witnessed post-quantum certificate issuance with a machine-checked verification path.** Four local workers generate a shared issuer key. Three authorize each certificate. Their individual signatures let an offline auditor check who approved the certificate bytes, even though the ordinary X.509 certificate carries a single issuer signature.

[Website](docs/index.html) · [Field guide](docs/guide.html) · [Research note](PAPER.md) · [PDF](GyreBridge.pdf) · [Test transcript](results/portable.txt)

## Start here

Clone the repository and work from its root.

```bash
git clone https://github.com/Kuberwastaken/GyreBridge.git
cd GyreBridge
```

Open `docs/index.html` in a browser. There is no server or build step. Verify the example, flip one byte and verify again. The browser checks nine signatures against bundled examples with Noble. Use the native CLI for the full Lean predicate and your own trust inputs. The two verification routes have different scopes.

For the compiled workflow use a Linux x86-64 host with glibc 2.39 or newer, Bash, GNU coreutils and an executable temporary directory. Run these commands from the repository root. No Lean, Cargo, npm or Python installation is required for this path.

```bash
./gyre verify
./gyre audit
./gyre test
./gyre demo run-example Wire.lean
```

The demo needs a fresh output path. It publishes a local directory containing the public keys, signed certificates, receipts and **a copy of the selected file**. Use disposable inputs. No test root belongs in a system trust store. Compare a bundle with independently authenticated pins before trusting it. The example includes its own pins for reproducibility.

A clone keeps the executable bits on `gyre` and `bin/linux-x86_64/*`. The only archive in the tree is `docs/downloads/GyreBridge-Verify.zip`, the small Linux verification download the website links to; it is not a copy of the repository.

## What to look for

- `evidence/` contains a four-worker run signing the source of the wire proof. The certificate signatures use ML-DSA-65. Each certificate is accompanied by three separate ML-DSA-87 approvals.
- `conflict/` contains intentionally inconsistent synthetic fixtures. The proof of conflict is 18,638 bytes. The two common keys verify four signatures over two distinct commitments. The report cannot identify human operators or prove share contribution.
- `Chain.bundle_sound` connects accepted certificate and approval bytes to the artifact signature. `wire_complete` covers extraction and serialization. The compiled executable, Rust implementation, secret handling, identity provisioning, PKIX policy and hardware are outside these proofs.
- `docs/` contains the static site with relative paths, local fonts, real example checks and a small Linux verification download. The optional GitHub Pages source is `main` / `docs`. No remote deployment is configured.

## Source workflow

### Verify with OpenSSL and Lean

From the repository root on Linux, run the following with Lean and Lake 4.34.1, a C toolchain, Bash, GNU coreutils and OpenSSL 3.5 with ML-DSA support. The base proofs need no Mathlib or network.

```bash
bash verify.sh
.lake/build/bin/jury evidence/members evidence/issuer.raw bundle evidence Wire.lean
```

The artifact is the exact source of the wire proof. The two paths before the action are the ordered member roster and issuer public key. The example supplies both for reproducibility. In an actual audit, obtain them independently and pass those trusted paths to the checker. A directory cannot establish its own trustworthiness.

### Issue a fresh chain

Use Rust 1.99.1, Cargo, Python 3.12 with cryptography 50.0.0 and the tools above. The first Rust build needs the locked crates or a populated Cargo cache. Run from the repository root. The destination must be new.

```bash
bash demo.sh run-source Wire.lean
bash test.sh
```

The optional second argument to demo.sh selects a local file. The bundle contains a public copy. The program signs once with a new ordinary leaf key, verifies the output and exits. The CA signs both certificates through Gyre. No private keys are saved. The test suite checks stored evidence and creates fresh synthetic double approvals. It does not require the Rust build. For the additional upstream mathematical signing theorem use `bash compose.sh` with the Mathlib checkout described in PAPER.md.

### Inspect a conflict offline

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

Every path a reader is likely to want, and when to open it. All paths are from the repository root.

### Top level

| Location | Role |
|---|---|
| README.md | This file. |
| PAPER.md | The research note: the protocol, the proof boundary, provenance and modifications. Read it before citing any theorem. |
| GyreBridge.pdf | The same note as a PDF. |
| paper.html, paper.css, render.sh | The Pandoc template and stylesheet for that PDF, and the script that rebuilds it. |
| gyre | Dispatcher for the portable Linux x86-64 release: verify, audit, test, demo, jury. |
| demo.sh, issue.py | Issue a fresh chain: four workers, two threshold certificate signatures, leaf signing and staged publication. |
| verify.sh | OpenSSL and Lean checks over evidence/. |
| test.sh | The offline regression suite: verify.sh, both Python experiments and the native audit. |
| compose.sh | The optional Mathlib signing proof, against a pinned Mathlib commit. |
| audit.py | Independent receipt and report verification in Python, sharing no code with the Lean checker. |
| test_bundle.py | Bundle substitution experiments against the packaged pins, run on copies. |
| test_reports.py | Controlled double approvals from disposable keys, asserting the rejections. |
| lakefile.toml, lake-manifest.json, lean-toolchain | Lean targets and the pinned toolchain, Lean 4.34.1. |
| LICENSE-MIT | The MIT licence, copyright Kuber Mehta. The upstream notice for the derived files is in NOTICE. |
| SHA256SUMS | Hashes of every tracked file except itself. |
| .gitignore | Build outputs, virtual environments and demo directories. |

### Proof modules

| Location | Role |
|---|---|
| Bridge.lean | FIPS 204 and RFC 9881 correspondence, including the octets round trip the envelope rests on. |
| Gate.lean | The release predicate over a typed issuer key and the intended TBS bytes. |
| Compose.lean | End-to-end correctness for a key package that expands to a generated FIPS key. Needs Mathlib. |
| Witness.lean | Roster, receipt policy and the quorum facts the bundle theorem uses. |
| Report.lean | The conflict report structure. |
| Wire.lean | Serialization of that report, with completeness against the parser. |
| Chain.lean | The bundle theorem from accepted certificate and approval bytes to the artifact signature. |
| Check.lean | The native command line, built as `jury`. |
| Replay.lean | Replays the stored release from its bytes: both certificates, the artifact and every rejection. Built as `replay`. |
| Theorems/Fips204/Correctness.lean | Signatures made with a generated key are accepted, FIPS 204 section 6.3. |
| Theorems/Fips204/Ring.lean | The rings of FIPS 204 and the number-theoretic transform, in Mathlib. |
| Theorems/Fips204/ | The two Mathlib-backed theorems, signing correctness and the ring facts it needs. |

### Standards

| Location | Role |
|---|---|
| Standards/Basic.lean, Standards/Field.lean | Definitions the documents share, and prime fields. |
| Standards/Fips180.lean | FIPS 180-4, the Secure Hash Standard. |
| Standards/Fips202.lean | FIPS 202, SHA-3. |
| Standards/Fips204.lean | FIPS 204, ML-DSA. |
| Standards/Fips204/Lemmas/ | Bits, encoding, hints, limits, NTT, norm, packing, rounding and sampling lemmas over that text. |
| Standards/Pseudocode.lean | The pseudocode notation of FIPS 203, 204 and 205, and its lemmas. |
| Standards/Pkix.lean | The PKIX structures that carry keys and signatures. |
| Standards/Rfc8017.lean | PKCS #1 version 2.2. |
| Standards/Rfc9881.lean | The ML-DSA algorithm identifiers of RFC 9881. |
| Standards/X690.lean | DER encoding rules. |
| Standards/Basic/*.lean, Standards/*/Fast.lean | Lemmas and bit helpers, and the executable hashes and ML-DSA the checker runs. |

### Rust

| Location | Role |
|---|---|
| rust/gyre/src/ | The protocol: committees and stored shares, dealing, products, the batched check, the lock, signing, opening a fresh key and resharing. |
| rust/gyre/src/coordinator.rs, rust/gyre/src/conduct.rs | An honest coordinator, and its replay of a disclosed batch. Safety does not rest on this code. |
| rust/gyre/examples/process.rs | Coordinator, bounded pipe frames, four ephemeral workers and a two-approval negative control. |
| rust/gyre/examples/issuer.rs | The earlier single-process issuer experiment. |
| rust/common/mldsa/ | ML-DSA for the three parameter sets, with the ring, samplers, rounding, hints and encodings laid open. |
| rust/common/kem/ | ML-KEM-768 and ML-KEM-1024 on bytes. |
| rust/common/ct/ | Markers that let Valgrind report a branch or an address that depends on a secret. |
| rust/common/harness/ | Verifiers, the message meter, benchmark rows and seeds shared by tests and examples. |
| rust/Cargo.toml, rust/Cargo.lock | Workspace pins for the crates above. |

### Site (docs/ and web/)

| Location | Role |
|---|---|
| docs/index.html | The site: verify the example, flip one byte, compare two decisions, then the protocol, pins, proofs, limits and downloads. |
| docs/guide.html | The field guide: quick start, trust inputs, issuance, approval records, what Lean establishes, what remains outside it, rebuild and troubleshooting. |
| docs/assets/site.css, docs/assets/site.js | Layout, type and the menu. Local fonts only. |
| docs/assets/verifier.js | The browser verifier, built from the same public files the native tests use. Nine signature checks with Noble. |
| docs/assets/knot.svg, docs/assets/mark.svg | The trefoil mark and the header mark. |
| docs/assets/*-license.txt | Licences for the bundled fonts and Noble. |
| docs/downloads/ | What the page hands out: the verification kit zip, the PDF, Wire.lean, report.bin and SHA256SUMS.txt for those four. |
| docs/.nojekyll | Keeps Pages from running Jekyll over the directory. |
| web/verify.js | The checks the browser runs. |
| web/build.mjs | Bundles web/verify.js and the fixtures into docs/assets/verifier.js. |
| web/package.json, web/package-lock.json | esbuild, @noble/hashes and @noble/post-quantum, pinned. |
| web/export.py | Regenerates docs/downloads. |
| web/knot.py | Draws the trefoil mark as vector linework. |
| web/test_site.py | Playwright smoke tests over a loopback server and file URLs, at desktop and mobile widths. |

### Release artifacts and packaging (evidence/, conflict/, results/, bin/, licenses/, packaging/)

| Location | Role |
|---|---|
| evidence/ | A four-worker run signing the source of the wire proof: members, issuer key, root and leaf certificates with their TBS, signatures and votes, and the signed artifact. |
| conflict/ | Disposable, deliberately inconsistent signers A3, B2 and C2, with their TBS, signatures and votes, and the report the audit extracts. |
| results/ | Transcripts: portable.txt, tests.txt, proofs.txt, fresh.txt and site.txt. |
| bin/linux-x86_64/ | The prebuilt release: jury and replay from Lean, process from Rust, helper from PyInstaller. |
| licenses/ | Licences collected from Lean, the Rust crates, Python, cffi and OpenSSL. |
| packaging/ | build.sh rebuilds bin/ from source, helper.py dispatches the frozen Python commands, requirements.txt pins them. |

The initial commit retains the earlier single-process experiment. Its issuer example and support module remain as reference code. The default demo uses the new process example. The selected Anthropic source stays under the MIT licence, with its copyright notice in NOTICE; LICENSE-MIT carries Kuber Mehta's copyright. See PAPER.md for provenance and modifications.

## Reproduction notes

The research note is included as GyreBridge.pdf. Rebuild with Pandoc and WeasyPrint using `bash render.sh`. The source result logs are from a clean local clone with cached Cargo crates and Mathlib sources. See results/portable.txt for the compiled release checks and results/site.txt for the desktop and mobile browser runs. Absolute checkout paths were shortened. Run `sha256sum -c SHA256SUMS` to check the shipped snapshot before modifying it. The manifest covers tracked files other than itself. It is an integrity convenience, not independent authentication.


## Maintenance

Build the portable tools from a fresh Python 3.12 virtual environment with the pinned requirements in packaging/requirements.txt, Lean 4.34.1 and Rust 1.99.1. Run `bash packaging/build.sh` on Linux x86-64. PyInstaller packages the Python commands and runtime into helper. The Lean verifier and replay and the Rust worker driver are native executables. Licenses are collected under licenses/.

To rebuild the website's browser checks, run `npm ci --prefix web --ignore-scripts` followed by `node web/build.mjs` with Node 24. Regenerate the illustration and download files with `python3 web/knot.py` and `python3 web/export.py`. To run the browser smoke tests, install Python Playwright with Chromium and run `python3 web/test_site.py`. The optional CHROMIUM environment variable selects an existing browser executable. The tests use a loopback HTTP server and file URLs. For manual preview use `python3 -m http.server 8000 --bind 127.0.0.1 --directory docs`.
