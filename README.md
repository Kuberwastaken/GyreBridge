# Gyre Bridge

**Witnessed post-quantum certificate issuance with a machine-checked verification path.** Four local workers generate a shared issuer key. Three authorize each certificate. Their individual signatures let an offline auditor check who approved the certificate bytes, even though the ordinary X.509 certificate carries a single issuer signature.

[Website](docs/index.html) · [Field guide](docs/guide.html) · [Research note](PAPER.md) · [PDF](GyreBridge.pdf) · [Test transcript](results/portable.txt)

## Start here

Open `docs/index.html` in a browser. There is no server or build step. Verify the example, flip one byte and verify again. The browser checks nine signatures against bundled examples with Noble. Use the native CLI for the full Lean predicate and your own trust inputs. The two verification routes have different scopes.

For the compiled workflow use a Linux x86-64 host with glibc 2.39 or newer, Bash, GNU coreutils and an executable temporary directory. Run these commands from the repository root. No Lean, Cargo, npm or Python installation is required for this path.

```bash
./gyre verify
./gyre audit
./gyre test
./gyre demo run-example Wire.lean
```

The demo needs a fresh output path. It publishes a local directory containing the public keys, signed certificates, receipts and **a copy of the selected file**. Use disposable inputs. No test root belongs in a system trust store. Compare a bundle with independently authenticated pins before trusting it. The example includes its own pins for reproducibility.

The ZIP contains a local Git checkout on `main`. If an archive tool drops executable bits, run `chmod +x gyre bin/linux-x86_64/*`. The alternative Git bundle preserves history and executable file modes. Clone it with `git clone GyreBridge.bundle GyreBridge` and change into the new directory. Neither delivery requires a hosting account.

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

The research note is included as GyreBridge.pdf. Rebuild with Pandoc and WeasyPrint using `bash render.sh`. The source result logs are from a clean local clone with cached Cargo crates and Mathlib sources. See results/portable.txt for the compiled release checks and results/site.txt for the desktop and mobile browser runs. Absolute checkout paths were shortened. Run `sha256sum -c SHA256SUMS` to check the shipped snapshot before modifying it. The manifest covers tracked files other than itself. It is an integrity convenience, not independent authentication.


## Maintenance

Build the portable tools from a fresh Python 3.12 virtual environment with the pinned requirements in packaging/requirements.txt, Lean 4.34.1 and Rust 1.99.1. Run `bash packaging/build.sh` on Linux x86-64. PyInstaller packages the Python commands and runtime into helper. The Lean verifier and replay and the Rust worker driver are native executables. Licenses are collected under licenses/.

To rebuild the website's browser checks, run `npm ci --prefix web --ignore-scripts` followed by `node web/build.mjs` with Node 24. Regenerate the illustration and download files with `python3 web/knot.py` and `python3 web/export.py`. To run the browser smoke tests, install Python Playwright with Chromium and run `python3 web/test_site.py`. The optional CHROMIUM environment variable selects an existing browser executable. The tests use a loopback HTTP server and file URLs. For manual preview use `python3 -m http.server 8000 --bind 127.0.0.1 --directory docs`.
