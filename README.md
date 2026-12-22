# Gyre Bridge

A research prototype linking threshold ML-DSA-65 issuance, X.509 certificates, a Lean verification gate and a signed software artifact.

## Reproduce the result

Run the following commands from this directory on Linux. Use a disposable workspace. Never install the included root as a system trust anchor. All keys and certificates are experimental.

| Command | What it does | Requirements |
|---|---|---|
| `bash verify.sh` | Checks the stored public evidence and runs mutation tests | OpenSSL 3.5 with ML-DSA, Lean and Lake 4.34.1, Bash, cmp |
| `bash demo.sh new-run` | Builds the Rust signer, creates a fresh chain in a new directory and runs verification | Above plus Rust 1.99.1, Cargo, C build tools, Python 3.12 with cryptography 50.0.0 and access to Cargo dependencies |
| `bash compose.sh` | Builds the additional proof using the upstream ML-DSA correctness theorem | Lean and Lake 4.34.1, Git, Mathlib cache access and several GB free |

The first command runs offline after installing the tools. The Lean version is pinned in lean-toolchain. For the full proof, compose.sh uses Mathlib commit d13f23b723b8a846827a245b89c10fc7d3f11612. Set MATHLIB to an absolute path to an existing checkout with its cache populated to avoid cloning. This run used the pinned source archive and preloaded cache because Git transport was unavailable. The automatic Git download branch was not tested here. The supplied Rust workspace includes the sources needed for the example, not the upstream project's complete test suite.

## Observed behavior

Four simulated members ran dealerless key generation in one Rust process. For each certificate, exactly three members approved the to-be-signed bytes. A separate two-approval request returned the coordinator's Failed event and no signature. That negative control is one observed behavior, not a proof of threshold security.

| Signed object | Bytes signed | Signature bytes | Result |
|---|---:|---:|---|
| Root certificate | 2,224 | 3,309 | Accepted |
| Leaf certificate | 2,208 | 3,309 | Accepted |
| Example artifact | 46 | 3,309 | Accepted |

The Rust harness checks each certificate signature with ml-dsa, fips204 and aws-lc-rs, then changes the message and checks refusal. Python creates X.509 templates with an unrelated disposable key, replaces the placeholder signatures and verifies the results with the actual issuer public key. The ordinary leaf key signs the artifact. OpenSSL checks the chain with strict validation, the root self-signature and a fixed validation instant (Unix 1790000000) for reproducibility. The Lean replay checks both DER envelopes, extracts the leaf public key and verifies the artifact. Tests reject changed signatures, trailing bytes, inconsistent TBS files and a changed artifact.

The evidence directory contains public data. The results directory contains separate transcripts for replay, proof checking and fresh issuance. New runs generate different keys and serial numbers. The supplied SPKI and root are local demonstration trust inputs. Pin the issuer separately in any independent experiment. The included checksums detect accidental changes only.

## What the Lean kernel checked

| File and theorem | Scope |
|---|---|
| Bridge.lean · bridge | For ML-DSA-44, 65 and 87, a correctly wrapped signature on an encodable value yields exactly the raw FIPS 204 verifier result, including refusal or absence of a result. |
| Gate.lean · release_iff | Acceptance is equivalent to decoding and re-encoding the intended bytes, exact equality of the encoded envelope and successful raw verification. |
| Gate.lean · unique_der | For a fixed algorithm, key, message and signature, two accepted certificate encodings coincide. |
| Gate.lean · bytes_sound | For any four byte inputs accepted by checkSigned, the issuer SPKI decodes to a key, the signature vector contains exactly the supplied bytes, the wrapped value encodes to the supplied DER, and FIPS 204 verifies the supplied TBS bytes. |
| Compose.lean · sign_verify | For a key package expanding to a FIPS-generated key pair, successful modeled RFC 9881 signing implies successful modeled verification. This composes with the upstream Verify_Sign theorem. |

Lean reports only propext, Classical.choice and Quot.sound for these results. Replay.lean executes the checked gate with Lean's evaluator. Concrete file checks are runtime observations. The generic proofs are kernel checked.

## Boundary of the result

The gate is an independent check after issuance. Candidate files exist before validation. The proofs do not establish correct implementation of Gyre, secrecy, unforgeability, secure randomness, independent authorization, side-channel resistance, signature generation termination, compiler correctness or full RFC 5280 policy. The model signing theorem assumes an ordinary generated key and successful signing. There is no assumption in bytes_sound that the signer used this model. Two distinct processes could supply the same candidate and the gate would check the same bytes.

All parties share a process and a harness randomness source. There is no independent network, secure storage, guaranteed erasure, revocation infrastructure or production authorization service. The replay expects this example's versioned certificate layout. The signing harness is for local demonstration only.

## Source and changes

Based on [Anthropic crypto-notes](https://github.com/anthropics/crypto-notes/tree/a9d52cd52f439085d5bcb306a8c318cd258878e9), under the included MIT license. Standards and Theorems contain selected original Lean modules from note 000014. The rust directory is a subset of note 000001's Gyre and common crates. The workspace and lockfile were reduced, the example's testing feature dependency removed, harness seed printing and seed overrides removed, and the network harness adapted to limit actual approvals and check the below-threshold event. The original protocol source in gyre/src is unchanged. New work includes the issuer example, Python certificate integration, proof files at the project root, replay, checks and evidence. No priority or novelty claim is made.
