---
title: "Gyre Bridge"
subtitle: "Verifiable approval evidence for threshold ML-DSA certificate issuance"
date: "Research implementation · December 2026"
---

## Result

A certificate can pass ordinary signature verification without showing who approved it. We built a four-process issuer that preserves standard ML-DSA-65 certificates and supplies three independently checkable approval signatures alongside each one. A relying party can verify those approvals locally. If two accepted candidates in the same slot have different approval commitments, a deterministic extractor identifies two common verification keys and returns four signatures. A recipient can check this report without either certificate, its subject name or its public key contents, given the issuer and roster pins.

The central result is **wire completeness**. Lean checks that for every such pair accepted by our executable candidate predicate, the extractor produces a report, parsing the serialized report recovers it, and the independent report predicate accepts it. A second theorem connects certificate approvals to the exact software artifact checked with the embedded leaf key. This combines a proof about all accepted inputs with a runnable implementation. The tests supply evidence about the implementation, including ordinary X.509 interoperability.

## The distinction that matters

Three parties approving the same bytes and three parties contributing secret shares are different statements. Our receipts record approval. They do not prove that those parties supplied the shares that produced a particular signature. An ordinary verifier sees one ML-DSA-65 issuer public key and a conventional certificate signature.

An equally important distinction is between a second signature and a second decision. ML-DSA can sign identical bytes with different randomness. The system compares commitments to the to-be-signed certificate bytes (TBS). A retransmission with another valid signature and another quorum consequently produces no conflict report. A changed serial number changes the TBS, even when the public key is identical. The application must determine which requests are mutually exclusive.

## Trust and scope

The verifier takes a fixed ordered roster of four pairwise distinct ML-DSA-87 public keys, one ML-DSA-65 issuer key and a one-byte slot. The demo reserves slot 0 for the single root and slot 1 for the single leaf of a fresh issuance session. Signers remember their first choice per slot and allow retries for identical bytes. The roster and issuer are fresh every run. Reusing this slot convention for a general CA would incorrectly treat legitimate new certificates as conflicts. A deployment would need authenticated, durable request identifiers, explicit authorization, epoch management and rollback-resistant state.

\newpage

## Protocol

1. Four child processes generate their own Gyre identities, link seeds and session randomness. They exchange public setup data through the coordinator. Each member keeps its share locally after dealerless generation. The coordinator routes frames and retains the public sharing. The example runs on one host, under one OS account, with no hardware or administrative isolation.
2. The host builds a certificate template and sends its TBS bytes for threshold signing. Workers 0, 1 and 2 approve the root. Workers 0, 1 and 3 approve the leaf. The Rust driver also presents each approver with a changed request in its occupied slot and checks refusal. A separate two-approval request must end in the coordinator's Failed event.
3. For issuer bytes $K$, slot $s$ and message $M$, the approval commitment is $D = \mathrm{SHAKE256}(K \Vert s \Vert M, 64)$, with output length in bytes. The ML-DSA-87 context is ASCII GB2, the slot byte, and the first 32 output bytes of SHAKE256 on $K$. The two fixed-size fields preceding $M$ are 1,952 bytes and one byte. Each worker signs $D$ with its own identity through Gyre's host signing interface. Each approval record contains its one-byte index followed by 4,627 signature bytes. Ordering and lengths are fixed.
4. The host replaces the template signature with the Gyre signature, verifies it and signs a file with an ephemeral leaf key. The pipeline checks the staged directory before moving it into place. The generated evidence contains public material only.

## The checked predicates

**Candidate acceptance.** The checker rejects a repeated member key, a malformed roster, an invalid quorum layout, a receipt that fails verification and a certificate whose signature, TBS or envelope differs from the checked bytes. The four allowed patterns of sorted receipt indices correspond to four possible omitted members. Given the pinned issuer key, the checker constructs its standard SubjectPublicKeyInfo encoding and calls the RFC 9881 verification model.

**Bundle acceptance.** `Chain.bundle_sound` derives two accepted certificate envelopes with valid FIPS 204 signatures and three checked approvals each. The embedded root key matches the pinned issuer. The leaf TBS contains the subject public key used to verify the exact artifact supplied by the caller. The parser handles the versioned v3 layout used here. OpenSSL separately performs strict certificate path checking at a fixed validation instant. The Lean theorem does not cover PKIX policy, trust-anchor selection, revocation, host names or the wall clock.

\newpage

## Constructive evidence

Let $U = \{0,1,2,3\}$. An accepted quorum omits exactly one index. If the two omissions are $a,b$, the common set is $U$ with $a$ and $b$ removed. It contains three members if $a=b$ and two otherwise. The extractor takes the first two remaining indices in order. This bound is tight. The shipped synthetic pair omits 3 and 2 respectively, leaving exactly 0 and 1.

| Checked result | Consequence |
|---|---|
| Witness.extract_sound | Two distinct public keys have verifying receipts on both candidates. |
| Witness.agreement | If all but at most one index satisfy the stated consistency premise, the two accepted TBS strings are equal. |
| Witness.report_complete | Different commitments yield an accepted report. |
| Witness.report_sound | An accepted report has two distinct keys, distinct commitments and four verifying signatures. |
| Witness.no_report_same_message | Identical TBS bytes cannot generate a report. |
| wire_complete | The extractor's output survives encoding and decoding and verifies. |

The argument uses exact verifier results. It does not infer that a person signed, prove signature unforgeability or assume an injective hash. The CLI refuses to conclude agreement if messages differ but the commitments compare equal. The consistency condition in the agreement theorem is a premise about witnessed choices. A worker's in-memory policy alone does not establish that premise for arbitrary external inputs.

### Standalone binary report

| Half-open byte range | Value |
|---|---|
| [0, 2) | Two zero-based member indices |
| [2, 130) | Two 64-byte commitments |
| [130, 4,757) | First member, left commitment |
| [4,757, 9,384) | First member, right commitment |
| [9,384, 14,011) | Second member, left commitment |
| [14,011, 18,638) | Second member, right commitment |

The report costs 18,638 bytes versus 27,768 bytes for two approval sidecars, saving 9,130 bytes (32.9%). Both measurements exclude the shared pins. A standalone report establishes the four verification results. Checking that two specific certificates were valid requires the original candidates. A commitment may be recognizable by someone who already knows a likely message. Omitting the certificate is no guarantee of confidentiality.

\newpage

## Experiments and controls

The packaged run uses real Gyre dealerless generation and threshold signing for both certificates. The root and leaf TBS lengths were 2,224 and 2,208 bytes. Each signature was 3,309 bytes. The Rust driver checks each signature using the ml-dsa, fips204 and aws-lc-rs crates. Python checks the assembled certificates. OpenSSL verifies the chain and artifact. The native Lean executable accepts the complete bundle with the repository's Wire.lean as its external input. A second Lean execution checks DER decoding and altered inputs.

The conflict experiment deliberately uses separate disposable keys to create labeled fixtures. These are authorized test approvals for two messages in the same slot. They do not demonstrate a fork by honest Gyre workers. A and B differ in serial number. C repeats A's TBS with fresh signature randomness. Each has four possible approval subsets.

| Test | Observed outcome |
|---|---|
| Ordered quorum pairs | All 16 native reports matched the Python bytes |
| Same TBS, changed signature and quorum | No report |
| Pinned release substitutions | 10 rejected |
| Python report mutations or incorrect pins and slots | 16 rejected |
| Wrong approval slot, altered report or malformed receipt sets | Rejected by the Lean CLI |

For the finite quorum combinations the two implementations agreed on every byte. The general theorem covers arbitrary accepted inputs. Lean reported only its standard axioms for the new results. This does not verify compilation, I/O, OS isolation or the Rust distributed algorithm. The separate Compose.lean theorem concerns successful *modeled* signing with a consistent generated key. It is not a refinement proof from Gyre machine code.

## Relation to prior work

[Witness cosigning](https://ieeexplore.ieee.org/abstract/document/7546521/), [transparency log trust policies](https://c2sp.org/tlog-policy) and [BFT protocol forensics](https://arxiv.org/abs/2010.06785) provide precedents for collective authorization and extractable evidence. The contribution claimed here is the concrete composition, executable predicate, proof of extraction through a fixed binary format, and differential tests. We make no priority claim for quorum intersection, witness signing or a new cryptographic primitive.

The source baseline is Anthropic crypto-notes, commit `a9d52cd52f439085d5bcb306a8c318cd258878e9`, notes 000001 and 000014. Selected Rust and Lean modules retain the MIT notice. The workspace was reduced and the original harness seed logging removed. Gyre's protocol source is unchanged. For the extra modeled signing proof, compose.sh uses Mathlib commit `d13f23b723b8a846827a245b89c10fc7d3f11612`. We used cached dependencies from that revision. The automatic download branch was not exercised.
