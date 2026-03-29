# LQ-1 Mechanized Security Proofs

Mechanized proofs in [EasyCrypt](https://github.com/EasyCrypt/easycrypt) for the LQ-1 post-quantum blockchain protocol, verified with Z3 4.8.12 and Alt-Ergo 2.4.3.

These proofs accompany:

- **Sublinear Signature Set Verification: A New Primitive for Post-Quantum Consensus** — Pavisanker, Lahara Protocol Foundation, 2026
- **LQ-1 Protocol Security Analysis: Composition Theorems, Execution Equivalence, and End-to-End Cryptographic Reduction** — Pavisanker, Lahara Protocol Foundation, 2026

## What Is Proved

### Theorem 6.3 — BFT Soundness (`theorem63/`)

SSSV soundness in the BFT setting: an adversary controlling < n/3 validators cannot produce a quorum certificate that passes SSSV verification without holding ≥ 2n/3 valid signatures, except with probability ≤ 2^(−k) + negl(λ).

| File | Contents |
|------|----------|
| `theorem63.ec` | Main theorem statement and proof composition |
| `theorem63/lemma1.ec` | Commitment binding under SHA3-256 collision resistance |
| `theorem63/lemma1_standalone.ec` | Self-contained variant of Lemma 1 |
| `theorem63/lemma2.ec` | Sampling uniformity via Fiat-Shamir in ROM |
| `theorem63/lemma3.ec` | Bitfield integrity and threshold enforcement |
| `theorem63/lemma4.ec` | Soundness composition — final reduction |

### Theorem 4 — ORCA Serializability (`theorem4/`)

ORCA parallel execution produces states identical to sequential execution for any block with correct read/write declarations.

| File | Contents |
|------|----------|
| `theorem4/orca.ec` | Conflict symmetry, batch independence, serializability, parallel correctness |

### UC Security Foundation (`uc/`)

Ideal functionality definitions and equivalence lemmas toward a full UC proof.

| File | Contents |
|------|----------|
| `uc/uc_bft.ec` | F_BFT ideal functionality definition |
| `uc/uc_module.ec` | FBFT and LQ1 module definitions, submit/finalize equivalence lemmas, safety invariants |

## Verification

### Requirements

- [EasyCrypt](https://github.com/EasyCrypt/easycrypt)
- [Z3](https://github.com/Z3Prover/z3) 4.8.12
- [Alt-Ergo](https://alt-ergo.ocamlpro.com/) 2.4.3

### Checking Proofs

```bash
# Verify all files
easycrypt theorem63.ec
easycrypt theorem63/lemma1.ec
easycrypt theorem63/lemma2.ec
easycrypt theorem63/lemma3.ec
easycrypt theorem63/lemma4.ec
easycrypt theorem4/orca.ec
easycrypt uc/uc_bft.ec
easycrypt uc/uc_module.ec
```

All proofs should complete without errors or admitted lemmas.

## License

MIT

## Contact

Pavisanker — pavi@lq1.org | [Lahara Protocol Foundation](https://github.com/LaharadevLQ1)
