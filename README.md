# How fast Smale's mean value constants (1981) approach 4

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** v4  
**Permanent record:** https://mathpreprints.org/PBCNZ.GDTTW  
**Preprint (Zenodo, latest version):** [https://doi.org/10.5281/zenodo.24288566](https://doi.org/10.5281/zenodo.24288566)  
**Preprint (Zenodo, v4):** [https://doi.org/10.5281/zenodo.25549380](https://doi.org/10.5281/zenodo.25549380)  
**Preprint (Zenodo, v3):** [https://doi.org/10.5281/zenodo.25532907](https://doi.org/10.5281/zenodo.25532907)  
**Preprint (Zenodo, v2):** [https://doi.org/10.5281/zenodo.25461700](https://doi.org/10.5281/zenodo.25461700)  
**Preprint (Zenodo, v1.40):** [https://doi.org/10.5281/zenodo.24766237](https://doi.org/10.5281/zenodo.24766237) · **v1.00:** [https://doi.org/10.5281/zenodo.24288567](https://doi.org/10.5281/zenodo.24288567)  
**Expanded version (with further results), v3:** [https://hexagonmath.org/2611.01215](https://hexagonmath.org/2611.01215) · [https://mathpreprints.org/FCFFB.QAYBC](https://mathpreprints.org/FCFFB.QAYBC) · [https://doi.org/10.5281/zenodo.25549696](https://doi.org/10.5281/zenodo.25549696)  
**Lean 4 Formalization (tag `v1.00`):** [https://github.com/david44hello/paper_smale-1981-mean-value-rate/tree/v1.00/lean](https://github.com/david44hello/paper_smale-1981-mean-value-rate/tree/v1.00/lean)  
**Palomar Registration (5 selected results on tag `v1.01`):** [https://palomar-registry.org/entry?id=PALOMAR-2026-11-29-000013&version=1](https://palomar-registry.org/entry?id=PALOMAR-2026-11-29-000013&version=1)  
**Cryptographic Timestamps:** [https://github.com/david44hello/paper_smale-1981-mean-value-rate/tree/main/timestamps](https://github.com/david44hello/paper_smale-1981-mean-value-rate/tree/main/timestamps)

## Summary

For a complex polynomial p of degree d >= 2 with p(0) = 0 and p'(0) != 0, let S(p) be the minimum of |p(c)/(c p'(0))| over the critical points c of p, and let K(d) be the supremum of S(p) over all such p of degree d. In 1981 Smale proved that K(d) <= 4 for every d. It is known that K(d) < 4 for every d, and the author recently proved that K(d) -> 4 as d -> infinity. We prove that K(d) <= G(d) for every d >= 2, where G(d) := inf_{0 < y < 1} (4/y) exp(-mu(y^{1/d})) and mu is the Grötzsch ring function. We show that (4 - G(d)) log d -> 2 pi^2 as d -> infinity, and deduce the closed-form bound K(d) <= G(d) < 4 - 4/log d for every d >= 8; for large d the best earlier upper bound was K(d) < 4 - 2.263/sqrt(d), due to Crane. In a companion paper, the author shows that the true order of 4 - K(d) is (log d)^{-1/2}, up to a factor sqrt(log log log d).

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_smale-1981-mean-value-rate/tree/v1.00/lean (checked with `lake comparator` using `nanoda` 0.4.32; Palomar entry `PALOMAR-2026-11-29-000013` v1 at https://palomar-registry.org/entry?id=PALOMAR-2026-11-29-000013&version=1 registers 5 selected statements, for Theorem 1.1, the elementary upper bound of Corollary 1.2, Table 3, and the limit and the upper bound of Proposition 3.4, on tag https://github.com/david44hello/paper_smale-1981-mean-value-rate/tree/v1.01/lean ). 160 of 257 checked statements are proved unconditionally (including M(d) ≤ 4 − 4/log d for every d ≥ 8, with Table 3, from the proof of Corollary 1.2), and 97 (including Theorem 1.1, Corollary 1.2, and Proposition 3.4) are proved using 5 explicitly declared cited axioms (NIST DLMF 19.9.5 for all three, Betsakos's theorem for Theorem 1.1 and Corollary 1.2, DLMF 19.8.5 mainly for Table 2 and Remark 3.5, and two statements of Jatar and Ng that no result of this paper uses, not formalized in Lean) and two cited facts passed as theorem inputs (the Jordan–Schoenflies theorem and the capacity bound by the leading coefficient, for Theorem 1.1 and Corollary 1.2, not formalized in Lean). 6 of these 97 statements only restate a cited input. The rate in the companion paper is not formalized in Lean.

## Contents

- `paper/Goel_How_fast_Smale_mean_value_constants_1981_approach_4_v4.pdf` — Focused preprint (v4, 14 pages).
- `paper/tex/` — Self-contained LaTeX source (`Goel_How_fast_Smale_mean_value_constants_1981_approach_4_v4.tex`, `sections/`, and `figures/`).
- `paper/expanded/` — Expanded version (v3, 49 pages): `Goel_Expanded_Version_How_fast_Smale_mean_value_constants_1981_approach_4_v3.pdf` and `Goel_Expanded_Version_How_fast_Smale_mean_value_constants_1981_approach_4_v3.tex`. The Lean statements cover its Section 3, not Sections 4 and 5.
- `lean/` — Lean 4 formalization with explicit mathematical hypotheses where indicated (unchanged from tag `v1.01`; tag `v1.00` holds the 257-target standalone snapshot). See `lean/README.md` for details and verification instructions.
- `comparator/` — Independent Lean challenge statements and comparator setup checking `lean/` (unchanged from tag `v1.01`).
- `SHA256SUMS` — SHA-256 checksums of all release files on this commit.

## Rights

- **Manuscript (`paper/`):** Copyright (C) Dave Goel 2026. All rights reserved.
- **Lean 4 formalization and comparator code (`lean/`, `comparator/`):** Copyright (C) Dave Goel 2026. Licensed under the Apache License 2.0; see [`LICENSE`](LICENSE) and [`NOTICE`](NOTICE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_smale-1981-mean-value-rate/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_smale-1981-mean-value-rate/blob/main/timestamps/v2/SHA256SUMS.txt) (395 files: PDF, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-20 20:05:46 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980979** (`2026-12-20 20:49:05 UTC`)
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_smale-1981-mean-value-rate/blob/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_smale-1981-mean-value-rate/blob/main/timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-22 15:48:33 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981196** (`2026-12-22 17:27:13 UTC`)
- **`v4`** — [`timestamps/v4/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_smale-1981-mean-value-rate/blob/main/timestamps/v4/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v4/SHA256SUMS.txt`](https://github.com/david44hello/paper_smale-1981-mean-value-rate/blob/main/timestamps/v4/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 02:27:10 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981263** (`2026-12-23 02:36:44 UTC`)
- **`expanded-v2`** — [`timestamps/expanded-v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_smale-1981-mean-value-rate/blob/main/timestamps/expanded-v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/expanded-v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_smale-1981-mean-value-rate/blob/main/timestamps/expanded-v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-22 20:50:06 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981229** (`2026-12-22 21:34:03 UTC`)
- **`expanded-v3`** — [`timestamps/expanded-v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_smale-1981-mean-value-rate/blob/main/timestamps/expanded-v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/expanded-v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_smale-1981-mean-value-rate/blob/main/timestamps/expanded-v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 02:54:50 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981266** (`2026-12-23 03:27:48 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
