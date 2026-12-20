# How fast Smale's mean value constants (1981) approach 4

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Current Version (Focused Preprint):** v2 (December 20, 2026; Lean wording standardized, mathematics, figures, and Lean source unchanged from v1.40)  
**First Version:** November 12, 2026 (first public Zenodo release: v1.00, November 27, 2026, 13:26 UTC)  
**Preprint (Zenodo, latest version):** [https://doi.org/10.5281/zenodo.24288566](https://doi.org/10.5281/zenodo.24288566)  
**Preprint (Zenodo, v2):** [https://doi.org/10.5281/zenodo.25461700](https://doi.org/10.5281/zenodo.25461700)  
**Preprint (Zenodo, v1.40):** [https://doi.org/10.5281/zenodo.24766237](https://doi.org/10.5281/zenodo.24766237) · **v1.00:** [https://doi.org/10.5281/zenodo.24288567](https://doi.org/10.5281/zenodo.24288567)  
**Expanded Version (with further results):** [https://hexagonmath.org/2611.01215](https://hexagonmath.org/2611.01215)  
**Lean 4 Formalization (tag `v1.00`):** [https://github.com/david44hello/paper_smale-1981-mean-value-rate/tree/v1.00/lean](https://github.com/david44hello/paper_smale-1981-mean-value-rate/tree/v1.00/lean)  
**Palomar Registration (5 selected results on tag `v1.01`):** [https://palomar-registry.org/entry?id=PALOMAR-2026-11-29-000013&version=1](https://palomar-registry.org/entry?id=PALOMAR-2026-11-29-000013&version=1)  
**Cryptographic Timestamps:** [https://github.com/david44hello/paper_smale-1981-mean-value-rate/tree/main/timestamps](https://github.com/david44hello/paper_smale-1981-mean-value-rate/tree/main/timestamps)

## Summary

For a complex polynomial p of degree d >= 2 with p(0) = 0 and p'(0) != 0, let S(p) be the minimum of |p(c)/(c p'(0))| over the critical points c of p, and let K(d) be the supremum of S(p) over all such p of degree d. In 1981 Smale proved that K(d) <= 4 for every d. It is known that K(d) < 4 for every d, and the author recently proved that K(d) -> 4 as d -> infinity. We prove that K(d) <= G(d) for every d >= 2, where G(d) := inf_{0 < y < 1} (4/y) exp(-mu(y^{1/d})) and mu is the Grötzsch ring function. We show that (4 - G(d)) log d -> 2 pi^2 as d -> infinity, and deduce the closed-form bound K(d) <= G(d) < 4 - 4/log d for every d >= 8; for large d the best earlier upper bound was K(d) < 4 - 2.263/sqrt(d), due to Crane. In a companion paper, the author shows that the true order of 4 - K(d) is (log d)^{-1/2}, up to a factor sqrt(log log log d).

## Lean 4 Formalization

These results are verified in Lean 4 given the stated hypotheses described below, checked with `lake comparator` using `nanoda 0.4.32`, and registered on Palomar at [PALOMAR-2026-11-29-000013 (v1)](https://palomar-registry.org/entry?id=PALOMAR-2026-11-29-000013&version=1) covering the 5 registered results on tag `v1.01`: the two upper bounds, the limit and upper estimate for the scaled gap, and the majorant bounds.

- **Lean source (tag `v1.00`):** [tree/v1.00/lean](https://github.com/david44hello/paper_smale-1981-mean-value-rate/tree/v1.00/lean)
- **Scope details:** All 257 selected targets on tag `v1.00` passed standalone `nanoda 0.4.32` and Lean (with 34 open rows excluded). Theorem 1.1 and Corollary 1.2 use Betsakos's theorem, NIST DLMF 19.9.5, Jordan–Schoenflies, and the capacity bound by the leading coefficient; Proposition 3.4 on the gap for the optimized bound uses only the DLMF inequality; the majorant bounds, including Table 3, need none of these inputs; the companion paper's rate is outside this verification.

## Contents

- `paper/Goel_How_fast_Smale_mean_value_constants_1981_approach_4_v2.pdf` — Focused preprint (v2, 14 pages; mathematics and figures unchanged from v1.40).
- `paper/tex/` — Self-contained LaTeX source (`Goel_How_fast_Smale_mean_value_constants_1981_approach_4_v2.tex`, `sections/`, and `figures/`).
- `lean/` — Lean 4 formalization with explicit mathematical hypotheses where indicated (unchanged from tag `v1.01`; tag `v1.00` holds the 257-target standalone snapshot). See `lean/README.md` for details and verification instructions.
- `comparator/` — Independent Lean challenge statements and comparator setup checking `lean/` (unchanged from tag `v1.01`).
- `SHA256SUMS` — SHA-256 checksums of all release files on this commit.

## Rights

- **Manuscript (`paper/`):** Copyright (C) Dave Goel 2026. All rights reserved.
- **Lean 4 formalization and comparator code (`lean/`, `comparator/`):** Copyright (C) Dave Goel 2026. Licensed under the Apache License 2.0; see [`LICENSE`](LICENSE) and [`NOTICE`](NOTICE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](timestamps/v2/SHA256SUMS.txt) (395 files: PDF, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-20 20:05:46 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980979** (`2026-12-20 20:49:05 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
