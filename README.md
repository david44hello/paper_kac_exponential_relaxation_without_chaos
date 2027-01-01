# Mischler and Mouhot's (2013) Hard-Sphere Entropic Relaxation Problem Is Solved

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v3` (2027-01-01)  
**Permanent record:** https://mathpreprints.org/KBMTH.RMJSJ  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25821218  
**Hexagon Math:** https://hexagonmath.org/2701.00223

## Abstract

Kac (1956) proposed to derive the relaxation of a gas to equilibrium from N particles that collide at random in pairs. Mischler and Mouhot (2013) asked whether the entropy per particle, or a normalized Wasserstein distance, relaxes at a rate that does not depend on N. Partial answers were known, most of them for nearly independent initial states. For hard spheres with momentum 0 and energy 3N we prove that the relative entropy per particle satisfies h(t) ≤ 2e^(−ct)h(0) for every N and every symmetric initial density of finite entropy, however strongly the particles are correlated, where c > 0 is an absolute constant. In the normalized distance W₁ every symmetric initial density relaxes exponentially, uniformly in N. Both results hold without angular cut-off for all repulsive forces r^(−p) with p > 5, at a rate that depends only on the force, and then even an infinite initial entropy is forgotten. As N → ∞ we obtain entropy bounds for the spatially homogeneous Boltzmann equation. For hard spheres Cercignani's (1982) inequality between the entropy and its production, which fails at single times, holds in the mean over a fixed interval of time. For Kac's walk we find the best possible power of the entropy in a lower bound for its production, uniformly in N, for symmetric densities bounded by e^(KN) with a bounded moment of order 2k > 2. For the fourth moment this answers a question of Carlen et al. (2010) and Einav (2011) for such densities.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_kac_exponential_relaxation_without_chaos/tree/main/lean (checked with Lean 4, `lake comparator`, and `nanoda`).

The Lean files cover part of version 2 only.

Theorem numbers as in version 3 of the paper, except in the version 2 summary below. Version 3 renumbers the theorems, introduces a new proof of the main theorem (Theorem 1.1), adds Theorem 1.2 and Corollary 1.3, and improves constants in Theorems 5.2 and 5.3. The Lean files do not cover these changes.

**Version 2 summary.** The formalization proves `12` compared statements in `lean/RegistryChallenge.lean` (`2` unconditional — Theorem 4.12 and Corollary 5.7 — and `10` conditional on explicit mathematical hypotheses, all of them outside facts, with no custom Lean axioms), covering `10` of the `13` numbered main results of version 2, including the version 2 exponential relaxation theorem for hard spheres (Theorem 5.1) alongside Theorem 2.1, Corollary 2.2, Theorem 2.3, Theorem 3.1, Theorem 4.1, Theorem 4.2, Theorem 4.3, Theorem 4.12, and Corollary 5.7.

No hypothesis is a step that only this paper proves. The spectral gap for at most four particles (Lemma 4.7), the local limit bounds in the proof of Lemma 5.9, the conditions of the local central limit theorem in Step 1 of Lemma 3.3, and the solution semigroup of the cut-off master equation are all proved in Lean. The assumed inputs (not proved in this repository) are outside facts on spheres, heat flow, real-analytic functions, density local central limit theory, and Carlen, Carvalho, and Loss's (2020) spectral gap theorem (`UniformGap`, Theorem 1.2). The Lean files omit the paper’s second proof of that outside theorem.

The formalization omits Corollary 5.17, Theorem 6.1, and Corollary 6.9 of version 2 (the Boltzmann equation and exponential relaxation without angular cut-off), the Section 2 marginal estimate, Proposition 3.2, and Remark 6.10, as well as the new proof, new results, and improved constants of version 3.

Tag `v1.01` preserves a separate 3-theorem formalization of Kac's walk (version 2 Theorem 2.1, Corollary 2.2, and Theorem 2.3), distinct from this 12-statement `main/lean/` formalization. See [`lean/README.md`](lean/README.md), [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md), and [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv) for the exact statements, hypotheses, and verification instructions.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_kac_exponential_relaxation_without_chaos/

## Contents

- `paper/kac_exponential_relaxation_without_chaos_v3.pdf`: the paper (v3, 77 pages).
- `paper/kac_exponential_relaxation_without_chaos_v3.tex`: its LaTeX source.
- `paper/fig_plane.pdf, paper/fig_time.pdf, paper/fig_walk.pdf, paper/fig_veil.pdf`: the figures.
- `lean/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_kac_exponential_relaxation_without_chaos/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_kac_exponential_relaxation_without_chaos/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-31 04:25:08 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982401** (`2026-12-31 04:45:50 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_kac_exponential_relaxation_without_chaos/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_kac_exponential_relaxation_without_chaos/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-31 15:20:08 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982480** (`2026-12-31 15:56:53 UTC`)
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_kac_exponential_relaxation_without_chaos/blob/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_kac_exponential_relaxation_without_chaos/blob/main/timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2027-01-01 20:15:45 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982662** (`2027-01-01 20:19:10 UTC`)
- **`lean_v1`** — [`timestamps/lean_v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_kac_exponential_relaxation_without_chaos/blob/main/timestamps/lean_v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/lean_v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_kac_exponential_relaxation_without_chaos/blob/main/timestamps/lean_v1/SHA256SUMS.txt) (166 files: earlier `lean/` at commit `8984f3d3`) | RFC 3161 (DigiCert): `2026-12-31 15:25:20 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982480** (`2026-12-31 15:56:53 UTC`)
- **`lean_v2`** — [`timestamps/lean_v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_kac_exponential_relaxation_without_chaos/blob/main/timestamps/lean_v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/lean_v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_kac_exponential_relaxation_without_chaos/blob/main/timestamps/lean_v2/SHA256SUMS.txt) (437 files: earlier `lean/` at commit `d0af638b`) | RFC 3161 (DigiCert): `2026-12-31 23:58:17 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982537** (`2026-12-31 23:59:14 UTC`)
- **`lean_v2_2`** — [`timestamps/lean_v2_2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_kac_exponential_relaxation_without_chaos/blob/main/timestamps/lean_v2_2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/lean_v2_2/SHA256SUMS.txt`](https://github.com/david44hello/paper_kac_exponential_relaxation_without_chaos/blob/main/timestamps/lean_v2_2/SHA256SUMS.txt) (470 files: lean/) | RFC 3161 (DigiCert): `2027-01-01 05:40:20 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982584** (`2027-01-01 06:05:27 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
