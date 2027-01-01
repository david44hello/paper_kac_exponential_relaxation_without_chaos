# Mischler and Mouhot's (2013) Hard-Sphere Entropic Relaxation Problem Is Solved

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (2026-12-31)  
**Permanent record:** https://mathpreprints.org/KBMTH.RMJSJ  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25837864  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25821218

## Abstract

Kac (1956) proposed to derive the relaxation of a gas to equilibrium from N particles that collide at random in pairs, with estimates uniform in N. For hard spheres the known bounds for the entropy that are uniform in N suppose chaos, and Mischler and Mouhot (2013) left uniform-in-N entropic relaxation for hard spheres without a Fisher-information bound as an open problem. We settle this problem without chaos or Fisher-information assumptions. Let the N particles begin with any symmetric density of finite entropy on the sphere of momentum 0 and energy 3N, with arbitrary correlations. Then the relative entropy per particle satisfies h(t) ≤ 2e^(−ct)h(0) for all t > 0 and N ≥ 2, where c > 0 depends only on the law of the collisions. This holds for hard spheres and, without angular cut-off, for all repulsive forces r^(−p) with p > 5. For N → ∞ we get H(f(t)) ≤ 2e^(−ct)H(f(0)) for every solution f of the homogeneous Boltzmann equation with mass and temperature 1, momentum 0, constant energy, and a finite relative entropy H that does not increase. Cercignani (1982) conjectured that H is at most a constant times the entropy production. For these gases this is false, but it is true in the mean over a fixed time, with one constant for all these solutions (for hard spheres and bounded angular kernels, and likewise without cut-off via the H-theorem with equality). The heat flow on the sphere shows that the entropy is at most a constant times its production, up to what is known about the fast particles. Along the evolution this knowledge is lost, because fast particles collide often and become slow. Without cut-off we look at them with a small error, and what it hides is bounded by the production. Mixtures are treated by linearity, and densities near the equilibrium by the spectral gap of Carlen, Carvalho and Loss (2020). For Kac's walk, where the velocities are numbers, the production D satisfies D ≥ c h^(1+1/(k−1)) for each k > 1, if the symmetric density is at most e^(KN) and the moment of order 2k is bounded, with c free of N. Einav (2011) asked for such a bound.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_kac_exponential_relaxation_without_chaos/tree/main/lean (checked with Lean 4, `lake comparator`, and `nanoda`).

This is a partial Lean 4 formalization of version 2 of the paper: it proves `12` compared statements in `lean/RegistryChallenge.lean` (`2` unconditional — Theorem 4.12 and Corollary 5.7 — and `10` conditional on explicit mathematical hypotheses, all of them outside facts, with no custom Lean axioms), covering `10` of the `13` numbered main results, including the exponential relaxation theorem for hard spheres (Theorem 5.1) alongside Theorem 2.1, Corollary 2.2, Theorem 2.3, Theorem 3.1, Theorem 4.1, Theorem 4.2, Theorem 4.3, Theorem 4.12, and Corollary 5.7. No hypothesis is a step that only this paper proves: the spectral gap for at most four particles (Lemma 4.7), the local limit bounds in the proof of Lemma 5.9, the conditions of the local central limit theorem in Step 1 of Lemma 3.3, and the solution semigroup of the cut-off master equation are all proved in Lean. The assumed inputs (not proved in this repository) are outside facts on spheres, heat flow, real-analytic functions, density local central limit theory, and Carlen, Carvalho, and Loss's (2020) spectral gap theorem (`UniformGap`, Theorem 1.2; this paper's second proof of it is not in these files). Not formalized in Lean: Corollary 5.17, Theorem 6.1, and Corollary 6.9 (the Boltzmann equation and exponential relaxation without angular cut-off), as well as the Section 2 marginal estimate, Proposition 3.2, and Remark 6.10. Tag `v1.01` preserves a separate 3-theorem formalization of Kac's walk (Theorem 2.1, Corollary 2.2, and Theorem 2.3), distinct from this 12-statement `main/lean/` formalization. See [`lean/README.md`](lean/README.md), [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md), and [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv) for the exact statements, hypotheses, and verification instructions.

Theorem numbers as in version 2 of the paper.

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_kac_exponential_relaxation_without_chaos/

## Contents

- `paper/kac_exponential_relaxation_without_chaos_v2.pdf`: the paper (v2, 63 pages).
- `paper/kac_exponential_relaxation_without_chaos_v2.tex`: its LaTeX source.
- `lean/`: partial Lean 4 formalization of version 2 (see [`lean/README.md`](lean/README.md)).
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- `lean/`: Copyright (C) Dave Goel 2026–now. All rights reserved. See [`LICENSE`](LICENSE).
- Third-party dependencies listed in `lean/lake-manifest.json` retain their respective licenses.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_kac_exponential_relaxation_without_chaos/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_kac_exponential_relaxation_without_chaos/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-31 04:25:08 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982401** (`2026-12-31 04:45:50 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_kac_exponential_relaxation_without_chaos/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_kac_exponential_relaxation_without_chaos/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-31 15:20:08 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982480** (`2026-12-31 15:56:53 UTC`)
- **`lean_v1`** — [`timestamps/lean_v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_kac_exponential_relaxation_without_chaos/blob/main/timestamps/lean_v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/lean_v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_kac_exponential_relaxation_without_chaos/blob/main/timestamps/lean_v1/SHA256SUMS.txt) (166 files: earlier `lean/` at commit `8984f3d3`) | RFC 3161 (DigiCert): `2026-12-31 15:25:20 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982480** (`2026-12-31 15:56:53 UTC`)
- **`lean_v2`** — [`timestamps/lean_v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_kac_exponential_relaxation_without_chaos/blob/main/timestamps/lean_v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/lean_v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_kac_exponential_relaxation_without_chaos/blob/main/timestamps/lean_v2/SHA256SUMS.txt) (437 files: earlier `lean/` at commit `d0af638b`) | RFC 3161 (DigiCert): `2026-12-31 23:58:17 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982537** (`2026-12-31 23:59:14 UTC`)
- **`lean_v2_2`** — [`timestamps/lean_v2_2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_kac_exponential_relaxation_without_chaos/blob/main/timestamps/lean_v2_2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/lean_v2_2/SHA256SUMS.txt`](https://github.com/david44hello/paper_kac_exponential_relaxation_without_chaos/blob/main/timestamps/lean_v2_2/SHA256SUMS.txt) (470 files: lean/) | RFC 3161 (DigiCert): `2027-01-01 05:40:20 UTC` (verified) | Bitcoin (OpenTimestamps): Pending Bitcoin confirmation (submitted `2027-01-01 05:40 UTC`, upgrades automatically when confirmed)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
