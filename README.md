# Entropy production and relaxation for Kac's walk given spherical analysis and disintegration formulas

By Dave Goel

[Version 1 of the paper](https://doi.org/10.5281/zenodo.25821219)

## What is in this repository

The [Lean folder](lean/) contains the statements, proofs and verification commands. The [verification page](lean/README.md) links to the guide and explains the hypotheses.

## Lean 4 Verification

<!-- LIVE-LINKS-START -->
**Lean 4 and nanoda checked the proofs independently. Comparator compared the formal statements.**

The proofs cover three results of Section 2. All 3 statements have explicit mathematical hypotheses. There are no custom Lean axioms. The formalization is partial.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | The kernel accepted the proofs. | Passed |
| nanoda | An independent kernel checked the solution. | Passed |
| Comparator | The proved statements match the listed formal statements. | Passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_kac_exponential_relaxation_without_chaos/
<!-- LIVE-LINKS-END -->

Theorem numbers as in version 1 of the paper.

Theorem 2.1, Corollary 2.2 and Theorem 2.3 concern Kac's one-dimensional walk. All three take `WalkInputs` as a hypothesis. This includes sphere heat calculus and averaging, Weissler's circle logarithmic Sobolev inequality, spherical projection, the arcsine law and factorization of densities on a box.

Theorem 3.1, Proposition 3.2 and the three-dimensional particle and Boltzmann results of Sections 4–6, including the hard-sphere theorem in the paper title, are outside this comparison.

Copyright (C) Dave Goel 2026–now. Licensed under CC-BY-NC-SA-4.0. See [LICENSE](LICENSE).
