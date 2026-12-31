<!-- LIVE-LINKS-START -->
**Lean 4 and nanoda checked the proofs independently. Comparator compared the formal statements.**

The proofs cover ten of the thirteen numbered main results, with the exponential relaxation of Theorem 5.1. All 12 statements have explicit mathematical hypotheses. Two steps of the paper are among them, Lemma 4.7 and the local limit bounds in Lemma 5.9. There are no custom Lean axioms. The formalization is partial.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | The kernel accepted the proofs. | Passed |
| nanoda | An independent kernel checked the solution. | Passed |
| Comparator | The proved statements match the listed formal statements. | Passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_kac_exponential_relaxation_without_chaos/
<!-- LIVE-LINKS-END -->

Theorem numbers as in version 2 of the paper.

# Mischler and Mouhot's (2013) Hard-Sphere Entropic Relaxation Problem Is Solved

By Dave Goel

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_kac_exponential_relaxation_without_chaos).

Theorem 2.1, Corollary 2.2 and Theorem 2.3 concern Kac's one-dimensional walk. All three take `WalkInputs` as a hypothesis. This includes sphere heat calculus and averaging, Weissler's circle logarithmic Sobolev inequality, spherical projection, the arcsine law and factorization of densities on a box. Theorem 3.1 uses a density local central limit theorem and polar disintegration.

Theorems 4.1, 4.2 and 4.3 concern particles in three dimensions with hard potentials or Maxwell molecules, with or without angular cut-off. Their hypotheses are the fields of `GasInputs`. One of them is a step of the paper that is assumed here, the spectral gap for at most four particles (Lemma 4.7). The others are outside facts on heat flow and surface measure of spheres and on real analytic functions. The upper bound of Theorem 4.3 also uses a projection law. Theorem 4.12 uses only the geometry of one collision.

Theorem 5.1 is the exponential relaxation for hard spheres in the title. It takes `RelaxInputs` and `UniformGap`. The second is the spectral gap theorem of Carlen, Carvalho and Loss, with a constant that does not depend on the number of particles. The first contains `GasInputs`, Gaussian integrals, Stirling's formula, the solution semigroup of the master equation with bounded rates and a second step of the paper that is assumed here, the local limit bounds in the proof of Lemma 5.9. Corollary 5.7 uses a part of these.

Corollary 5.17, Theorem 6.1 and Corollary 6.9 remain outside this comparison. So these files do not cover the Boltzmann equation or the exponential rate without cut-off.

See the [reading guide](WHAT_TO_READ.md) for the inputs and proofs and the [claim map](CLAIM_MAP.tsv) for the scope. The proofs use [Mathlib](https://github.com/leanprover-community/mathlib4).

## How to verify

Install [elan](https://github.com/leanprover/elan), Git, Bash, Python 3 and the SHA-256 utilities. Use Linux with the Lean toolchain pinned in `lean-toolchain`. The first run needs network access to download Mathlib and the pinned dependencies. From the root of this repository run

```sh
cd lean && bash scripts/check.sh
```

The last line should read `PASS Build, source scan and theorem audit.` To repeat the independent comparison in the same directory, run

```sh
lake --no-cache comparator --config=comparator.json
```

Expect `Your solution is okay!` The deliberately open statements belong to `RegistryChallenge.lean` alone. The solution imports the proof library.

Copyright (C) Dave Goel 2026–now. All rights reserved for the Lean files and their documentation. See [LICENSE](../LICENSE).
