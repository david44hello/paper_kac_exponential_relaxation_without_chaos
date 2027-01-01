<!-- LIVE-LINKS-START -->
**Lean 4 and nanoda checked the proofs independently. Comparator compared the formal statements.**

The proofs cover ten of the thirteen numbered main results, with the exponential relaxation of Theorem 5.1. Two of the 12 statements, Theorem 4.12 and Corollary 5.7, have no outside hypothesis. The other ten have explicit mathematical hypotheses, all of them outside facts. There are no custom Lean axioms. The formalization is partial.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | The kernel accepted the proofs. | Passed |
| nanoda | An independent kernel checked the solution. | Passed |
| Comparator | The proved statements match the listed formal statements. | Passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_kac_exponential_relaxation_without_chaos/
<!-- LIVE-LINKS-END -->

Theorem numbers as in version 2 of the paper.

Version 3 of the paper renumbers the theorems, gives a new proof of the main theorem (Theorem 1.1), adds Theorem 1.2 and Corollary 1.3, and improves constants in Theorems 5.2 and 5.3. The files in this folder formalize a part of version 2 only; they do not cover the new proof, the new results, or the improved constants of version 3.

# Mischler and Mouhot's (2013) Hard-Sphere Entropic Relaxation Problem Is Solved

By Dave Goel

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_kac_exponential_relaxation_without_chaos).

Theorem 2.1, Corollary 2.2 and Theorem 2.3 concern Kac's one-dimensional walk. All three take `WalkInputs` as a hypothesis. This includes sphere heat calculus and averaging, Weissler's circle logarithmic Sobolev inequality, spherical projection, the arcsine law and factorization of densities on a box. Theorem 3.1 uses the local central limit theorem for densities and polar disintegration.

Theorems 4.1, 4.2 and 4.3 concern particles in three dimensions with hard potentials or Maxwell molecules, with or without angular cut-off. Their hypotheses are the fields of `GasInputs`, outside facts on heat flow and surface measure of spheres and on real analytic functions. The upper bound of Theorem 4.3 also uses a projection law. Theorem 4.12 has no hypothesis of this kind.

Theorem 5.1 is the exponential relaxation for hard spheres in the title. It takes `GasInputs` and `UniformGap`. The second is the spectral gap theorem of Carlen, Carvalho and Loss, with a constant that does not depend on the number of particles. The solution semigroup of the master equation with cut-off is constructed here. Corollary 5.7 has no hypothesis of this kind.

No hypothesis is a step that only this paper proves. The steps of the paper that an earlier version of these files assumed, the spectral gap for a few particles (Lemma 4.7), the local limit bounds in the proof of Lemma 5.9 and the conditions of the local central limit theorem in Lemma 3.3, are proved here. `UniformGap` is a printed theorem. The paper also gives a second proof of it, and that proof is not in these files.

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
