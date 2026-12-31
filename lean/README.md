<!-- LIVE-LINKS-START -->
**Lean 4 and nanoda checked the proofs independently. Comparator compared the formal statements.**

The proofs cover four results and the upper bound in Theorem 4.3. All 5 statements have explicit mathematical hypotheses. There are no custom Lean axioms. The formalization is partial.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | The kernel accepted the proofs. | Passed |
| nanoda | An independent kernel checked the solution. | Passed |
| Comparator | The proved statements match the listed formal statements. | Passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_kac_exponential_relaxation_without_chaos/
<!-- LIVE-LINKS-END -->

Theorem numbers as in version 1 of the paper.

# Mischler and Mouhot's (2013) Hard-Sphere Entropic Relaxation Problem Is Solved

By Dave Goel

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_kac_exponential_relaxation_without_chaos).

Theorem 2.1, Corollary 2.2 and Theorem 2.3 concern Kac's one-dimensional walk. All three take `WalkInputs` as a hypothesis. This includes sphere heat calculus and averaging, Weissler's circle logarithmic Sobolev inequality, spherical projection, the arcsine law and factorization of densities on a box.

Theorem 3.1 uses a density local central limit theorem and polar disintegration. The upper bound of Theorem 4.3 uses uniform collision geometry and the projection law on the three-dimensional gas shell.

The lower bound of Theorem 4.3, Theorems 4.1, 4.2, 4.12, 5.1 and 6.1 and Corollaries 5.7, 5.17 and 6.9 remain outside this comparison. In particular the exponential hard-sphere relaxation result in the title is not established by these files.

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
