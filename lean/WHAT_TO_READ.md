# Reading the proofs

The paper numbers refer to [version 1](https://doi.org/10.5281/zenodo.25821219). This is a partial formalization. Start with the last declarations in [RegistryChallenge.lean](RegistryChallenge.lean). The names in [CLAIM_MAP.tsv](CLAIM_MAP.tsv) link the statements to the paper. Each compared theorem is a deduction from explicit mathematical hypotheses. Lean checks those deductions. A proof that the analytic hypotheses hold for the specified measures remains outside this library.

The comments above the compared theorems name all hypotheses. All other comments of the library, also those at the head of a file, are short descriptions. They do not always repeat each hypothesis. What is proved is the Lean statement below the comment.

## The one-dimensional walk

In [Defs.lean](KacRelaxation/Defs.lean), `Idx n` has N = n + 2 elements. Coordinates 0 and 1 are the paper's first pair. Normalizing an independent standard Gaussian vector to length √N defines `σ n`. The angle has probability law dθ/(2π) on [0,2π). Densities are measurable functions with nonnegative values almost everywhere and integral one. Permutation symmetry and the cap are almost-everywhere conditions. The moment `moment μ F k` has order 2k in coordinate 0.

The reference measure σ is uniform probability on the sphere of radius √N. The relative entropy per particle is `h` = (∫ F log F dσ)/N, with 0 log 0 = 0. The energy tail at L/2 is the integral of v₀² F dσ over v₀² ≥ L/2. The cap gives integrability, and convexity gives nonnegativity. Each coordinate is bounded on the sphere, and symmetry and total energy give second moment one. The higher moment in Corollary 2.2 is therefore at least one. Production `walkD` uses half the angular average, integrated over the sphere, of the product of the differences of density and log density. It can be infinite. The integrand is zero on equal values and infinite when exactly one value is zero.

### What the three walk results assume

Each takes `Sphere.WalkInputs`. Its fields have the following roles.

| Field | Assumption and use |
| --- | --- |
| `heat` | For N ≥ 3, smooth spherical heat calculus with product and log rules, tangency, Green's identity, differentiation under the integral, regularity, measurability and differentiation along rotations. It includes Δ(xᵢ²) = 2 − 2xᵢ² on this sphere. The heat flow starts from any bounded density, is positive on the sphere at positive times, has the stated bounded initial trace, tends to one almost everywhere and commutes with averaging a pair. The zero extension off the sphere at positive times is compatible with rotations. These are supplied as `Diffusion`, `MeasurableFields`, `Rotations` and `HeatKernel`. |
| `circle` | The sharp circle logarithmic Sobolev inequality `Weissler` controls the entropy on each pair orbit. In the normalization of [Weissler, Theorem 1](https://doi.org/10.1016/0022-1236%2880%2990042-7), the heat form follows by bounding each absolute Fourier frequency by its square. Substitution of the normalized square root of exp(g) gives the coefficient 1/2 on the integral of exp(g) times g′². |
| `marginal` | `SphereProjection` gives spherical disintegration for any set A of at most N/8 coordinates when N ≥ 3. The observed coordinates have the explicit density `reference`. The other coordinates lie on a rescaled uniform sphere. This supplies the decomposition used to compare slow-coordinate entropies. |
| `angle` | `Arcsine` is the one-coordinate integration formula for a uniformly rotated pair of nonzero radius. It controls the density of a fast coordinate after pairing it with a warm one. |
| `joint` | `ChainRule` factors a Lebesgue density supported on a finite box, bounded above and bounded away from zero there, into its mass times bounded conditional factors. Each factor has one-coordinate integral at most one. The proof applies this to a modified marginal. |

These are specialized analytic hypotheses. For the spherical Laplacian in rotation coordinates and its commutation with rotations, see [Carlen, Lieb and Loss, Section 2](https://arxiv.org/pdf/math/0408030#page=10). Rescaling the unit sphere to radius √N divides the Laplacian by N. The proof takes smooth heat evolution, its initial trace and convergence as inputs. It does not construct the heat kernel.

For the marginal computation see [Carlen, Carvalho, Le Roux, Loss and Villani, Section 4.2](https://arxiv.org/pdf/0808.3192#page=28). For constant weight, slicing the sphere at coordinates a gives a density proportional to (1−‖a‖²/N)^((N−card(A)−2)/2) inside the ball. The other coordinates have uniform law at the remaining energy. On a circle, substitution of r cos θ on the two semicircles gives the arcsine density 1/(π√(r²−t²)) for −r < t < r.

For conditioning and disintegration see [Kallenberg, Foundations of Modern Probability](https://doi.org/10.1007/978-3-030-61871-1). To obtain the box factors, order the coordinates, take successive marginal densities and divide each by the preceding marginal on the box. The positive lower bound keeps these ratios bounded. Extend each by zero outside the box. For no coordinates the empty product is one. These references give background for the hypotheses. The guide's specializations are not additional Lean theorems.

### How the bounds follow

1. **Theorem 2.1.** In [Weighted](KacRelaxation/Proofs/Weighted.lean), `weighted_sphere` proves the bounded-density case of Proposition 2.4 on the normalized sphere (θ = 1). [Sphere](KacRelaxation/Sphere.lean) defines `Weighted` with weight 5 plus the squared radius of a pair. Differentiating the weighted relative entropy produces a Laplacian term. The circle inequality controls its positive contribution at small radii. Integrating in heat time and summing rotations gives the weighted spherical bound. [Linear](KacRelaxation/Proofs/Linear.lean) removes the unit-mass restriction and applies the bound in normalized coordinates after observing the fast coordinates. In `fill`, multiplying each remaining coordinate by the square root of the residual variance gives the required scale. The proof sums over warm partners and bounds the positive log of each conditional factor. The density cap pays for exceptional states. For N ≥ 3 and L ≥ 8 the result is h ≤ 7L D + C(1+K) times the energy tail at L/2, with C > 0 absolute.
2. **Corollary 2.2.** [Power](KacRelaxation/Proofs/Power.lean) uses the moment to control the tail, then chooses L as a function of entropy and moment. [TwoParticle](KacRelaxation/Proofs/TwoParticle.lean) handles the smallest system separately. The constant depends on the real number k > 1, uniformly in N.
3. **Theorem 2.3.** `WalkSolution` requires a measurable probability density at every nonnegative time and the integral master equation against every bounded measurable test, with permutation symmetry at time zero. The pair generator has factor 2/(N−1). [Steps](KacRelaxation/Steps.lean) states `WalkEntropyLaw` and `WalkMoments`. [WalkLaw](KacRelaxation/Proofs/WalkLaw.lean) combines propagation of the cap and symmetry, an integrated entropy inequality obtained by positive regularization, and the moment estimate in [WalkMoments](KacRelaxation/Proofs/WalkMoments.lean). The nonlinear decay estimate gives the power t^(−(k−1)) at every t > 0. The theorem applies to every such solution and makes no existence claim.

[WalkMain](KacRelaxation/Proofs/WalkMain.lean) collects these results. The quantitative marginal estimate following Theorem 2.3 and the counterexample in Proposition 3.2 are outside the comparison.

## The two-temperature construction

[TwoTemperatures](KacRelaxation/Proofs/TwoTemperatures.lean) proves Theorem 3.1 given two inputs. `Temp.PolarFormula` supplies density representatives for sums of squares under a Gaussian tilt and the standard Gaussian, their normalization relation and the first-coordinate formula for continuous tests. These are polar disintegration identities. `Temp.DensityCLT` supplies the uniform local normal limit for the squared variables when the second moment of the velocity is one. The paper cites [Petrov, Chapter VII](https://doi.org/10.1007/978-3-642-65809-9). The relevant hypothesis in [Petrov's density theorem](https://doi.org/10.1137/1109044) is bounded density of a convolution power. For the stated tilt the density of a square is bounded on y > 0 by a constant times exp(−a y)/√y for some a > 0. Its convolution square is bounded by the beta integral. The variance is finite and positive. These observations explain the input, which is assumed in Lean.

The proof applies the formulas to a Gaussian mixture with two temperatures, conditions the product on the sphere and chooses the mixture parameters to control entropy, production, the cap and the moment together. For fixed real k > 1 the thresholds depend only on k. The size from which the witnesses exist may also depend on the requested entropy and moment allowance. The logarithmic loss in the production bound remains.

## Upper bound in Theorem 4.3

[ClusterResult](KacRelaxation/Proofs/ClusterResult.lean) concerns three-dimensional velocities on the centered shell of total energy 3N. `CollisionGeometry` supplies invariance of the uniform measure under refreshing a pair and the polar angular integral for nonzero incoming direction. `Cluster.ProjectionLaw` gives a density continuous and positive at zero for the projection onto at most N−2 velocities. These assumptions concern the reference measure and contain no estimate of production versus entropy.

The construction favors small velocities with a symmetric exponential weight. For a sufficiently small neighborhood of zero at most N−2 velocities can lie inside, by conservation of momentum and energy. The lower volume bound for one choice of N−2 such velocities gives an entropy estimate. A collision of two velocities with positive scores cannot lower their combined score. Reversibility and a bound on the collision frequency then control production by the expected number of exceptions.

The result holds for γ ≥ 0 under `Profile b` and finite angular mass, including the paper's range 0 ≤ γ ≤ 1. The witness has strictly positive entropy per particle. An arbitrary positive error expresses an infimum bound without asserting a minimizer. The lower bound in that theorem and the exponential relaxation results of the paper remain outside the comparison.

## What is checked

Mathlib supplies the underlying measure theory, real analysis, Gaussian measures, finite sums and inequalities. Lean elaborates the library and its kernel checks the proofs. [PrintAxioms.lean](PrintAxioms.lean) prints the types and kernel dependencies. [AUDIT.md](AUDIT.md) records the latter. Parameters such as `WalkInputs` appear in types and do not appear on the list of kernel axioms.

[RegistryChallenge.lean](RegistryChallenge.lean) imports Mathlib independently. Each compared statement has one intentionally open proof in that file. [RegistrySolution.lean](RegistrySolution.lean) imports the proved library. Lake Comparator checks their agreement on the declarations named in [comparator.json](comparator.json) and replays the solution with Lean and nanoda. The included configuration uses the bundled nanoda. The comparison checks the formal statements. Checking the correspondence with the paper also requires reading the definitions and assumptions.
