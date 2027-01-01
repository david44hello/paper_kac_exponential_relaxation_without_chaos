# Reading the proofs

The paper numbers refer to [version 2](https://doi.org/10.5281/zenodo.25837864). This is a partial formalization. Start with the last declarations in [RegistryChallenge.lean](RegistryChallenge.lean). The names in [CLAIM_MAP.tsv](CLAIM_MAP.tsv) link the statements to the paper. Ten of the 12 compared theorems are deductions from explicit mathematical hypotheses, and two have no hypothesis of this kind. Lean checks these proofs. A proof that the analytic hypotheses hold for the specified measures remains outside this library.

The comments above the compared theorems give the number in the paper and the range of the parameters. The hypotheses stand in the Lean statement and in the claim map. All other comments of the library, also those at the head of a file, are short descriptions. They do not always repeat each hypothesis. What is proved is the Lean statement below the comment.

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

[TwoTemperatures](KacRelaxation/Proofs/TwoTemperatures.lean) proves Theorem 3.1 given two inputs. `Temp.PolarFormula` supplies density representatives for sums of squares under a Gaussian tilt and the standard Gaussian, their normalization relation and the first-coordinate formula for continuous tests. These are polar disintegration identities. They hold because the direction of independent normal variables is uniform and independent of the radius, and the paper uses them in this way.

`Temp.DensityCLT` is the local central limit theorem for densities, in the general form. Take independent variables with a finite second moment and a positive variance, and let one of their sums have a bounded density. Then the densities of the sums are uniformly close to normal densities, up to null sets. The theorem is due to Gnedenko. The paper cites [Petrov, Chapter VII](https://doi.org/10.1007/978-3-642-65809-9), and page 1 of [Bobkov, Chistyakov and Götze](https://arxiv.org/pdf/2208.09534) prints it with this condition. [SquareDensity](KacRelaxation/Proofs/SquareDensity.lean) proves that the squares in Theorem 3.1 satisfy these hypotheses. The variance of a square is finite and positive, and the sum of two squares has a bounded density, by polar coordinates in the plane. In the paper this is a remark on the characteristic function in Step 1 of Lemma 3.3. The limit then holds at every point, because the densities are continuous for positive arguments and zero for the others.

The proof applies the formulas to a Gaussian mixture with two temperatures, conditions the product on the sphere and chooses the mixture parameters to control entropy, production, the cap and the moment together. For fixed real k > 1 the thresholds depend only on k. The size from which the witnesses exist may also depend on the requested entropy and moment allowance. The logarithmic loss in the production bound remains.

## The gas in three dimensions

`Gas n` is the space of N = n + 2 velocities in ℝ³. `πN n` is uniform probability on the shell with momentum zero and energy 3N, defined by centering and normalizing independent standard normal velocities. `angular` is uniform probability on the unit sphere. `rate γ b v w u` is |v−w|^γ b(θ), where θ is the angle between v−w and u. Production `gasD` has the factor 1/4 of the paper, and `gasGenerator` has the factor 1/(N−1).

- `Profile b` is the hypothesis of Section 4. The kernel lies between two positive multiples of a function that does not increase in θ, with 0 < ∫ b₀ θ² sin θ dθ < ∞.
- `Cutoff b` is the hypothesis of Section 5. The kernel is bounded and at least a positive number for small angles.
- `GasSolution γ b F` means one of two things. For a bounded kernel F is a density at every nonnegative time and satisfies the integral master equation against every bounded measurable test. Without cut-off F(t) is the L¹ limit at every time of the solutions for min(b, m) with the same initial density. In both cases the initial density is invariant under permutations. The compared theorems do not say that a solution exists. For kernels with `Cutoff` [GasSemigroup](KacRelaxation/Proofs/GasSemigroup.lean) constructs one for every symmetric initial density.

### What Section 4 assumes

[GasMain](KacRelaxation/Proofs/GasMain.lean) collects the hypotheses of Theorems 4.1 and 4.2 in the structure `GasInputs`. All of them are outside facts. Theorem 4.3 takes the parts that it needs one by one.

| Field | Assumption and source |
| --- | --- |
| `heat` | `Triples.Inputs`. For N ≥ 4, smooth heat calculus on the shell with product and log rules, tangency, Green's identity, differentiation under the integral and the Laplacian of the squares ‖Σ aᵢ vᵢ‖². The heat flow starts from any bounded symmetric density, commutes with averaging the first three particles and tends to one in entropy. The conditional logarithmic Sobolev inequality on five-dimensional spheres holds with its curvature constant. See [Bakry, Gentil and Ledoux](https://doi.org/10.1007/978-3-319-00227-9), Chapter 5. |
| `blocks` | `BlockLaw`. The squared length of the projection of a uniform point of a sphere has a beta law, here for a block with half of the particles. |
| `quartets` | `QuartetLaws`. Disintegration of the uniform law given the particles outside four positions, and the tower property for three inside four. |
| `interval` | `Shell.IntervalSublevel`. The sublevel estimate for functions of one variable with a derivative bounded away from zero, K. Rogers, Sharp van der Corput estimates and minimal divided differences, Lemma 1. |
| `cells` | `Shell.FiberCells`. The cylindrical cell decomposition for restricted real analytic functions, with a uniform number of cells. |
| `angle` | `Shell.AxisAngleFormula`. Haar measure of the rotations of ℝ³ in rotation-vector coordinates sends every direction to the uniform direction. |
| `velocity` | `Peel.VelocityLaw`. The law of one velocity of a uniform three-particle shell. |
| `triple` | `Peel.TripleLaw`. Conditional expectation given the particles after the first three is the average over the three-particle shell. |
| `chain` | `Peel.ChainRule`. Factorization of a density on a box into bounded conditional densities, as for the walk, now with blocks in ℝ³. |
| `projection` | `Peel.ProjectionLaw`. Disintegration of the uniform law given the velocities in a set of particles, with the explicit density. |

The upper bound in Theorem 4.3 uses `Cluster.ProjectionLaw`, which gives a density that is continuous and positive at zero for the projection onto at most N−2 velocities.

Two facts that one might expect in the table are proved. [CollisionAngle](KacRelaxation/Proofs/CollisionAngle.lean) proves `CollisionGeometry`: a collision with a uniform direction preserves the uniform law on the shell, and a mean over directions is an integral over the angle (Archimedes). [GapMain](KacRelaxation/Proofs/GapMain.lean) proves Lemma 4.7, the spectral gap for a fixed number of particles, see below.

### How Section 4 is proved

1. **Theorem 4.3.** [GasOrder](KacRelaxation/Proofs/GasOrder.lean) has both directions. For three and four particles the lower bound comes from smoothing by chains of collisions. The spectral gap for at most four particles (Lemma 4.7) is the next point. The general case follows by averaging the entropy over triples and quartets. [ClusterResult](KacRelaxation/Proofs/ClusterResult.lean) proves the upper bound with an exponential weight that favors small velocities. An arbitrary positive error expresses an infimum bound without asserting a minimizer.
2. **Lemma 4.7.** [GapMain](KacRelaxation/Proofs/GapMain.lean) proves the gap for each fixed number of particles and each kernel that is a continuous even function of cos θ and not zero. The constant can depend on the number of particles. From every state one turns the closest pair of different velocities to a generic direction. After that the small turns of the pairs move the state in all directions of the shell (`fast_path` in [GapRank](KacRelaxation/Proofs/GapRank.lean)). So a short walk has a positive density near some point ([GapLower](KacRelaxation/Proofs/GapLower.lean)), and a chain of neighborhoods on the connected shell compares any two states ([LinkChain](KacRelaxation/Proofs/LinkChain.lean)). The paper uses a compactness argument. The only outside fact is `AxisAngleFormula`.
3. **Theorem 4.2.** [GasMain](KacRelaxation/Proofs/GasMain.lean) separates fast and slow particles and combines the weighted estimate for triples, the estimate for cold triples and the linear bound for the fast ones. The constant depends only on k, γ and the lower bound of b near zero.
4. **Theorem 4.12.** [CreateMain](KacRelaxation/Proofs/CreateMain.lean) proves creation of exponential moments for bounded kernels and for all kernels with `Profile`. There is no outside hypothesis. The proof works with the generator on a sum over groups of particles and is shorter than the hierarchy of moments in the paper.
5. **Theorem 4.1.** For hard potentials it combines a static bound, from the same estimates as Theorem 4.2, with Theorem 4.12 and the entropy inequality. For Maxwell molecules it uses propagation of moments. Finiteness of the entropy at positive times is part of both statements.

## Exponential relaxation

### Corollary 5.7

`fastH l F` is the relative entropy of the velocities with |vᵢ|² > l under F. The reference makes all velocities independent and normal. A slow particle is reported as the vector 0. [FastAverage](KacRelaxation/Proofs/FastAverage.lean) bounds its integral over [t, t+1] by C l^(−γ/2) (H(F(t)) + 1). There is no outside hypothesis.

Three facts enter and are proved. For independent normal velocities the direction of the centered vector is independent of the momentum and the energy ([DirectionLaw](KacRelaxation/Proofs/DirectionLaw.lean)). Independent normal velocities keep their law in a collision ([CollisionPair](KacRelaxation/Proofs/CollisionPair.lean), [FreeLaw](KacRelaxation/Proofs/FreeLaw.lean)). The third is the pair of local limit bounds in the proof of Lemma 5.9, `LocalLimit`. The sum of k ≥ 3 independent copies of (v, ‖v‖²) has a density of at most C/k² in ℝ⁴, for the normal law and for the normal law conditioned to ‖v‖² ≤ 8. For the normal law the probability of the shell of width δ around momentum 0 and energy 3N is at least c δ⁴/N². The paper uses characteristic functions. The Lean proof of the upper bound ([LimitUpper](KacRelaxation/Proofs/LimitUpper.lean)) splits a uniform law on a cube off the law of a pair. The lower bound ([LimitLower](KacRelaxation/Proofs/LimitLower.lean)) uses the volume of the shell and Stirling's formula.

The proof replaces the sphere by a thin shell inside the product law. Each estimate is proved for the shell and then the width tends to zero.

### Theorem 5.1

[RelaxGap](KacRelaxation/Proofs/RelaxGap.lean) proves `Relax.exponential_relaxation` for 0 < γ ≤ 1 and every kernel with `Cutoff`. There is c > 0 such that for all N ≥ 2 and all solutions whose initial density has finite entropy, h(F(t)) ≤ 2 exp(−ct) h(F(0)) for all t ≥ 0. The entropy at time t is finite. The number c does not depend on N or on the solution. The inputs are `GasInputs` and `UniformGap`.

| Input | Assumption |
| --- | --- |
| `GasInputs` | The outside facts of Section 4, in the table above. |
| `UniformGap` | [Carlen, Carvalho and Loss, Theorem 1.2](https://arxiv.org/pdf/1812.03874#page=9), the spectral gap with a constant that does not depend on N, for a kernel that is a continuous even function of cos θ and not zero. The theorem is stated for all exponents from 0 to 2. Section 3 of that paper writes one step only for the exponent 1 and says that the method applies to the others. The paper gives a second proof for 0 < γ ≤ 1, which is not in this library. |

The proof uses the solution semigroup of the master equation for a kernel with `Cutoff`, and [GasSemigroup](KacRelaxation/Proofs/GasSemigroup.lean) constructs it. One step of a Markov chain is a collision or no change. It is symmetric with respect to the uniform law, so it acts on L¹ with norm at most one. The exponential series of this operator gives the semigroup ([JumpFlow](KacRelaxation/Proofs/JumpFlow.lean), [KernelFlow](KacRelaxation/Proofs/KernelFlow.lean)). It is linear and positive, keeps the mass and solves the master equation.

The steps are the following.

1. **Few told particles.** The velocities of a random set of particles are told, with a probability that depends only on the told velocities. `Tell.told_entropy` bounds the entropy of the told data by the fast data and a term that is small after a fixed time.
2. **Close pairs.** `Near.near_small` shows that after a fixed time two given particles are at a small distance only with a small probability. `Crowd.state_bound` bounds the part of the entropy that belongs to states with many particles in a small ball.
3. **One step.** `Relax.one_step` and `Relax.forgets` give Proposition 5.3. The whole entropy at time T is at most ε H(F(0)) + C.
4. **Spectral gap.** `Relax.spectral_gap` compares a kernel with `Cutoff` to a continuous even kernel and applies `UniformGap`. [Relaxation](KacRelaxation/Proofs/Relaxation.lean) combines the gap with step 3 and removes the bounds on the initial density.

*The route is not the one in the paper at every point.* The paper controls clusters of particles with a jump process. The Lean proof uses an estimate for one pair and an averaging argument over the size of the ball. The statement is the same.

## What is not covered

Corollary 5.17, Theorem 6.1 and Corollary 6.9 are not in this comparison. So the Boltzmann equation and the exponential rate without angular cut-off are not covered. The marginal estimate after Theorem 2.3, Proposition 3.2 and Remark 6.10 are not covered either. No compared theorem uses any of these results.

## What is checked

Mathlib supplies the underlying measure theory, real analysis, Gaussian measures, finite sums and inequalities. Lean elaborates the library and its kernel checks the proofs. [PrintAxioms.lean](PrintAxioms.lean) prints the types and kernel dependencies. [AUDIT.md](AUDIT.md) records the latter. Parameters such as `WalkInputs` appear in types and do not appear on the list of kernel axioms.

[RegistryChallenge.lean](RegistryChallenge.lean) imports Mathlib independently. Each compared statement has one intentionally open proof in that file. [RegistrySolution.lean](RegistrySolution.lean) imports the proved library. Lake Comparator checks their agreement on the declarations named in [comparator.json](comparator.json) and replays the solution with Lean and nanoda. The included configuration uses the bundled nanoda. The comparison checks the formal statements. Checking the correspondence with the paper also requires reading the definitions and assumptions.
