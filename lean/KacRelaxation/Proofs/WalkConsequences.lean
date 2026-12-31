-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.CircleOrbit
public import KacRelaxation.Proofs.CircleMix
public import KacRelaxation.Proofs.PairJensen
public import KacRelaxation.Proofs.TwoParticle
public import KacRelaxation.Proofs.Power
public import KacRelaxation.Proofs.WalkDecay

@[expose] public section
noncomputable section
open MeasureTheory

namespace KacRelaxation

/-- With two particles a uniform rotation resamples the entire state. -/
theorem two_particle_bound (F : Walk 0 → ℝ) (hf : Density (σ 0) F) (hb : Bdd (σ 0) F) :
    ENNReal.ofReal (2 * h (σ 0) F) ≤ walkD F := by
  let _ := walk_probability 0
  exact two_of_product (walk_pair_law walk_orbit_same)
    (fun _ hG hB => independent_diss hG hB) F hf hb

/-- Corollary 2.2 from the linear estimate for three or more particles. -/
theorem all_powers (hl : WalkLinear) {k : ℝ} (hk : 1 < k) : WalkPower k :=
  cor_allk hk hl fun F hf _ hb => two_particle_bound F hf hb

/-- Theorem 2.3 with the linear estimate, moment control and dissipation displayed. -/
theorem walk_decay {k : ℝ} (hk : 1 < k) (hl : WalkLinear)
    (he : WalkEntropyLaw) (hm : WalkMoments k) : WalkDecay k :=
  decay_from_power hk (all_powers hl hk) he hm

end KacRelaxation
