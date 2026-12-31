-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.MirrorMean
public import KacRelaxation.Proofs.GramEnergy
public import KacRelaxation.Proofs.Normalize

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation

open InnerProductGeometry

private theorem equal_pair (k : ℝ) (b : Kernel) (v : V) : maxwellPair b k v v = 0 := by
  have he (u : V) : post v v u = v := by
    simp only [post, sub_self, norm_zero, zero_smul, add_zero]
    module
  simp only [maxwellPair, he, sub_self, mul_zero, integral_zero]

theorem normalized_pair {k C : ℝ} (hk : 2 ≤ k) (ht : CenteredPower k C)
    {b : Kernel} (hb : Cutoff b) {r : ℝ} (hr : 0 < r)
    (he : ∀ a : V, a ≠ 0 → (∫ u, b (angle a u) * fraction (angle a u) ∂angular) = r) :
    MaxwellPairEstimate (fun θ => r⁻¹ * b θ) k 1 C := by
  intro v w
  rw [scale_pair]
  suffices r⁻¹ * maxwellPair b k v w ≤ energyDrift k C (‖v‖ ^ 2) (‖w‖ ^ 2) by
    simpa only [energyDrift, neg_mul, one_mul] using this
  by_cases h : v-w = 0
  · rw [sub_eq_zero.mp h, equal_pair, mul_zero]
    exact diagonal_energy ht (sq_nonneg _)
  have hm := mirror_mean hk hb h (C := C) fun u hu =>
    reflected_change ht h hu (transverse_variance v w u hu)
  rw [he _ h] at hm
  exact (inv_mul_le_iff₀ hr).mpr hm

end KacRelaxation
