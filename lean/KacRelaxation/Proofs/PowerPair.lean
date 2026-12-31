-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Azimuth
public import KacRelaxation.Proofs.MaxwellTaylor

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation

theorem centered_power {k : ℝ} (hk : 2 ≤ k) : ∃ C : ℝ, 0 < C ∧ CenteredPower k C :=
  maxwell_taylor hk

theorem diagonal_energy {k C : ℝ} (ht : CenteredPower k C) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ energyDrift k C x x := by
  have h := ht x x (1/2) 0 hx hx (by norm_num) le_rfl (by nlinarith)
  have he : (1 - (1:ℝ)/2)*x + 1/2*x = x := by ring
  have he' : (1:ℝ)/2*x + (1-1/2)*x = x := by ring
  simp only [he, he', add_zero, sub_zero] at h
  have hh := h hx hx hx hx
  unfold energyDrift
  linarith only [hh]

theorem symmetric_change {k C : ℝ} (ht : CenteredPower k C)
    {x y d z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hd : 0 ≤ d) (hd' : d ≤ 1/2)
    (hz : z^2 ≤ 4*d*x*y) {v w u u' : V}
    (ha : ‖post v w u‖ ^ 2 = (1-d)*x+d*y+z)
    (ha' : ‖post v w u'‖ ^ 2 = (1-d)*x+d*y-z)
    (hb : ‖post v w (-u)‖ ^ 2 = d*x+(1-d)*y-z)
    (hb' : ‖post v w (-u')‖ ^ 2 = d*x+(1-d)*y+z)
    (he : ‖v‖ ^ 2 = x ∧ ‖w‖ ^ 2 = y ∨ ‖v‖ ^ 2 = y ∧ ‖w‖ ^ 2 = x) :
    (energyChange k v w u + energyChange k v w u') / 2 ≤ d * energyDrift k C x y := by
  have hh := ht x y d z hx hy hd hd' hz
    ((sq_nonneg _).trans_eq ha) ((sq_nonneg _).trans_eq ha')
    ((sq_nonneg _).trans_eq hb') ((sq_nonneg _).trans_eq hb)
  have hs (a : V) : ‖a‖ ^ (2*k) = (‖a‖ ^ 2) ^ k := by
    rw [Real.rpow_mul (norm_nonneg _), Real.rpow_two]
  rcases he with ⟨hv,hw⟩|⟨hv,hw⟩ <;>
    simp only [energyChange, hs, ha, ha', hb, hb', hv, hw, energyDrift] <;>
    linarith only [hh]

end KacRelaxation
