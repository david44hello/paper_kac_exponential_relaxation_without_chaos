-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.PruneGas

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation

namespace Shell

variable {n : ℕ} {γ a m : ℝ} {b : Kernel} {f : Gas n → ℝ}

open InnerProductGeometry

lemma cap_bound (a : ℝ) (hm : 0 < m) (θ : ℝ) : capPair a m θ ≤ 2*m := by
  have h (t : ℝ) : lobe a m t ≤ m := max_le hm.le (min_le_left _ _)
  rw [capPair,two_mul]
  exact add_le_add (h θ) (h _)

lemma cap_mass (ha : 0 < a) (ha' : a ≤ π) (hm : 0 < m) :
    ∃ z : ℝ, 0 < z ∧ angularMass (capPair a m) = ENNReal.ofReal z := by
  let g := fun t => capPair a m t * sin t
  have hc : Continuous g := (continuous_pair _ _).mul continuous_sin
  have h0 : ∀ t ∈ Ioc 0 π, 0 ≤ g t := fun t ht =>
    mul_nonneg (pair_nonneg ..) (sin_nonneg_of_nonneg_of_le_pi ht.1.le ht.2)
  have hpos : 0 < ∫ x in (0:ℝ)..π, g x := by
    refine intervalIntegral.integral_pos pi_pos hc.continuousOn h0
      ⟨a/2,⟨by linarith,by linarith⟩,?_⟩
    exact mul_pos (cap_pos ha hm) (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
  rw [intervalIntegral.integral_of_le pi_pos.le] at hpos
  have hi : IntegrableOn g (Ioc 0 π) volume :=
    (hc.integrableOn_Icc (a:=0) (b:=π)).mono_set Ioc_subset_Icc_self
  exact ⟨_,hpos,(ofReal_integral_eq_lintegral_ofReal hi
    ((ae_restrict_mem measurableSet_Ioc).mono h0)).symm⟩

lemma charge_split {i j : Idx n} (h : CollisionGeometry)
    (hγ : 0 ≤ γ) (hm : 0 < m) (x : Gas n) (hx : 1/2 ≤ ‖x i - x j‖)
    (B : Set (Gas n)) (hB : MeasurableSet B) :
    ENNReal.ofReal ((1/2:ℝ)^γ) * (angularMass (capPair a m) / 2) ≤
      ENNReal.ofReal ((1/2:ℝ)^γ * (2*m)) * resample i j x B +
      pairJump γ (capPair a m) i j x Bᶜ := by
  let c := (1/2:ℝ)^γ
  have hc : 0 < c := rpow_pos_of_pos (by norm_num) _
  have hv : x i - x j ≠ 0 := norm_pos_iff.mp (by linarith)
  let A := changePair i j x ⁻¹' B
  have hA : MeasurableSet A := (change_meas i j x) hB
  rw [← h.polar _ hv _ (cap_angular a m),← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_add_compl _ hA, resample, Measure.map_apply (change_meas i j x) hB,
    pairJump, Measure.map_apply (change_meas i j x) hB.compl,
    withDensity_apply _ ((change_meas i j x) hB.compl)]
  apply add_le_add
  · rw [← setLIntegral_const]
    apply lintegral_mono
    intro u
    rw [ENNReal.ofReal_mul hc.le]
    exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (cap_bound a hm _)) _
  · apply lintegral_mono
    intro u
    change ENNReal.ofReal ((1/2:ℝ)^γ) * ENNReal.ofReal (capPair a m (angle (x i-x j) u)) ≤
      ENNReal.ofReal (rate γ (capPair a m) (x i) (x j) u)
    rw [rate,ENNReal.ofReal_mul (rpow_nonneg (norm_nonneg _) _)]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (rpow_le_rpow (by norm_num) hx hγ)) _

end Shell

end KacRelaxation
