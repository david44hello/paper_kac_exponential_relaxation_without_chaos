-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.ClusterBasic
public import KacRelaxation.Proofs.LogTestBound

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation.Cluster

open Sphere
variable {n : ℕ} {t : ℝ}

def scoreMean (n : ℕ) (t : ℝ) := ∫ v, level t v * trial t v ∂πN n

theorem trial_entropy (n : ℕ) (ht : 0 < t) :
    H (πN n) (trial t) = 6 * t * scoreMean n t - log (Z n t) := by
  let _ := gas_probability n
  have hl : Boxed (level (n := n) t) (Count n) := ⟨level_meas n t, level_bound t⟩
  have hf := trial_box n ht.le
  have hi := (hl.product hf).integrable (μ := πN n)
  calc
    _ = ∫ v, 6 * t * (level t v * trial t v) - log (Z n t) * trial t v ∂πN n := by
      apply integral_congr_ae
      filter_upwards with v
      rw [trial_log ht.le]
      ring
    _ = _ := by
      rw [integral_sub (hi.const_mul _) (hf.integrable.const_mul _), integral_const_mul,
        integral_const_mul, (trial_density n ht.le).mass, mul_one, scoreMean]

theorem half_weight (n : ℕ) (ht : 0 < t) (hp : Partition n t) :
    log (Z n t) - t/4 ≤ 3 * t * scoreMean n t := by
  let _ := gas_probability n
  have hl : Boxed (level (n := n) t) (Count n) := ⟨level_meas n t, level_bound t⟩
  have hf := trial_box n ht.le
  have hi := (hl.product hf).integrable (μ := πN n)
  have hw := (weight_box n ht.le).integrable (μ := πN n)
  have hz := z_pos n ht.le
  let c := log (Z n t) - t / 4 + 1
  have hpt (v : Gas n) : c * trial t v ≤
      3 * t * (level t v * trial t v) + weight t v / exp (t/4) := by
    have hu : 0 < weight t v := exp_pos _
    have hfv : 0 < trial t v := div_pos (pow_pos hu 2) hz
    have hh := mul_le_mul_of_nonneg_right
      (Real.add_one_le_exp (log (Z n t) - t / 4 - log (weight t v))) hfv.le
    have hs : exp (log (Z n t) - t / 4 - log (weight t v)) * trial t v =
        weight t v / exp (t/4) := by
      rw [exp_sub, exp_sub, exp_log hu, exp_log hz]
      unfold trial
      field_simp
    rw [hs, show log (weight t v) = 3 * t * level t v from Real.log_exp _] at hh
    unfold c
    linarith only [hh]
  have h₁ : Integrable (fun v => c * trial t v) (πN n) := hf.integrable.const_mul _
  have h₂ : Integrable (fun v => 3*t*(level t v * trial t v)) (πN n) := hi.const_mul _
  have h₃ : Integrable (fun v => weight t v / exp (t/4)) (πN n) := hw.div_const _
  have hh := integral_mono h₁ (h₂.add h₃) hpt
  simp only [Pi.add_apply] at hh
  rw [integral_const_mul, (trial_density n ht.le).mass, integral_add h₂ h₃,
    integral_const_mul, integral_div] at hh
  have hu := (div_le_one (exp_pos (t/4))).mpr hp.1
  unfold c at hh
  unfold scoreMean
  linarith only [hh,hu]

theorem cluster_estimates (hn : 1 ≤ n) (ht : 0 < t) (hp : Partition n t) :
    Count n - 3 ≤ scoreMean n t ∧ t/3 ≤ h (πN n) (trial t) := by
  have hs := half_weight n ht hp
  have hz := (Real.le_log_iff_exp_le (z_pos n ht.le)).mpr hp.2
  have hc : Count n = (n:ℝ)+2 := by unfold Count; push_cast; rfl
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  constructor
  · rw [hc]
    apply le_of_mul_le_mul_left _ ht
    linarith only [hs,hz,ht]
  · rw [h, trial_entropy n ht, le_div_iff₀ (by unfold Count; positivity : 0 < Count n), hc]
    linarith only [hs,hz,ht,mul_le_mul_of_nonneg_right hn' ht.le]

end KacRelaxation.Cluster
