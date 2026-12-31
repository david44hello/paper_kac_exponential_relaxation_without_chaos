-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.ClusterFlux
public import KacRelaxation.Proofs.ClusterLower

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation.Cluster

variable {n : ℕ} {γ t C : ℝ} {b : Kernel}

theorem flux_bound (hn : 1 ≤ n) (ht : 0 < t) (hp : Partition n t)
    (hc : 0 < C)
    (hr : ∀ v : Gas n, energy v = 3 * Count n →
      (∫⁻ u, ENNReal.ofReal (rate γ b (v 0) (v 1) u) ∂angular) ≤ ENNReal.ofReal C) :
    flow γ b 0 1 (directed (n := n) t) ≤ ENNReal.ofReal (C * (6*t) * (6 / Count n)) := by
  let _ := gas_probability n
  let g := fun v : Gas n => 6*t*(available t v * trial t v)
  have hb := (available_box n t).product (trial_box n ht.le)
  have hi : Integrable g (πN n) := hb.integrable.const_mul _
  have h0 (x : Gas n) : 0 ≤ g x := mul_nonneg (by positivity) (hb.bound x).1
  calc
    _ ≤ ∫⁻ v, ENNReal.ofReal C * ENNReal.ofReal (g v) ∂πN n := by
      apply lintegral_mono_ae
      filter_upwards [gas_shell n] with v hv
      calc
        _ ≤ ∫⁻ u, ENNReal.ofReal (rate γ b (v 0) (v 1) u) * ENNReal.ofReal (g v) ∂angular := by
          apply lintegral_mono_ae
          filter_upwards [angular_unit] with u hu
          exact mul_le_mul' le_rfl (directed_bound v ht u hu)
        _ ≤ _ := by
          rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
          exact mul_le_mul' (hr v hv.1) le_rfl
    _ = ENNReal.ofReal (C * ∫ v, g v ∂πN n) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul hc.le,
        ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ h0)]
    _ ≤ _ := by
      unfold g
      rw [integral_const_mul, ← mul_assoc]
      exact ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (available_mean hn ht hp) (by positivity))

theorem trial_ratio (hb : Angular b) (hr : Balance) (hc : 0 < C)
    (hfreq : ∀ v : Gas n, energy v = 3 * Count n →
      (∫⁻ u, ENNReal.ofReal (rate γ b (v 0) (v 1) u) ∂angular) ≤
        ENNReal.ofReal (C * Count n ^ (γ/2)))
    (hn : 1 ≤ n) (ht : 0 < t) (hp : Partition n t) :
    gasD γ b (trial (n := n) t) ≤
      ENNReal.ofReal (216 * C * Count n ^ (γ/2-1) * h (πN n) (trial t)) := by
  have hN : 0 < Count n := by unfold Count; positivity
  have hf := flux_bound hn ht hp (by positivity : 0 < C * Count n ^ (γ/2)) hfreq
  refine (direct_flow hb hr ht).trans ?_
  refine le_trans (b := (_ + _ : ℝ≥0∞)) (ENNReal.div_le_div_left (by norm_num : (1:ℝ≥0∞) ≤ 4)
    _ |>.trans (le_of_eq (div_one _))) ?_
  refine (add_le_add hf hf).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [Real.rpow_sub hN, Real.rpow_one]
  have hE := (cluster_estimates hn ht hp).2
  have hU := mul_le_mul_of_nonneg_left hE
    (show 0 ≤ 216 * C * Count n ^ (γ/2) / Count n by positivity)
  convert hU using 1 <;> ring

theorem sharp_order (h : CollisionGeometry) (hv : LocalVolumes) (hγ : 0 ≤ γ)
    (hb : Angular b) (hfin : angularMass b < ∞) : OrderUpper γ b := by
  obtain ⟨D,hD,hfreq⟩ := frequency_bound h hγ hb hfin
  refine ⟨216*D, by positivity, ?_⟩
  intro n hn ε hε
  obtain ⟨t,ht,hp⟩ := partition_exists hv hn
  have hr := trial_ratio hb (gas_balance h) hD (hfreq n 0 1) hn ht hp
  have hh := (show 0 < t/3 by positivity).trans_le (cluster_estimates hn ht hp).2
  refine ⟨trial t, trial_density n ht.le, trial_symm n t, ((trial_box n ht.le).part _).bdd, hh,
    hr.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hε.le) hh.le

end KacRelaxation.Cluster
