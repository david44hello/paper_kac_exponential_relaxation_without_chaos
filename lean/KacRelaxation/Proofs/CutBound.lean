-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Maxwell
public import KacRelaxation.Proofs.GasBalance
public import KacRelaxation.Proofs.Frequency
public import KacRelaxation.Proofs.GainCount
public import KacRelaxation.Proofs.WeightBounds

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation

open InnerProductGeometry
variable {n : ℕ} {b : Kernel} {γ B : ℝ}

theorem Cutoff.bound (hb : Cutoff b) :
    ∃ A : ℝ, 0 < A ∧ ∀ θ ∈ Icc (0:ℝ) π, b θ ≤ A := by
  obtain ⟨C,hC⟩ := hb.2.2
  refine ⟨max 1 (max C (b 0)), lt_of_lt_of_le zero_lt_one (le_max_left ..), ?_⟩
  intro θ hθ
  apply le_trans _ (le_max_right ..)
  rcases hθ.1.eq_or_lt with h|h
  · rw [← h]
    exact le_max_right ..
  · exact (hC θ ⟨h,hθ.2⟩).trans (le_max_left ..)

theorem cut_rate_bound (hb : Cutoff b) (hγ : 0 ≤ γ) (n : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ i j : Idx n, ∀ v : Gas n, energy v = 3 * Count n →
      ∀ u, rate γ b (v i) (v j) u ∈ Icc 0 A := by
  obtain ⟨B,hB,hb'⟩ := hb.bound
  refine ⟨12 ^ (γ/2) * Count n ^ (γ/2) * B, by unfold Count; positivity,
    fun i j v hv u => ⟨rate_nonneg hb.1 _ _ _ _, ?_⟩⟩
  have hθ : angle (v i - v j) u ∈ Icc (0:ℝ) π := ⟨angle_nonneg .., angle_le_pi ..⟩
  exact mul_le_mul (relative_rate hγ v hv i j) (hb' _ hθ) (hb.1.2 _ hθ)
    (by unfold Count; positivity)

theorem gas_generator_meas (hb : Angular b) (γ : ℝ) {φ : Gas n → ℝ} (hm : Measurable φ) :
    Measurable (gasGenerator γ b φ) := by
  let _ := angle_probability
  refine measurable_const.mul (Finset.measurable_fun_sum _ fun i _ =>
    Finset.measurable_fun_sum _ fun j _ => ?_)
  let g := fun p : Gas n × V =>
    rate γ b (p.1 i) (p.1 j) p.2 * (φ (changePair i j p.1 p.2) - φ p.1)
  have hg : Measurable g := (gas_rate_meas i j γ hb).mul
    ((hm.comp (gas_change_meas i j)).sub (hm.comp measurable_fst))
  exact (hg.stronglyMeasurable.integral_prod_right' (ν := angular)).measurable

theorem gas_generator_bound (hb : Cutoff b) (hγ : 0 ≤ γ) {φ : Gas n → ℝ}
    (hp : ∀ v, |φ v| ≤ B) :
    ∃ C, ∀ᵐ v ∂πN n, |gasGenerator γ b φ v| ≤ C := by
  let _ := angle_probability
  obtain ⟨A,hA,ha⟩ := cut_rate_bound hb hγ n
  refine ⟨|(Count n - 1)⁻¹| * ∑ i : Idx n, ∑ _j ∈ Finset.Ioi i, A*(B+B), ?_⟩
  filter_upwards [gas_shell n] with v hv
  rw [gasGenerator, abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_))
  rw [← Real.norm_eq_abs]
  refine le_trans (norm_integral_le_of_norm_le_const (C := A * (B+B)) ?_) (by simp)
  filter_upwards with u
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ha i j v hv.1 u).1]
  exact mul_le_mul (ha i j v hv.1 u).2
    ((abs_sub _ _).trans (add_le_add (hp _) (hp _))) (abs_nonneg _) hA.le

theorem bounded_generator (hb : Cutoff b) {k : ℝ} (hk : 2 ≤ k) (n : ℕ) :
    Measurable (gasGenerator (n := n) 0 b (maxwellTest k)) ∧
      ∃ D, ∀ᵐ v ∂πN n, |gasGenerator 0 b (maxwellTest k) v| ≤ D := by
  constructor
  · apply gas_generator_meas hb.1
    unfold maxwellTest
    apply Measurable.ite (measurableSet_eq_fun (by unfold energy; fun_prop) measurable_const)
    · fun_prop
    · exact measurable_const
  have hn : 0 < Count n := by unfold Count; positivity
  have hk' : 0 ≤ k := by linarith
  refine gas_generator_bound hb le_rfl (B := (Count n)⁻¹ *
    ∑ _i : Idx n, (3 * Count n)^k) ?_
  intro v
  unfold maxwellTest
  split
  next hv =>
    rw [abs_of_nonneg (by positivity)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Real.rpow_mul (norm_nonneg _), Real.rpow_two, ← hv]
    exact Real.rpow_le_rpow (sq_nonneg _) (Finset.single_le_sum (f := fun j => ‖v j‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ _)) hk'
  next => rw [abs_zero]; positivity

end KacRelaxation
