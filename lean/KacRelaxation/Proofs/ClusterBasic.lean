-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Cluster
public import KacRelaxation.Proofs.GasReference
public import KacRelaxation.Proofs.Boxed

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation.Cluster

open Sphere
variable {n : ℕ} {t : ℝ}

theorem point_nonneg (t : ℝ) (x : V) : 0 ≤ point t x := le_max_left ..
theorem point_le (t : ℝ) (x : V) : point t x ≤ 1 :=
  max_le zero_le_one (sub_le_self _ (sq_nonneg _))

theorem level_bound (t : ℝ) (v : Gas n) : level t v ∈ Icc 0 (Count n) := by
  refine ⟨Finset.sum_nonneg fun _ _ => point_nonneg _ _, ?_⟩
  calc
    _ ≤ ∑ _i : Idx n, (1:ℝ) := Finset.sum_le_sum fun _ _ => point_le _ _
    _ = _ := by simp [Count]

theorem point_meas (t : ℝ) : Measurable (point t) := by unfold point; fun_prop

theorem level_meas (n : ℕ) (t : ℝ) : Measurable (level (n := n) t) :=
  Finset.measurable_fun_sum _ fun i _ => (point_meas t).comp (measurable_pi_apply i)

theorem weight_box (n : ℕ) (ht : 0 ≤ t) :
    Boxed (weight (n := n) t) (exp (3*t*Count n)) := by
  refine ⟨(measurable_const.mul (level_meas n t)).exp, fun v =>
    ⟨(exp_pos _).le, Real.exp_le_exp.mpr ?_⟩⟩
  exact mul_le_mul_of_nonneg_left (level_bound _ _).2 (by positivity)

theorem sq_box (n : ℕ) (ht : 0 ≤ t) :
    Boxed (fun v : Gas n => weight t v ^ 2) (exp (3*t*Count n) ^ 2) := by
  have hb := weight_box n ht
  exact ⟨hb.meas.pow_const _, fun v => ⟨sq_nonneg _,
    pow_le_pow_left₀ (hb.bound v).1 (hb.bound v).2 _⟩⟩

theorem z_pos (n : ℕ) (ht : 0 ≤ t) : 0 < Z n t := by
  let _ := gas_probability n
  have h : (1:ℝ) ≤ ∫ v, weight t v ^ 2 ∂πN n := by
    have hm (v : Gas n) : 1 ≤ weight t v ^ 2 := by
      have hh : 1 ≤ weight t v := Real.one_le_exp_iff.mpr
        (mul_nonneg (by positivity) (level_bound t v).1)
      nlinarith
    simpa using integral_mono (integrable_const (μ := πN n) (1:ℝ)) (sq_box n ht).integrable hm
  exact zero_lt_one.trans_le h

theorem trial_box (n : ℕ) (ht : 0 ≤ t) :
    Boxed (trial (n := n) t) (exp (3*t*Count n) ^ 2 / Z n t) := by
  have hb := sq_box n ht
  have hz := z_pos n ht
  exact ⟨hb.meas.div_const _, fun v => ⟨div_nonneg (sq_nonneg _) hz.le,
    div_le_div_of_nonneg_right (hb.bound v).2 hz.le⟩⟩

theorem trial_density (n : ℕ) (ht : 0 ≤ t) : Density (πN n) (trial t) := by
  have hb := trial_box n ht
  refine ⟨hb.meas, (hb.part _).nonneg, ?_⟩
  unfold trial
  rw [integral_div]
  exact div_self (z_pos n ht).ne'

theorem trial_symm (n : ℕ) (t : ℝ) : Symmetric (πN n) (trial t) := by
  intro p
  filter_upwards with v
  have he : level t (v ∘ p) = level t v := Equiv.sum_comp p (fun i => point t (v i))
  rw [trial, trial, weight, weight, he]

theorem trial_log (ht : 0 ≤ t) (v : Gas n) : log (trial t v) =
    6 * t * level t v - log (Z n t) := by
  unfold trial weight
  rw [Real.log_div (by positivity) (z_pos n ht).ne', Real.log_pow, Real.log_exp]
  push_cast
  ring

theorem rest_meas (A : Finset (Idx n)) (r : ℝ) : MeasurableSet (rests A r) := by
  unfold rests
  rw [Set.setOf_forall]
  refine MeasurableSet.iInter fun i => ?_
  rw [Set.setOf_forall]
  exact MeasurableSet.iInter fun _ => measurableSet_le (measurable_pi_apply i).norm measurable_const

end KacRelaxation.Cluster
