-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.Boxed
public import KacRelaxation.Proofs.WeightBounds

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation.Sphere

private lemma mul_log_div {x m : ℝ} (hm : m ≠ 0) :
    (x / m) * log (x / m) = (x * log x - log m * x) / m := by
  by_cases hx : x = 0
  · subst hx
    simp
  · rw [Real.log_div hx hm]
    ring

private lemma H_div {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {g : Ω → ℝ} {B m : ℝ} (hg : Boxed g B) (hm : m ≠ 0) :
    H μ (fun x => g x / m) = (H μ g - log m * ∫ x, g x ∂μ) / m := by
  simp only [H]
  have hpoint : (fun x => (g x / m) * log (g x / m)) =
      fun x => (g x * log (g x) - log m * g x) / m := by
    ext x
    exact mul_log_div hm
  rw [hpoint, integral_div, integral_sub hg.entropy (hg.integrable.const_mul (log m)),
    integral_const_mul]

private lemma defect_div {n : ℕ} {f : Field n} {B m : ℝ} (hf : Boxed f B) (hm : m ≠ 0)
    (e : Edge n) (x : Walk n) :
    defect e (fun v => f v / m) x = defect e f x / m := by
  letI := angleLaw_probability
  have h1 : circle e (fun v => (f v / m) * log (f v / m)) x =
      (circle e (fun v => f v * log (f v)) x - log m * circle e f x) / m := by
    simpa only [circle, H] using H_div (μ := angleLaw) (hf.orbit e x) hm
  have h2 : circle e (fun v => f v / m) x = circle e f x / m := by
    unfold circle
    rw [integral_div]
  simp only [defect, h1, h2]
  rw [mul_log_div hm]
  ring

private lemma weighted_div {n : ℕ} {f : Field n} {B m : ℝ} (hf : Boxed f B) (hm : m ≠ 0)
    (e : Edge n) :
    weighted e (fun v => f v / m) = weighted e f / m := by
  simp only [weighted]
  have hpoint : (fun v => (5 + radiusSq e v) * defect e (fun v => f v / m) v) =
      fun v => ((5 + radiusSq e v) * defect e f v) / m := by
    ext v
    rw [defect_div hf hm e v]
    ring
  rw [hpoint, integral_div]

theorem unnormalized_weight (hw : Weighted) {n : ℕ} (hn : 1 ≤ n)
    {f : Field n} {B : ℝ} (hf : Boxed f B) :
    Count n * (H (σ n) f - (∫ v, f v ∂σ n) * log (∫ v, f v ∂σ n)) ≤
      ∑ e : Edge n, weighted e f := by
  letI := walk_probability n
  set m := ∫ v, f v ∂σ n with hm_def
  have hm_nonneg : 0 ≤ m := (hf.mean (μ := σ n)).1
  rcases eq_or_lt_of_le hm_nonneg with hm0 | hm_pos
  · have hf0 : f =ᵐ[σ n] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae
        (Filter.Eventually.of_forall fun x => (hf.bound x).1)
        (hf.integrable (μ := σ n))).mp (hm_def.symm.trans hm0.symm)
    have hH0 : H (σ n) f = 0 := by
      simp only [H]
      have hfl0 : (fun v => f v * log (f v)) =ᵐ[σ n] fun _ => 0 := by
        filter_upwards [hf0] with v hv
        rw [Pi.zero_apply] at hv
        rw [hv]
        simp
      rw [integral_congr_ae hfl0, integral_zero]
    rw [hH0, ← hm0]
    simp only [zero_mul, sub_zero, mul_zero]
    exact Finset.sum_nonneg fun e _ =>
      integral_nonneg fun v =>
        mul_nonneg
          (add_nonneg (by norm_num) (add_nonneg (sq_nonneg (v e.1)) (sq_nonneg (v e.2.val))))
          (hf.gap_nonneg e v)
  · have hm_ne : m ≠ 0 := hm_pos.ne'
    let g : Field n := fun v => f v / m
    have hg_dens : Density (σ n) g :=
      { meas := hf.meas.div_const m
        nonneg := Filter.Eventually.of_forall fun x => div_nonneg (hf.bound x).1 hm_pos.le
        mass := by
          change (∫ x, f x / m ∂σ n) = 1
          rw [integral_div, ← hm_def]
          exact div_self hm_ne }
    have hg_bdd : Bdd (σ n) g :=
      ⟨B / m, Filter.Eventually.of_forall fun x =>
        div_le_div_of_nonneg_right (hf.bound x).2 hm_pos.le⟩
    have hstep := hw n hn g hg_dens hg_bdd
    have hlhs : Count n * H (σ n) g =
        (Count n * (H (σ n) f - m * log m)) / m := by
      dsimp only [g]
      rw [H_div (μ := σ n) hf hm_ne, ← hm_def]
      ring
    have hrhs : (∑ e : Edge n, weighted e g) = (∑ e : Edge n, weighted e f) / m := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun e _ => weighted_div hf hm_ne e
    rw [hlhs, hrhs] at hstep
    have hmul := mul_le_mul_of_nonneg_right hstep hm_pos.le
    rw [div_mul_cancel₀ _ hm_ne, div_mul_cancel₀ _ hm_ne] at hmul
    exact hmul

end KacRelaxation.Sphere
