-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace KacRelaxation

private lemma level_mul_log_lower {z : ℝ} (hz : 0 < z) :
    -1 ≤ z * log z := by
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hz)
  rw [Real.log_inv] at h
  have h' := mul_le_mul_of_nonneg_left h hz.le
  rw [mul_neg, mul_sub, mul_inv_cancel₀ hz.ne', mul_one] at h'
  linarith only [h', hz]

private lemma level_pointwise {A q z : ℝ} (hA : 0 < A) (hq : 0 ≤ q)
    (hz : 0 ≤ z) (hb : z ≤ exp (A + q)) :
    (A + q) * (z * log (1 + exp (-q) * z)) ≤
      (A + q) * z + A * (z * log z + 1) := by
  rcases hz.eq_or_lt with hzero | hz
  · subst z
    simpa using hA.le
  have hsum : 0 < A + q := add_pos_of_pos_of_nonneg hA hq
  have hm : 0 ≤ (A + q) * z := mul_nonneg hsum.le hz.le
  have hcancel : exp (-q) * exp q = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [← mul_assoc]
  rcases le_total z (exp q) with hsmall | hlarge
  · have ht : exp (-q) * z ≤ 1 := by
      calc
        _ ≤ exp (-q) * exp q :=
          mul_le_mul_of_nonneg_left hsmall (Real.exp_pos _).le
        _ = 1 := hcancel
    have hp : 0 < 1 + exp (-q) * z := by positivity
    have hlog : log (1 + exp (-q) * z) ≤ 1 := by
      linarith only [Real.log_le_sub_one_of_pos hp, ht]
    have hent : 0 ≤ A * (z * log z + 1) :=
      mul_nonneg hA.le (by linarith only [level_mul_log_lower hz])
    calc
      _ ≤ (A + q) * z * 1 := mul_le_mul_of_nonneg_left hlog hm
      _ = (A + q) * z := mul_one _
      _ ≤ _ := le_add_of_nonneg_right hent
  · have ht : 1 ≤ exp (-q) * z := by
      calc
        1 = exp (-q) * exp q := hcancel.symm
        _ ≤ exp (-q) * z :=
          mul_le_mul_of_nonneg_left hlarge (Real.exp_pos _).le
    have hlog : log (1 + exp (-q) * z) ≤ 1 + (log z - q) := by
      calc
        _ ≤ log (2 * (exp (-q) * z)) :=
          Real.log_le_log (by positivity) (by linarith only [ht])
        _ = log 2 + (-q + log z) := by
          rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0)
            (mul_pos (Real.exp_pos (-q)) hz).ne',
            Real.log_mul (Real.exp_pos (-q)).ne' hz.ne', Real.log_exp]
        _ ≤ _ := by
          linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hlogz : log z ≤ A + q := by
      simpa only [Real.log_exp] using Real.log_le_log hz hb
    have hfac : (A + q) * (log z - q) ≤ A * log z := by
      calc
        _ = A * log z + q * log z - q * (A + q) := by ring
        _ ≤ A * log z := by
          exact sub_le_iff_le_add.mpr
            (add_le_add le_rfl (mul_le_mul_of_nonneg_left hlogz hq))
    calc
      _ ≤ (A + q) * z * (1 + (log z - q)) :=
        mul_le_mul_of_nonneg_left hlog hm
      _ = (A + q) * z + ((A + q) * (log z - q)) * z := by ring
      _ ≤ (A + q) * z + (A * log z) * z :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right hfac hz.le)
      _ = (A + q) * z + A * (z * log z) := by ring
      _ ≤ _ := add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hA.le)

theorem level_mass {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {G : Ω → ℝ} {A q ε : ℝ} (hA : 0 < A) (hq : 0 ≤ q) (he : 0 ≤ ε)
    (hmeas : Measurable G) (hnn : ∀ᵐ x ∂μ, 0 ≤ G x)
    (hbound : ∀ᵐ x ∂μ, G x ≤ exp (A+q)) (hmass : ∫ x, G x ∂μ = 1)
    (hent : ∫ x, G x * log (G x) ∂μ ≤ ε*(A+q)) :
    ∫ x, G x * log (1 + exp (-q) * G x) ∂μ ≤ ε*A + 2 := by
  have hsum : 0 < A + q := add_pos_of_pos_of_nonneg hA hq
  have hOne : Integrable (fun _ : Ω => (1 : ℝ)) μ := integrable_const _
  have hG : Integrable G μ := by
    refine (integrable_const (μ := μ) (exp (A + q))).mono'
      hmeas.aestronglyMeasurable ?_
    filter_upwards [hnn, hbound] with x hx hb
    simpa only [Real.norm_eq_abs, abs_of_nonneg hx] using hb
  have hEnt : Integrable (fun x => G x * log (G x)) μ := by
    refine ((hG.mul_const (A + q)).add hOne).mono' ?_ ?_
    · exact (hmeas.mul (Real.measurable_log.comp hmeas)).aestronglyMeasurable
    · filter_upwards [hnn, hbound] with x hx hb
      change ‖G x * log (G x)‖ ≤ G x * (A + q) + 1
      rw [Real.norm_eq_abs]
      rcases hx.eq_or_lt with hxzero | hxpos
      · norm_num [← hxzero]
      have hlog : log (G x) ≤ A + q := by
        simpa only [Real.log_exp] using Real.log_le_log hxpos hb
      rw [abs_le]
      constructor
      · linarith only [level_mul_log_lower hxpos, mul_nonneg hxpos.le hsum.le]
      · linarith only [mul_le_mul_of_nonneg_left hlog hxpos.le]
  have hpoint : ∀ᵐ x ∂μ,
      (A + q) * (G x * log (1 + exp (-q) * G x)) ≤
        (A + q) * G x + A * (G x * log (G x) + 1) := by
    filter_upwards [hnn, hbound] with x hx hb
    exact level_pointwise hA hq hx hb
  have hfirst : Integrable (fun x => (A + q) * G x) μ :=
    hG.const_mul (A + q)
  have hsecond : Integrable (fun x => A * (G x * log (G x) + 1)) μ :=
    (hEnt.add hOne).const_mul A
  have hright : Integrable
      (fun x => (A + q) * G x + A * (G x * log (G x) + 1)) μ :=
    hfirst.add hsecond
  have hleft : Integrable
      (fun x => (A + q) * (G x * log (1 + exp (-q) * G x))) μ := by
    refine hright.mono' ?_ ?_
    · have hm : Measurable (fun x => 1 + exp (-q) * G x) :=
        measurable_const.add (measurable_const.mul hmeas)
      exact (measurable_const.mul
        (hmeas.mul (Real.measurable_log.comp hm))).aestronglyMeasurable
    · filter_upwards [hnn, hpoint] with x hx hp
      have hl : 0 ≤ log (1 + exp (-q) * G x) :=
        Real.log_nonneg
          (le_add_of_nonneg_right (mul_nonneg (Real.exp_pos _).le hx))
      have hnonneg := mul_nonneg hsum.le (mul_nonneg hx hl)
      simpa only [Real.norm_eq_abs, abs_of_nonneg hnonneg] using hp
  have hi := integral_mono_ae hleft hright hpoint
  have hone : (∫ _x : Ω, (1 : ℝ) ∂μ) = 1 := by
    simp [MeasureTheory.integral_const]
  rw [integral_const_mul, integral_add hfirst hsecond,
    integral_const_mul, integral_const_mul, integral_add hEnt hOne,
    hmass, hone] at hi
  refine le_of_mul_le_mul_left ?_ hsum
  calc
    _ ≤ (A + q) * 1 + A * ((∫ x, G x * log (G x) ∂μ) + 1) := hi
    _ ≤ (A + q) * 1 + A * (ε * (A + q) + 1) :=
      add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (add_le_add hent le_rfl) hA.le)
    _ ≤ (A + q) * 1 + A * (ε * (A + q) + 1) + q :=
      le_add_of_nonneg_right hq
    _ = (A + q) * (ε * A + 2) := by ring

end KacRelaxation
