-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section
open Real Set

namespace KacRelaxation.Create

/-- Exponential weight for the energy of a group of particles. -/
def wt (s τ u : ℝ) := exp ((1+τ*u)^s)
def slope (s τ u : ℝ) := s * τ * (1+τ*u)^(s-1)

variable {s τ u e E z x y : ℝ}

lemma wt_pos (s τ u : ℝ) : 0 < wt s τ u := exp_pos _

lemma wt_one (hτ : 0 ≤ τ) (hu : 0 ≤ u) : 1 ≤ wt s τ u :=
  one_le_exp (rpow_nonneg (by positivity) _)

lemma wt_mono (hs : 0 ≤ s) (hτ : 0 ≤ τ) (he : 0 ≤ e) (h : e ≤ E) :
    wt s τ e ≤ wt s τ E :=
  exp_le_exp.mpr (rpow_le_rpow (by positivity)
    (by linarith [mul_le_mul_of_nonneg_left h hτ]) hs)

lemma power_split (s : ℝ) (hE : 0 ≤ E) : (1+E)^s = (1+E)^(s-1)*(1+E) := by
  rw [← rpow_add_one (by linarith : (1+E) ≠ 0),sub_add_cancel]

lemma power_above (hs : 0 ≤ s) (hs1 : s ≤ 1) (hu : 0 ≤ u) (hE : 0 ≤ E) :
    (1+u)^s ≤ (1+E)^s + s*(1+E)^(s-1)*(u-E) := by
  have hp : 0 < 1+E := by linarith
  have hl : -1 ≤ (u-E)/(1+E) := by rw [le_div_iff₀ hp]; linarith
  have h := rpow_one_add_le_one_add_mul_self hl hs hs1
  have he : 1+u = (1+E)*(1+(u-E)/(1+E)) := by field_simp; ring
  calc
    (1+u)^s = (1+E)^s * (1+(u-E)/(1+E))^s := by
      conv_lhs => rw [he]
      exact mul_rpow hp.le (by linarith)
    _ ≤ (1+E)^s * (1 + s*((u-E)/(1+E))) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by
      rw [mul_add,mul_one,power_split s hE]
      field_simp

lemma power_below (hs1 : s ≤ 1) (he : 0 ≤ e) (h : e ≤ E) :
    (1+E)^s - (1+e)^s ≤ (E-e)*(1+E)^(s-1) := by
  have hr : (1+E)^(s-1) ≤ (1+e)^(s-1) :=
    rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)
  rw [power_split s (he.trans h),power_split s he]
  linarith only [mul_le_mul_of_nonneg_right hr (by linarith : 0 ≤ 1+e)]

lemma slope_nonneg (hs : 0 ≤ s) (hτ : 0 ≤ τ) (hu : 0 ≤ u) : 0 ≤ slope s τ u :=
  mul_nonneg (mul_nonneg hs hτ) (rpow_nonneg (by positivity) _)

/-- The exponent is concave. This is the only fact on it that is used for upper bounds. -/
lemma wt_above (hs : 0 ≤ s) (hs1 : s ≤ 1) (hτ : 0 ≤ τ) (hu : 0 ≤ u) (hE : 0 ≤ E) :
    wt s τ u ≤ exp (slope s τ E * (u-E)) * wt s τ E := by
  rw [wt,wt,← exp_add,exp_le_exp]
  have h := power_above hs hs1 (mul_nonneg hτ hu) (mul_nonneg hτ hE)
  unfold slope
  linarith only [h]

lemma wt_drop (hs : 0 ≤ s) (hs1 : s ≤ 1) (hτ : 0 ≤ τ) (hz : 0 ≤ z) (hz' : z ≤ E) :
    wt s τ (E-z) ≤ exp (-(slope s τ E * z)) * wt s τ E := by
  refine (wt_above hs hs1 hτ (sub_nonneg.mpr hz') (hz.trans hz')).trans_eq ?_
  ring_nf

lemma wt_cold (hs : 0 < s) (hs1 : s ≤ 1) (hτ : 0 ≤ τ) (he : 0 ≤ e) (h : e ≤ E) :
    wt s τ E ≤ exp ((E-e)*slope s τ E / s) * wt s τ e := by
  rw [wt,wt,← exp_add,exp_le_exp]
  have h := power_below hs1 (mul_nonneg hτ he) (mul_le_mul_of_nonneg_left h hτ)
  have hh : (E-e)*slope s τ E / s = (τ*E-τ*e)*(1+τ*E)^(s-1) := by
    unfold slope; field_simp
  rw [hh]
  linarith only [h]

lemma slope_le (hs : 0 ≤ s) (hs1 : s ≤ 1) (hτ : 0 ≤ τ) (hu : 0 ≤ u) : slope s τ u ≤ τ := by
  have h : (1+τ*u)^(s-1) ≤ 1 := rpow_le_one_of_one_le_of_nonpos
    (by linarith [mul_nonneg hτ hu]) (by linarith)
  have h' : s*τ ≤ τ := mul_le_of_le_one_left hτ hs1
  exact (mul_le_of_le_one_right (mul_nonneg hs hτ) h).trans h'

lemma slope_anti (hs : 0 ≤ s) (hs1 : s ≤ 1) (hτ : 0 ≤ τ) (he : 0 ≤ e) (h : e ≤ E) :
    slope s τ E ≤ slope s τ e :=
  mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos (by positivity)
    (by linarith [mul_le_mul_of_nonneg_left h hτ]) (by linarith)) (mul_nonneg hs hτ)

lemma slope_double (hs : 0 ≤ s) (hs1 : s ≤ 1) (hτ : 0 ≤ τ) (hu : 0 ≤ u) (hE : 0 ≤ E)
    (h : E ≤ 2*u) : slope s τ u ≤ 2 * slope s τ E := by
  have hp : 0 < 1+τ*E := by positivity
  have h1 : (1+τ*u)^(s-1) ≤ ((1+τ*E)/2)^(s-1) :=
    rpow_le_rpow_of_nonpos (by linarith) (by linarith [mul_le_mul_of_nonneg_left h hτ]) (by linarith)
  have h2 : ((1+τ*E)/2)^(s-1) ≤ 2*(1+τ*E)^(s-1) := by
    rw [div_eq_inv_mul,mul_rpow (by norm_num) hp.le]
    refine mul_le_mul_of_nonneg_right ?_ (rpow_nonneg hp.le _)
    rw [inv_rpow zero_le_two,← rpow_neg zero_le_two]
    simpa using rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ 2 by norm_num)
      (show -(s-1) ≤ (1:ℝ) by linarith)
  have := mul_le_mul_of_nonneg_left (h1.trans h2) (mul_nonneg hs hτ)
  unfold slope
  linarith only [this]

lemma slope_move (hs : 0 ≤ s) (hτ : 0 ≤ τ) (he : 0 ≤ e) (hx : 0 ≤ x) (h : x ≤ y) :
    x * slope s τ (e+x) ≤ y * slope s τ (e+y) := by
  have hy := hx.trans h
  have hP : 0 < 1+τ*(e+x) := by positivity
  have hR : 0 < 1+τ*(e+y) := by positivity
  have hle : 1+τ*(e+x) ≤ 1+τ*(e+y) := by linarith [mul_le_mul_of_nonneg_left h hτ]
  have h1 : x/(1+τ*(e+x)) ≤ y/(1+τ*(e+y)) := by
    rw [div_le_div_iff₀ hP hR]
    nlinarith [mul_le_mul_of_nonneg_left h (mul_nonneg hτ he)]
  have h2 := mul_le_mul h1 (rpow_le_rpow hP.le hle hs) (by positivity) (by positivity)
  have e1 : x * slope s τ (e+x) = s*τ*(x/(1+τ*(e+x)) * (1+τ*(e+x))^s) := by
    rw [slope,rpow_sub_one hP.ne']; ring
  have e2 : y * slope s τ (e+y) = s*τ*(y/(1+τ*(e+y)) * (1+τ*(e+y))^s) := by
    rw [slope,rpow_sub_one hR.ne']; ring
  rw [e1,e2]
  exact mul_le_mul_of_nonneg_left h2 (mul_nonneg hs hτ)

/-- The slope at the start of an interval is controlled by the slope at its end. -/
lemma slope_base (hs : 0 < s) (hs1 : s ≤ 1) (hτ : 0 ≤ τ) (he : 0 ≤ e) (hx : 0 ≤ x) :
    x * slope s τ e ≤ 2*(x*slope s τ (e+x)) + (2*(x*slope s τ (e+x))/s)^(1/s) := by
  have hn : 0 ≤ x*slope s τ (e+x) := mul_nonneg hx (slope_nonneg hs.le hτ (by linarith))
  rcases le_total (τ*x) (1+τ*e) with h | h
  · have hp : 0 < 1+τ*e := by positivity
    have h1 : (1+τ*e)^(s-1) ≤ 2*(1+τ*(e+x))^(s-1) := by
      have a1 : (2*(1+τ*e))^(s-1) ≤ (1+τ*(e+x))^(s-1) :=
        rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
      rw [mul_rpow zero_le_two hp.le] at a1
      have a2 : (1:ℝ)/2 ≤ 2^(s-1) := by
        have := rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ 2 by norm_num)
          (show (-1:ℝ) ≤ s-1 by linarith)
        rwa [rpow_neg_one,← one_div] at this
      have a3 := mul_le_mul_of_nonneg_right a2 (rpow_nonneg hp.le (s-1))
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hx (mul_nonneg hs.le hτ))
    refine le_add_of_le_of_nonneg ?_ (by positivity)
    unfold slope
    linarith only [h2]
  · have hT : 0 < τ*x := lt_of_lt_of_le (by positivity) h
    have h1 : (τ*x)^s ≤ 2*(x*slope s τ (e+x))/s := by
      have a1 : (2*(τ*x))^(s-1) ≤ (1+τ*(e+x))^(s-1) :=
        rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
      rw [mul_rpow zero_le_two hT.le] at a1
      have a2 : (1:ℝ)/2 ≤ 2^(s-1) := by
        have := rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ 2 by norm_num)
          (show (-1:ℝ) ≤ s-1 by linarith)
        rwa [rpow_neg_one,← one_div] at this
      have a3 := mul_le_mul_of_nonneg_right a2 (rpow_nonneg hT.le (s-1))
      have a4 := mul_le_mul_of_nonneg_left (a3.trans a1) hT.le
      have a5 : (τ*x)^s = τ*x*(τ*x)^(s-1) := by rw [rpow_sub_one hT.ne',← mul_div_assoc,mul_div_cancel_left₀ _ hT.ne']
      have a6 : 2*(x*slope s τ (e+x))/s = 2*(τ*x*(1+τ*(e+x))^(s-1)) := by
        unfold slope; field_simp
      rw [a5,a6]
      linarith only [a4]
    have h2 : τ*x ≤ (2*(x*slope s τ (e+x))/s)^(1/s) := by
      have := rpow_le_rpow (by positivity) h1 (show 0 ≤ 1/s by positivity)
      rwa [← rpow_mul hT.le,mul_one_div_cancel hs.ne',rpow_one] at this
    have h3 := mul_le_mul_of_nonneg_left (slope_le hs.le hs1 hτ he) hx
    linarith

end KacRelaxation.Create
