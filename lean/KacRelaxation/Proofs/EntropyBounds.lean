-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace KacRelaxation

private lemma log_tangent_aux {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    a * log b ≤ a * log a - a + b := by
  rcases ha.eq_or_lt with h | h
  · subst a
    simpa using hb.le
  · have hl := Real.log_le_sub_one_of_pos (div_pos hb h)
    rw [Real.log_div hb.ne' h.ne'] at hl
    have hm := mul_le_mul_of_nonneg_right hl ha
    rw [sub_mul (b / a) 1 a, div_mul_cancel₀ _ h.ne'] at hm
    nlinarith only [hm]

private def etaGap (c t : ℝ) : ℝ :=
  2 * c * (t * log t - t + 1) - (t - 1)^2

private lemma hasDerivAt_etaGap (c : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (etaGap c) (2 * c * log t - 2 * (t - 1)) t := by
  have hi : HasDerivAt (fun u : ℝ => u) 1 t := hasDerivAt_id t
  have he : HasDerivAt (fun u : ℝ => u * log u - u + 1) (log t) t := by
    simpa [one_div, ht.ne'] using
      (((hi.mul (Real.hasDerivAt_log ht.ne')).sub hi).add_const (1 : ℝ))
  have hs : HasDerivAt (fun u : ℝ => (u - 1)^2) (2 * (t - 1)) t := by
    have hsub : HasDerivAt (fun u : ℝ => u - 1) 1 t := hi.sub_const (1 : ℝ)
    have hd := hsub.mul hsub
    simp only [one_mul, mul_one] at hd
    simp only [pow_two, two_mul]
    exact hd
  exact (he.const_mul (2 * c)).sub hs

private lemma etaGap_diffOn (c : ℝ) {a b : ℝ} (ha : 0 < a) :
    DifferentiableOn ℝ (etaGap c) (Icc a b) := by
  intro t ht
  exact (hasDerivAt_etaGap c (ha.trans_le ht.1)).differentiableAt.differentiableWithinAt

theorem eta_lower {x : ℝ} (hx : 0 ≤ x) :
    (x-1)^2 ≤ 2 * max 1 x * (x * log x - x + 1) := by
  rcases hx.eq_or_lt with h | hx'
  · subst x
    norm_num [max_eq_left zero_le_one]
  apply sub_nonneg.mp
  change 0 ≤ etaGap (max 1 x) x
  rcases le_total x 1 with hx1 | hx1
  · rw [max_eq_left hx1]
    have hd : DifferentiableOn ℝ (etaGap 1) (Icc x 1) :=
      etaGap_diffOn 1 hx'
    have hm : AntitoneOn (etaGap 1) (Icc x 1) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc x 1) hd.continuousOn
        (hd.mono interior_subset) ?_
      intro t ht
      have ht' : t ∈ Icc x 1 := interior_subset ht
      have ht0 : 0 < t := hx'.trans_le ht'.1
      rw [(hasDerivAt_etaGap 1 ht0).deriv]
      linarith [Real.log_le_sub_one_of_pos ht0]
    have h := hm (left_mem_Icc.mpr hx1) (right_mem_Icc.mpr hx1) hx1
    simpa [etaGap] using h
  · rw [max_eq_right hx1]
    have hd : DifferentiableOn ℝ (etaGap x) (Icc 1 x) :=
      etaGap_diffOn x zero_lt_one
    have hm : MonotoneOn (etaGap x) (Icc 1 x) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 1 x) hd.continuousOn
        (hd.mono interior_subset) ?_
      intro t ht
      have ht' : t ∈ Icc 1 x := interior_subset ht
      have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht'.1
      rw [(hasDerivAt_etaGap x ht0).deriv]
      have hl : 0 ≤ log t := Real.log_nonneg ht'.1
      have hb := log_tangent_aux ht0.le zero_lt_one
      rw [Real.log_one, mul_zero] at hb
      nlinarith only [hb, mul_le_mul_of_nonneg_right ht'.2 hl]
    have h := hm (left_mem_Icc.mpr hx1) (right_mem_Icc.mpr hx1) hx1
    simpa [etaGap] using h

private lemma eta_upper_aux {g : ℝ} (hg : 0 ≤ g) :
    g * log g - g + 1 ≤ (g - 1)^2 := by
  rcases hg.eq_or_lt with h | h
  · subst g
    norm_num
  · nlinarith only [mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos h) hg]

private lemma log_add_aux {g y : ℝ} (hy : 0 ≤ y) (hpos : 0 < g + y) :
    y * log (g + y) ≤ (g - 1)^2 + 2 * y * log (1 + y) := by
  have hy1 : 1 ≤ 1 + y := by linarith
  have hypos : 0 < 1 + y := by linarith
  rcases le_total (g - 1) y with h | h
  · have hle : g + y ≤ (1 + y) * (1 + y) := by
      nlinarith [sq_nonneg y]
    have hl := Real.log_le_log hpos hle
    rw [Real.log_mul hypos.ne' hypos.ne'] at hl
    nlinarith only [mul_le_mul_of_nonneg_left hl hy, sq_nonneg (g - 1)]
  · have hg1 : 1 ≤ g := by linarith
    have hgpos : 0 < g := by linarith
    have hle : g + y ≤ g * (1 + y) := by
      nlinarith only [mul_le_mul_of_nonneg_right hg1 hy]
    have hl := Real.log_le_log hpos hle
    rw [Real.log_mul hgpos.ne' hypos.ne'] at hl
    have hbound : y * log g ≤ (g - 1) * (g - 1) :=
      (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hgpos) hy).trans
        (mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hg1))
    have hnn := mul_nonneg hy (Real.log_nonneg hy1)
    nlinarith only [mul_le_mul_of_nonneg_left hl hy, hbound, hnn]

theorem eta_add_estimate {g y : ℝ} (hg : 0 ≤ g) (hy : 0 ≤ y) :
    (g+y)*log (g+y) - (g+y) + 1 ≤ 2*(g-1)^2 + 2*y*log (1+y) := by
  rcases (add_nonneg hg hy).eq_or_lt with h | h
  · have hg0 : g = 0 := by linarith
    have hy0 : y = 0 := by linarith
    subst g
    subst y
    norm_num
  · have ht := log_tangent_aux hg h
    have hu := eta_upper_aux hg
    have hl := log_add_aux hy h
    nlinarith only [ht, hu, hl]

end KacRelaxation
