-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace KacRelaxation

theorem level_average {r p q c C M : ℝ} (hr : 1 < r) (hp : 0 < p) (hq : 0 < q)
    (hc : 0 < c) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (A : ℝ → ℝ) (l : ℝ) (hl : 1 ≤ l)
    (hstep : ∀ x : ℝ, l ≤ x →
      c * x ^ p * (A x - A (r*x)) ≤ C * M + C * x ^ (p-q) * M)
    (hlim : Tendsto A atTop (𝓝 0)) :
    A l ≤ C / c * ((1 - r ^ (-p))⁻¹ + (1 - r ^ (-q))⁻¹) *
      (l ^ (-p) + l ^ (-q)) * M := by
  have hr0 : 0 < r := lt_trans zero_lt_one hr
  have hl0 : 0 < l := lt_of_lt_of_le zero_lt_one hl
  have hdp : 0 < 1 - r ^ (-p) := by
    apply sub_pos.mpr
    simpa only [Real.rpow_zero] using
      Real.rpow_lt_rpow_of_exponent_lt hr (neg_lt_zero.mpr hp)
  have hdq : 0 < 1 - r ^ (-q) := by
    apply sub_pos.mpr
    simpa only [Real.rpow_zero] using
      Real.rpow_lt_rpow_of_exponent_lt hr (neg_lt_zero.mpr hq)
  let B : ℝ → ℝ := fun x =>
    C / c * ((1 - r ^ (-p))⁻¹ * x ^ (-p) +
      (1 - r ^ (-q))⁻¹ * x ^ (-q)) * M
  have hBnonneg (x : ℝ) (hx : 0 < x) : 0 ≤ B x := by
    dsimp only [B]
    exact mul_nonneg
      (mul_nonneg (div_nonneg hC hc.le)
        (add_nonneg
          (mul_nonneg (inv_nonneg.mpr hdp.le) (Real.rpow_nonneg hx.le _))
          (mul_nonneg (inv_nonneg.mpr hdq.le) (Real.rpow_nonneg hx.le _))))
      hM
  have hgeom (a t : ℝ) (ha : 0 < 1 - a) :
      (1 - a)⁻¹ * t - (1 - a)⁻¹ * (a * t) = t := by
    calc
      _ = ((1 - a)⁻¹ * (1 - a)) * t := by ring
      _ = t := by rw [inv_mul_cancel₀ ha.ne', one_mul]
  have hstep' (x : ℝ) (hx : l ≤ x) :
      A x - A (r * x) ≤ B x - B (r * x) := by
    have hx0 : 0 < x := lt_of_lt_of_le hl0 hx
    have hxp : 0 < x ^ p := Real.rpow_pos_of_pos hx0 _
    have hB : B x - B (r * x) =
        C / c * (x ^ (-p) + x ^ (-q)) * M := by
      dsimp only [B]
      rw [Real.mul_rpow hr0.le hx0.le, Real.mul_rpow hr0.le hx0.le,
        ← sub_mul, ← mul_sub, add_sub_add_comm,
        hgeom _ _ hdp, hgeom _ _ hdq]
    have h1 : x ^ p * x ^ (-p) = 1 := by
      rw [← Real.rpow_add hx0, add_neg_cancel, Real.rpow_zero]
    have h2 : x ^ p * x ^ (-q) = x ^ (p - q) := by
      rw [← Real.rpow_add hx0, sub_eq_add_neg]
    rw [hB]
    refine le_of_mul_le_mul_left ?_ (mul_pos hc hxp)
    calc
      c * x ^ p * (A x - A (r * x))
          ≤ C * M + C * x ^ (p - q) * M := hstep x hx
      _ = (C / c * c) * (x ^ p * x ^ (-p) + x ^ p * x ^ (-q)) * M := by
        rw [div_mul_cancel₀ _ hc.ne', h1, h2]
        ring
      _ = c * x ^ p * (C / c * (x ^ (-p) + x ^ (-q)) * M) := by
        ring
  have hiter (n : ℕ) :
      l ≤ r ^ n * l ∧
      A l - A (r ^ n * l) ≤ B l - B (r ^ n * l) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_assoc]
      constructor
      · apply ih.1.trans
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right hr.le (hl0.le.trans ih.1)
      · linarith only [ih.2, hstep' (r ^ n * l) ih.1]
  have hmono : (fun n : ℕ => r ^ n) ≤ (fun n : ℕ => r ^ n * l) := by
    intro n
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left hl (pow_nonneg hr0.le n)
  have hseq : Tendsto (fun n : ℕ => r ^ n * l) atTop atTop :=
    tendsto_atTop_mono hmono (tendsto_pow_atTop_atTop_of_one_lt hr)
  have hseqA : Tendsto (fun n : ℕ => A (r ^ n * l)) atTop (𝓝 0) :=
    hlim.comp hseq
  have hsub : Tendsto (fun n : ℕ => A l - A (r ^ n * l)) atTop
      (𝓝 (A l - 0)) :=
    tendsto_const_nhds.sub hseqA
  rw [sub_zero] at hsub
  have hA : A l ≤ B l := by
    refine le_of_tendsto hsub (Eventually.of_forall fun n => ?_)
    have hn := hiter n
    exact hn.2.trans
      (sub_le_self _ (hBnonneg _ (lt_of_lt_of_le hl0 hn.1)))
  refine hA.trans ?_
  dsimp only [B]
  apply mul_le_mul_of_nonneg_right _ hM
  rw [mul_assoc (C / c)]
  apply mul_le_mul_of_nonneg_left _ (div_nonneg hC hc.le)
  rw [add_mul]
  exact add_le_add
    (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (Real.rpow_nonneg hl0.le _))
      (inv_nonneg.mpr hdp.le))
    (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (Real.rpow_nonneg hl0.le _))
      (inv_nonneg.mpr hdq.le))

end KacRelaxation
