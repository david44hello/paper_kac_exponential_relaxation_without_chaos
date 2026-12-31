-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.WalkTest
public import KacRelaxation.Proofs.RotationInvariant

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace KacRelaxation

private lemma unit_rpow_strict {k x : ℝ} (hk : 1 < k)
    (hx : 0 < x) (hx' : x < 1) : x ^ k < x := by
  calc
    x ^ k = x ^ (k - 1 + 1) := by rw [sub_add_cancel]
    _ = x ^ (k - 1) * x := by rw [Real.rpow_add hx, Real.rpow_one]
    _ < 1 * x :=
      mul_lt_mul_of_pos_right (Real.rpow_lt_one hx.le hx' (sub_pos.mpr hk)) hx
    _ = x := one_mul x

private lemma unit_rpow_le {k x : ℝ} (hk : 1 < k)
    (hx : 0 ≤ x) (hx' : x ≤ 1) : x ^ k ≤ x := by
  rcases hx.eq_or_lt with h | h
  · subst x
    rw [Real.zero_rpow (by linarith : k ≠ 0)]
  rcases hx'.eq_or_lt with h' | h'
  · subst x
    rw [Real.one_rpow]
  exact (unit_rpow_strict hk h h').le

private lemma pairSum_unit_nonneg (k θ : ℝ) :
    0 ≤ pairSum k 1 0 θ := by
  unfold pairSum
  exact add_nonneg (Real.rpow_nonneg (sq_nonneg _) _)
    (Real.rpow_nonneg (sq_nonneg _) _)

private lemma pairSum_unit_le {k : ℝ} (hk : 1 < k) (θ : ℝ) :
    pairSum k 1 0 θ ≤ 1 := by
  simp only [pairSum, mul_one, mul_zero, sub_zero, add_zero]
  have h := Real.sin_sq_add_cos_sq θ
  have hc : cos θ ^ 2 ≤ 1 := by linarith [sq_nonneg (sin θ)]
  have hs : sin θ ^ 2 ≤ 1 := by linarith [sq_nonneg (cos θ)]
  calc
    _ ≤ cos θ ^ 2 + sin θ ^ 2 :=
      add_le_add (unit_rpow_le hk (sq_nonneg _) hc)
        (unit_rpow_le hk (sq_nonneg _) hs)
    _ = 1 := by linarith

private lemma pairSum_unit_strict {k θ : ℝ} (hk : 1 < k)
    (hθ : θ ∈ Ioo (0 : ℝ) (π / 2)) :
    pairSum k 1 0 θ < 1 := by
  have hs : 0 < sin θ :=
    Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
  have hc : 0 < cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
  have hs2 : 0 < sin θ ^ 2 := pow_pos hs _
  have hc2 : 0 < cos θ ^ 2 := pow_pos hc _
  have h := Real.sin_sq_add_cos_sq θ
  have hs' : sin θ ^ 2 < 1 := by linarith
  have hc' : cos θ ^ 2 < 1 := by linarith
  simp only [pairSum, mul_one, mul_zero, sub_zero, add_zero]
  calc
    _ < cos θ ^ 2 + sin θ ^ 2 :=
      add_lt_add (unit_rpow_strict hk hc2 hc') (unit_rpow_strict hk hs2 hs')
    _ = 1 := by linarith

private lemma angleLaw_first_quadrant_pos :
    0 < angleLaw (Ioo (0 : ℝ) (π / 2)) := by
  have hsub : Ioo (0 : ℝ) (π / 2) ⊆ Ico 0 (2 * π) := by
    intro θ hθ
    exact ⟨hθ.1.le, by linarith [hθ.2, Real.pi_pos]⟩
  rw [angleLaw, Measure.smul_apply, smul_eq_mul,
    Measure.restrict_apply measurableSet_Ioo, Set.inter_eq_left.mpr hsub,
    Real.volume_Ioo, sub_zero]
  exact pos_iff_ne_zero.mpr (mul_ne_zero
    (ENNReal.inv_pos.mpr ENNReal.ofReal_ne_top).ne'
    (ENNReal.ofReal_pos.mpr (by linarith [Real.pi_pos] : 0 < π / 2)).ne')

private lemma pairSum_unit_integrable {k : ℝ} (hk : 1 < k) :
    Integrable (pairSum k 1 0) angleLaw := by
  letI : IsProbabilityMeasure angleLaw := angleLaw_probability
  have hm : Measurable (pairSum k 1 0) := by
    unfold pairSum
    fun_prop
  refine (integrable_const (μ := angleLaw) (1 : ℝ)).mono'
    hm.aestronglyMeasurable ?_
  refine ae_of_all _ fun θ => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (pairSum_unit_nonneg k θ)]
  exact pairSum_unit_le hk θ

theorem loss_strict {k : ℝ} (hk : 1 < k) :
    0 ≤ (∫ θ, pairSum k 1 0 θ ∂angleLaw) ∧
    (∫ θ, pairSum k 1 0 θ ∂angleLaw) < 1 := by
  letI : IsProbabilityMeasure angleLaw := angleLaw_probability
  refine ⟨integral_nonneg (pairSum_unit_nonneg k), ?_⟩
  have hi := pairSum_unit_integrable hk
  have h1 : Integrable (fun _ : ℝ => (1 : ℝ)) angleLaw :=
    integrable_const _
  have hdiff : Integrable (fun θ => 1 - pairSum k 1 0 θ) angleLaw :=
    h1.sub hi
  have hnonneg : ∀ᵐ θ ∂angleLaw, 0 ≤ 1 - pairSum k 1 0 θ :=
    ae_of_all _ fun θ => sub_nonneg.mpr (pairSum_unit_le hk θ)
  have hsupp :
      0 < angleLaw (Function.support (fun θ => 1 - pairSum k 1 0 θ)) := by
    refine lt_of_lt_of_le angleLaw_first_quadrant_pos (measure_mono ?_)
    intro θ hθ
    change 1 - pairSum k 1 0 θ ≠ 0
    exact (sub_pos.mpr (pairSum_unit_strict hk hθ)).ne'
  have hpos : 0 < ∫ θ, 1 - pairSum k 1 0 θ ∂angleLaw := by
    rw [integral_pos_iff_support_of_nonneg_ae]
    all_goals assumption
  rw [integral_sub h1 hi] at hpos
  simpa [integral_const] using (sub_pos.mp hpos)

end KacRelaxation
