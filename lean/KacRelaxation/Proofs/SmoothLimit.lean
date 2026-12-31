-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Regularized
public import KacRelaxation.Proofs.EntropyBasic

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace KacRelaxation

private lemma smooth_eps_tendsto :
    Tendsto (fun j : ℕ => 1 / ((j : ℝ) + 1)) atTop (𝓝[>] (0 : ℝ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat, ?_⟩
  refine Eventually.of_forall fun j => ?_
  show 0 < 1 / ((j : ℝ) + 1)
  positivity

private lemma smooth_shift_tendsto (x : ℝ) :
    Tendsto (fun j : ℕ => x + 1 / ((j : ℝ) + 1)) atTop (𝓝 x) := by
  have h : Tendsto (fun j : ℕ => x + 1 / ((j : ℝ) + 1)) atTop (𝓝 (x + 0)) :=
    tendsto_const_nhds.add (smooth_eps_tendsto.mono_right nhdsWithin_le_nhds)
  simpa only [add_zero] using h

theorem smoothH_limit {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Density μ f) (hb : Bdd μ f) :
    Tendsto (fun j : ℕ => smoothH μ (1 / ((j:ℝ)+1)) f) atTop (𝓝 (H μ f)) := by
  obtain ⟨B, hB⟩ := hb
  have hc : Continuous (fun z : ℝ => z * log z) := continuous_mul_log
  have hK : IsCompact (Icc (0 : ℝ) (max B 0 + 1)) := isCompact_Icc
  obtain ⟨C, hC⟩ := (hK.image hc.norm).bddAbove
  unfold smoothH H
  refine tendsto_integral_of_dominated_convergence (fun _ => C) ?_
    (integrable_const C) ?_ ?_
  · intro j
    have hm : Measurable (fun x => f x + 1 / ((j : ℝ) + 1)) :=
      hf.meas.add measurable_const
    exact (hc.measurable.comp hm).aestronglyMeasurable
  · intro j
    filter_upwards [hf.nonneg, hB] with x hx hxB
    have hj : 1 / ((j : ℝ) + 1) ≤ 1 := by
      rw [div_le_iff₀ (by positivity : 0 < (j : ℝ) + 1), one_mul]
      exact le_add_of_nonneg_left (Nat.cast_nonneg j)
    have hmem : f x + 1 / ((j : ℝ) + 1) ∈ Icc (0 : ℝ) (max B 0 + 1) :=
      ⟨add_nonneg hx (by positivity),
        add_le_add (hxB.trans (le_max_left B 0)) hj⟩
    exact hC ⟨f x + 1 / ((j : ℝ) + 1), hmem, rfl⟩
  · refine Eventually.of_forall fun x => ?_
    exact (hc.tendsto (f x)).comp (smooth_shift_tendsto (f x))

private lemma smoothD_right_zero {x : ℝ} (hx : 0 < x) :
    Tendsto (fun j : ℕ => ENNReal.ofReal (smoothD (1 / ((j : ℝ) + 1)) x 0))
      atTop (𝓝 ∞) := by
  have hlog : Tendsto (fun j : ℕ => log (1 / ((j : ℝ) + 1))) atTop atBot :=
    Real.tendsto_log_nhdsGT_zero.comp smooth_eps_tendsto
  have hd : Tendsto (fun j : ℕ => smoothD (1 / ((j : ℝ) + 1)) x 0)
      atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [(tendsto_atBot.1 hlog) (log x - b / x)] with j hj
    have hmono : log x ≤ log (x + 1 / ((j : ℝ) + 1)) :=
      Real.log_le_log hx (le_add_of_nonneg_right (by positivity))
    rw [smoothD, sub_zero, zero_add, mul_comm x, ← div_le_iff₀ hx]
    linarith only [hj, hmono]
  exact ENNReal.tendsto_ofReal_atTop.comp hd

theorem smoothD_limit {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Tendsto (fun j : ℕ => ENNReal.ofReal (smoothD (1 / ((j:ℝ)+1)) x y))
      atTop (𝓝 (diss x y)) := by
  by_cases hxy : x = y
  · rw [diss, if_pos hxy]
    subst y
    simp only [smoothD, sub_self, zero_mul, ENNReal.ofReal_zero]
    exact tendsto_const_nhds
  rw [diss, if_neg hxy]
  by_cases hx0 : x = 0
  · rw [if_pos (Or.inl hx0)]
    subst x
    have hy' : 0 < y := lt_of_le_of_ne hy hxy
    have hswap : ∀ ε : ℝ, smoothD ε 0 y = smoothD ε y 0 := by
      intro ε
      unfold smoothD
      ring
    simp only [hswap]
    exact smoothD_right_zero hy'
  by_cases hy0 : y = 0
  · rw [if_pos (Or.inr hy0)]
    subst y
    exact smoothD_right_zero (lt_of_le_of_ne hx (Ne.symm hx0))
  rw [if_neg (show ¬ (x = 0 ∨ y = 0) from fun h => h.elim hx0 hy0)]
  have hxl : Tendsto (fun j : ℕ => log (x + 1 / ((j : ℝ) + 1)))
      atTop (𝓝 (log x)) :=
    (Real.continuousAt_log hx0).tendsto.comp (smooth_shift_tendsto x)
  have hyl : Tendsto (fun j : ℕ => log (y + 1 / ((j : ℝ) + 1)))
      atTop (𝓝 (log y)) :=
    (Real.continuousAt_log hy0).tendsto.comp (smooth_shift_tendsto y)
  have hd : Tendsto (fun j : ℕ => smoothD (1 / ((j : ℝ) + 1)) x y)
      atTop (𝓝 ((x - y) * (log x - log y))) := by
    unfold smoothD
    exact tendsto_const_nhds.mul (hxl.sub hyl)
  exact (ENNReal.continuous_ofReal.tendsto _).comp hd

end KacRelaxation
