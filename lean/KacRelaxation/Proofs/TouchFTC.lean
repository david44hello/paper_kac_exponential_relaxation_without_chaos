-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Steps
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace KacRelaxation

theorem tangent_integral {h : ℝ → ℝ} {K : ℝ≥0} {D : ℝ → ℝ≥0∞}
    (hl : LipschitzOnWith K h (Ici 0)) (hn : ∀ t, 0 ≤ t → 0 ≤ h t)
    (hs : ∀ s, 0 < s → ∃ (m : ℝ → ℝ) (a : ℝ), HasDerivAt m a s ∧ a ≤ 0 ∧
      D s = ENNReal.ofReal (-a) ∧ ∀ t, 0 ≤ t → m t - m s ≤ h t - h s) :
    Dissipates h D := by
  intro s t hs0 hst
  have hl' : LipschitzOnWith K h (uIcc s t) := by
    rw [uIcc_of_le hst]
    exact hl.mono (fun _ hx => hs0.trans hx.1)
  have hac : AbsolutelyContinuousOnInterval h s t :=
    hl'.absolutelyContinuousOnInterval
  have hoc : volume.restrict (Ioc s t) = volume.restrict (Icc s t) :=
    Measure.restrict_congr_set Ioc_ae_eq_Icc
  have hdiff : ∀ᵐ r ∂volume.restrict (Icc s t), DifferentiableAt ℝ h r := by
    simpa only [uIcc_of_le hst, uIoc_of_le hst, hoc,
      ae_restrict_iff' measurableSet_Icc] using hac.ae_differentiableAt
  have hpos : ∀ᵐ r ∂volume.restrict (Icc s t), 0 < r := by
    rw [← hoc]
    have hmem : ∀ᵐ r ∂volume.restrict (Ioc s t), r ∈ Ioc s t :=
      ae_restrict_mem measurableSet_Ioc
    exact hmem.mono (fun _ hr => lt_of_le_of_lt hs0 hr.1)
  have hprod : ∀ᵐ r ∂volume.restrict (Icc s t),
      D r = ENNReal.ofReal (-deriv h r) ∧ 0 ≤ -deriv h r := by
    filter_upwards [hpos, hdiff] with r hr hd
    obtain ⟨m, a, hm, ha, hD, hbound⟩ := hs r hr
    have hmin : IsLocalMin (fun x => h x - m x) r := by
      change ∀ᶠ x in 𝓝 r, h r - m r ≤ h x - m x
      filter_upwards [Ioi_mem_nhds hr] with x hx
      linarith only [hbound x (le_of_lt (show 0 < x from hx))]
    have hzero : deriv h r - a = 0 :=
      hmin.hasDerivAt_eq_zero (hd.hasDerivAt.sub hm)
    rw [sub_eq_zero.mp hzero]
    exact ⟨hD, neg_nonneg.mpr ha⟩
  have hint : Integrable (deriv h) (volume.restrict (Icc s t)) := by
    have hK : Integrable (fun _ : ℝ => (K : ℝ)) (volume.restrict (Icc s t)) :=
      integrable_const _
    refine hK.mono' (measurable_deriv h).aestronglyMeasurable ?_
    filter_upwards [hpos, hdiff] with r hr hd
    have hlim : Tendsto (slope h r) (𝓝[≠] r) (𝓝 (deriv h r)) :=
      hasDerivAt_iff_tendsto_slope.mp hd.hasDerivAt
    refine le_of_tendsto hlim.norm ?_
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hr)] with x hx hx0
    have hxr : x ≠ r := hx
    have hdist : dist (h x) (h r) ≤ (K : ℝ) * dist x r := by
      apply hl.dist_le_mul
      · exact (show 0 < x from hx0).le
      · exact hr.le
    change ‖slope h r x‖ ≤ (K : ℝ)
    rw [slope_def_field, Real.norm_eq_abs, abs_div,
      div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hxr))]
    simpa only [Real.dist_eq] using hdist
  have hneg : Integrable (fun r => -deriv h r) (volume.restrict (Icc s t)) :=
    hint.neg
  have hnn : 0 ≤ᵐ[volume.restrict (Icc s t)] (fun r => -deriv h r) :=
    hprod.mono (fun _ hr => hr.2)
  have hlin : (∫⁻ r in Icc s t, D r) =
      ∫⁻ r in Icc s t, ENNReal.ofReal (-deriv h r) := by
    apply lintegral_congr_ae
    exact hprod.mono (fun _ hr => hr.1)
  have htotal : 0 ≤ ∫ r in Icc s t, -deriv h r :=
    integral_nonneg_of_ae hnn
  have hftc : (∫ r in Icc s t, -deriv h r) = h s - h t := by
    rw [integral_neg, ← hoc, ← intervalIntegral.integral_of_le hst,
      hac.integral_deriv_eq_sub, neg_sub]
  apply le_of_eq
  rw [hlin, ← ofReal_integral_eq_lintegral_ofReal hneg hnn,
    ← ENNReal.ofReal_add (hn t (hs0.trans hst)) htotal,
    hftc, add_comm (h t), sub_add_cancel]

end KacRelaxation
