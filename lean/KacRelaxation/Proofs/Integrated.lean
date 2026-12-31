-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Steps

@[expose] public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace KacRelaxation

theorem diss_monotone {u : ℝ → ℝ} {d : ℝ → ℝ≥0∞} (hs : Dissipates u d)
    (hn : ∀ t, 0 ≤ t → 0 ≤ u t) (s t : ℝ) (h₀ : 0 ≤ s) (hst : s ≤ t) :
    u t ≤ u s := by
  apply (ENNReal.ofReal_le_ofReal_iff (hn s h₀)).mp
  calc
    ENNReal.ofReal (u t) = ENNReal.ofReal (u t) + 0 := (add_zero _).symm
    _ ≤ ENNReal.ofReal (u t) + (∫⁻ r in Icc s t, d r) :=
      add_le_add le_rfl bot_le
    _ ≤ ENNReal.ofReal (u s) := hs s t h₀ hst

theorem diss_step {u : ℝ → ℝ} {d : ℝ → ℝ≥0∞} (hs : Dissipates u d)
    (hn : ∀ t, 0 ≤ t → 0 ≤ u t) (s t : ℝ) (h₀ : 0 ≤ s) (hst : s ≤ t)
    {a : ℝ} (ha : 0 ≤ a) (hbound : ∀ r ∈ Icc s t, ENNReal.ofReal a ≤ d r) :
    u t + (t-s)*a ≤ u s := by
  have hi : (∫⁻ _r in Icc s t, ENNReal.ofReal a) ≤
      ∫⁻ r in Icc s t, d r := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    exact hbound r hr
  rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ,
    Set.univ_inter, Real.volume_Icc] at hi
  have hts : 0 ≤ t - s := sub_nonneg.mpr hst
  apply (ENNReal.ofReal_le_ofReal_iff (hn s h₀)).mp
  rw [ENNReal.ofReal_add (hn t (h₀.trans hst)) (mul_nonneg hts ha),
    ENNReal.ofReal_mul hts, mul_comm (ENNReal.ofReal (t - s))]
  exact (add_le_add le_rfl hi).trans (hs s t h₀ hst)

theorem diss_power {u : ℝ → ℝ} {d : ℝ → ℝ≥0∞} (hs : Dissipates u d)
    (hn : ∀ t, 0 ≤ t → 0 ≤ u t) {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ)
    (hp : ∀ t, 0 ≤ t → ENNReal.ofReal (a * u t ^ (1+δ)) ≤ d t) :
    ∀ s t : ℝ, 0 ≤ s → s ≤ t → u t + (t-s)*a*u t ^ (1+δ) ≤ u s := by
  intro s t h₀ hst
  have ht : 0 ≤ u t := hn t (h₀.trans hst)
  rw [mul_assoc (t - s) a]
  refine diss_step hs hn s t h₀ hst (a := a * u t ^ (1 + δ))
    (mul_nonneg ha.le (Real.rpow_nonneg ht _)) ?_
  intro r hr
  have hr₀ : 0 ≤ r := h₀.trans hr.1
  have hur : u t ≤ u r := diss_monotone hs hn r t hr₀ hr.2
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (hp r hr₀)
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow ht hur (add_nonneg zero_le_one hδ.le)) ha.le

end KacRelaxation
