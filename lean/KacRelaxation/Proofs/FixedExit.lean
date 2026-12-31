-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.FixedLevels

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation

namespace Shell

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {f g : Ω → ℝ} {P : Ω → Measure Ω} {s T p κ D : ℝ}

lemma level_measure (hf : Measurable f) (hg : Measurable g)
    (hcost : ∀ᵐ x ∂μ, localCost P f x = ENNReal.ofReal (g x))
    (hn : ∀ᵐ x ∂μ, ∀ᵐ y ∂P x, 0 ≤ f y)
    (he : Expansion μ P p κ D) (hp : 0 < p) (hs : 0 < s) (hs' : s < 1)
    {u : ℝ} (hu : 0 ≤ u) (hsep : log 2 ≤ (1-s)*u) :
    μ.real (level f g s p u) ≤ D * μ.real (high f (s*u)) ^ (1+κ) := by
  apply he _ _ (measurable_level hf hg s p u) (measurable_high hf (s*u))
  filter_upwards [hcost,hn] with x hx hy
  intro hx'
  obtain ⟨hl,_,hg'⟩ := hx'
  let B := high f (s*u)
  have hB : MeasurableSet B := measurable_high hf _
  let w := (1-s)/2 * (f x * log (f x))
  have hx0 := (exp_pos u).trans_le hl
  have hw : 0 ≤ w := mul_nonneg (by linarith)
    (mul_nonneg hx0.le (log_nonneg ((one_le_exp_iff.mpr hu).trans hl)))
  by_contra! h
  have hle : ENNReal.ofReal (p*w) ≤ ENNReal.ofReal (g x) := by
    rw [← hx, ENNReal.ofReal_mul hp.le, mul_comm]
    calc
      _ ≤ ENNReal.ofReal w * P x Bᶜ := mul_le_mul_right h _
      _ = ∫⁻ _ in Bᶜ, ENNReal.ofReal w ∂P x := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ y in Bᶜ, diss (f y) (f x) ∂P x := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_of_ae hy, ae_restrict_mem hB.compl] with y hy0 hy'
        exact large_drop hs hs' hu hsep hl hy0 (lt_of_not_ge hy')
      _ ≤ _ := setLIntegral_le_lintegral _ _
  have hle' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  rw [ENNReal.toReal_ofReal (mul_nonneg hp.le hw), ENNReal.toReal_ofReal'] at hle'
  have hpos : 0 < p*w := by
    have hu0 : 0 < u := by
      by_contra! h'
      linarith [show (1-s)*u ≤ 0 from mul_nonpos_of_nonneg_of_nonpos (by linarith) h',
        log_pos (by norm_num : (1:ℝ) < 2)]
    have hl' := log_pos ((one_lt_exp_iff.mpr hu0).trans_le hl)
    exact mul_pos hp (mul_pos (by linarith) (mul_pos hx0 hl'))
  have hfalse : g x < p*w := by unfold w; linarith
  exact (not_le_of_gt (max_lt hfalse hpos)) hle'

end Shell

end KacRelaxation
