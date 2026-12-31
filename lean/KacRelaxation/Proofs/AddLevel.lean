-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Tightening
public import KacRelaxation.Proofs.Bounded
public import KacRelaxation.Proofs.EntropyBounds

@[expose] public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace KacRelaxation

namespace Tightening

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem add_entropy {f g y : Ω → ℝ}
    (hf : Density μ f) (hb : Bdd μ f) (hg : Part μ g) (hy : Part μ y)
    (hs : f =ᵐ[μ] fun x => g x + y x) :
    H μ f ≤ 2 * square μ g + 2 * plusH μ y := by
  have hpart : Part μ f := ⟨hf.meas, hf.nonneg, hb⟩
  have heta : Continuous eta := by
    unfold eta
    exact (Real.continuous_mul_log.sub continuous_id).add continuous_const
  have hi : Integrable (fun x => eta (f x)) μ :=
    hpart.comp (g := eta) heta.continuousOn
  have hsq : Integrable (fun x => (g x - 1)^2) μ :=
    hg.comp (g := fun t => (t - 1)^2) (by fun_prop)
  have hlog : ContinuousOn (fun t : ℝ => log (1 + t)) (Ici 0) := by
    apply ContinuousOn.log
    · exact (continuous_const.add continuous_id).continuousOn
    · intro t ht
      change 0 ≤ t at ht
      exact ne_of_gt (add_pos_of_pos_of_nonneg one_pos ht)
  have hp : Integrable (fun x => y x * log (1 + y x)) μ :=
    hy.comp (g := fun t => t * log (1 + t)) (continuousOn_id.mul hlog)
  rw [← int_eta hf hb]
  calc
    _ ≤ ∫ x, 2 * (g x - 1)^2 + 2 * (y x * log (1 + y x)) ∂μ := by
      refine integral_mono_ae hi
        ((hsq.const_mul (2 : ℝ)).add (hp.const_mul (2 : ℝ))) ?_
      filter_upwards [hs, hg.nonneg, hy.nonneg] with x hx hgx hyx
      change f x = g x + y x at hx
      change eta (f x) ≤ 2 * (g x - 1)^2 + 2 * (y x * log (1 + y x))
      rw [hx]
      simpa only [eta, mul_assoc] using eta_add_estimate hgx hyx
    _ = 2 * square μ g + 2 * plusH μ y := by
      rw [integral_add (hsq.const_mul (2 : ℝ)) (hp.const_mul (2 : ℝ))]
      simp only [integral_const_mul, square, plusH]

end Tightening

end KacRelaxation
