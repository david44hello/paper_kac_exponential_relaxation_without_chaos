-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Evolution
public import KacRelaxation.Proofs.EntropyBasic

@[expose] public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace KacRelaxation

namespace Tightening

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem distOne_subseq {f : Ω → ℝ} (hf : Density μ f)
    {g : ℕ → Ω → ℝ} (hg : ∀ n, Density μ (g n))
    (ht : Tendsto (fun n => distOne μ (g n) f) atTop (𝓝 0)) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ᵐ x ∂μ, Tendsto (fun n => g (k n) x) atTop (𝓝 (f x)) := by
  have hnorm (n : ℕ) :
      eLpNorm (g n - f) 1 μ = ENNReal.ofReal (distOne μ (g n) f) := by
    have hi : Integrable (g n - f) μ :=
      (density_integrable (hg n)).sub (density_integrable hf)
    rw [eLpNorm_one_eq_lintegral_enorm]
    · simpa only [distOne, Pi.sub_apply, Real.norm_eq_abs] using
        (ofReal_integral_norm_eq_lintegral_enorm hi).symm
    · exact hi.aestronglyMeasurable
  have hlim : Tendsto (fun n => eLpNorm (g n - f) 1 μ) atTop (𝓝 0) := by
    simp only [hnorm]
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp ht
  have hm : TendstoInMeasure μ g atTop f := by
    apply tendstoInMeasure_of_tendsto_eLpNorm (p := 1)
    all_goals
      first
      | exact hlim
      | exact one_ne_zero
      | exact hf.meas.aestronglyMeasurable
      | exact fun n => (hg n).meas.aestronglyMeasurable
      | exact fun n => ((hg n).meas.sub hf.meas).aestronglyMeasurable
      | exact Eventually.of_forall (fun n => (hg n).meas.aestronglyMeasurable)
  exact hm.exists_seq_tendsto_ae

end Tightening

end KacRelaxation
