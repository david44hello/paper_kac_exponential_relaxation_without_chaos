-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Evolution
public import KacRelaxation.Proofs.Bounded
public import KacRelaxation.Proofs.EntropyBasic

@[expose] public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace KacRelaxation

namespace Tightening

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private lemma eta_continuous_fatou : Continuous eta := by
  change Continuous (fun x : ℝ => x * log x - x + 1)
  exact (continuous_mul_log.sub continuous_id).add continuous_const

open InformationTheory in
private lemma eta_nonneg_fatou {x : ℝ} (hx : 0 ≤ x) : 0 ≤ eta x := by
  have h : 0 ≤ klFun x := by
    apply klFun_nonneg
    exact hx
  unfold klFun at h
  unfold eta
  linarith

private lemma eta_ae_nonneg_fatou {f : Ω → ℝ} (hf : Density μ f) :
    ∀ᵐ x ∂μ, 0 ≤ eta (f x) := by
  filter_upwards [hf.nonneg] with x hx
  exact eta_nonneg_fatou hx

private lemma lintegral_eta_bdd {f : Ω → ℝ} (hf : Density μ f) (hb : Bdd μ f) :
    (∫⁻ x, ENNReal.ofReal (eta (f x)) ∂μ) = ENNReal.ofReal (H μ f) := by
  have hp : Part μ f := ⟨hf.meas, hf.nonneg, hb⟩
  have hi : Integrable (fun x => eta (f x)) μ :=
    hp.comp eta_continuous_fatou.continuousOn
  rw [← ofReal_integral_eq_lintegral_ofReal hi (eta_ae_nonneg_fatou hf),
    int_eta hf hb]

private lemma entropy_of_lintegral_eta_le {f : Ω → ℝ} (hf : Density μ f)
    {B : ℝ} (hB : 0 ≤ B)
    (hle : (∫⁻ x, ENNReal.ofReal (eta (f x)) ∂μ) ≤ ENNReal.ofReal B) :
    FiniteH μ f ∧ H μ f ≤ B := by
  have hnn := eta_ae_nonneg_fatou hf
  have hi : Integrable (fun x => eta (f x)) μ := by
    refine ⟨(eta_continuous_fatou.measurable.comp hf.meas).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal hnn]
    exact lt_of_le_of_lt hle ENNReal.ofReal_lt_top
  have he : (∫ x, eta (f x) ∂μ) ≤ B := by
    rw [← ofReal_integral_eq_lintegral_ofReal hi hnn] at hle
    exact (ENNReal.ofReal_le_ofReal_iff hB).mp hle
  have hfi := density_integrable hf
  have hone : Integrable (fun _ : Ω => (1 : ℝ)) μ := integrable_const _
  have hsum : Integrable (fun x => eta (f x) + f x) μ := hi.add hfi
  have hid : (fun x => f x * log (f x)) = (fun x => eta (f x) + f x - 1) := by
    funext x
    unfold eta
    ring
  unfold FiniteH H
  rw [hid]
  refine ⟨hsum.sub hone, ?_⟩
  rw [integral_sub hsum hone, integral_add hi hfi, hf.mass]
  simpa using he

theorem entropy_fatou {f : Ω → ℝ} (hf : Density μ f)
    {g : ℕ → Ω → ℝ} (hg : ∀ n, Density μ (g n)) (hb : ∀ n, Bdd μ (g n))
    (ha : ∀ᵐ x ∂μ, Tendsto (fun n => g n x) atTop (𝓝 (f x)))
    {b : ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B) (ht : Tendsto b atTop (𝓝 B))
    (hbound : ∀ n, H μ (g n) ≤ b n) :
    FiniteH μ f ∧ H μ f ≤ B := by
  let u : ℕ → Ω → ℝ≥0∞ := fun n x => ENNReal.ofReal (eta (g n x))
  have hu : ∀ n, Measurable (u n) := by
    intro n
    exact ENNReal.continuous_ofReal.measurable.comp
      (eta_continuous_fatou.measurable.comp (hg n).meas)
  have hub : ∀ n, (∫⁻ x, u n x ∂μ) ≤ ENNReal.ofReal (b n) := by
    intro n
    change (∫⁻ x, ENNReal.ofReal (eta (g n x)) ∂μ) ≤ ENNReal.ofReal (b n)
    rw [lintegral_eta_bdd (hg n) (hb n)]
    exact ENNReal.ofReal_le_ofReal (hbound n)
  have ht' : Tendsto (fun n => ENNReal.ofReal (b n)) atTop
      (𝓝 (ENNReal.ofReal B)) :=
    (ENNReal.continuous_ofReal.tendsto B).comp ht
  apply entropy_of_lintegral_eta_le hf hB
  calc
    (∫⁻ x, ENNReal.ofReal (eta (f x)) ∂μ) =
        ∫⁻ x, liminf (fun n => u n x) atTop ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [ha] with x hx
      have htx : Tendsto (fun n => u n x) atTop
          (𝓝 (ENNReal.ofReal (eta (f x)))) :=
        ((ENNReal.continuous_ofReal.comp eta_continuous_fatou).tendsto (f x)).comp hx
      exact htx.liminf_eq.symm
    _ ≤ liminf (fun n => ∫⁻ x, u n x ∂μ) atTop := by
      apply lintegral_liminf_le'
      exact fun n => (hu n).aemeasurable
    _ ≤ ENNReal.ofReal B := by
      refine sSup_le ?_
      intro c hc
      change ∀ᶠ n : ℕ in atTop, c ≤ ∫⁻ x, u n x ∂μ at hc
      apply ge_of_tendsto ht'
      filter_upwards [hc] with n hn
      exact hn.trans (hub n)

end Tightening

end KacRelaxation
