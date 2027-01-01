-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.RootGap
public import KacRelaxation.Proofs.FixedLevels

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation

namespace Shell

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {f g : Ω → ℝ} {P : Ω → Measure Ω} {s T p κ D : ℝ}

def production (μ : Measure Ω) (P : Ω → Measure Ω) (f : Ω → ℝ) :=
  ∫⁻ x, localCost P f x ∂μ

def Gap (μ : Measure Ω) (P : Ω → Measure Ω) (A : ℝ) :=
  ∀ u : Ω → ℝ, Measurable u → Integrable (fun x => (u x)^2) μ →
    ENNReal.ofReal (∫ x, (u x - ∫ y, u y ∂μ)^2 ∂μ) ≤ ENNReal.ofReal A *
      ∫⁻ x, ∫⁻ y, ENNReal.ofReal ((u y-u x)^2) ∂P x ∂μ

lemma root_integral {A : ℝ} (ha : 0 < A) (hf : Density μ f)
    (hn : ∀ᵐ x ∂μ, ∀ᵐ y ∂P x, 0 ≤ f y)
    (hae : Gap μ P A) (ht : production μ P f ≠ ∞) :
    (∫ x, rootCost f x ∂μ) ≤ 2 * A * (production μ P f).toReal := by
  have hi : Integrable (fun x => (√(f x))^2) μ := by
    refine (density_integrable hf).congr ?_
    filter_upwards [hf.nonneg] with x hx
    exact (sq_sqrt hx).symm
  have hle : ENNReal.ofReal (∫ x, (√(f x) - ∫ y, √(f y) ∂μ)^2 ∂μ) ≤
      ENNReal.ofReal A * production μ P f := by
    refine (hae _ hf.meas.sqrt hi).trans (mul_le_mul_right ?_ _)
    apply lintegral_mono_ae
    filter_upwards [hf.nonneg,hn] with x hx hx'
    apply lintegral_mono_ae
    filter_upwards [hx'] with y hy
    exact root_diss hy hx
  have hle' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ht) hle
  rw [ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal ha.le] at hle'
  rw [mul_assoc]
  exact (root_variance hf).2.trans (mul_le_mul_of_nonneg_left hle' (by norm_num))

end Shell

end KacRelaxation
