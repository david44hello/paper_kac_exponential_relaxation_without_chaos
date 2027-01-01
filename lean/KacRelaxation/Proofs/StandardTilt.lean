-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Radial
public import KacRelaxation.Proofs.MixGaussian
public import KacRelaxation.Proofs.SquareDensity

@[expose] public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace KacRelaxation

namespace Temp

open ProbabilityTheory

theorem standard_tilt : GaussianTilt (stdGaussian ℝ) (fun _ => 1) 0 := by
  refine ⟨continuous_const, fun _ => one_pos, ⟨1, fun _ => le_rfl⟩,
    by norm_num, inferInstance, ?_⟩
  unfold law
  refine Measure.ext fun s hs => ?_
  rw [withDensity_apply _ hs]
  simp

theorem standard_second : (∫ x, x^2 ∂stdGaussian ℝ) = 1 := by
  have h : normal 1 = stdGaussian ℝ := by
    unfold normal
    simp only [Real.sqrt_one, one_mul]
    change (stdGaussian ℝ).map id = stdGaussian ℝ
    rw [Measure.map_id]
  rw [← h]
  exact (normal_second 1 one_pos).2

theorem coarea_of_polar (p : Temp) (hp : GaussianTilt p.mix p.w p.α)
    (h2 : (∫ x, x^2 ∂p.mix) = 1) (clt : DensityCLT) (polar : PolarFormula) :
    ∃ s g : ℕ → ℝ → ℝ,
      EnergyPDF p.mix s ∧ EnergyPDF (stdGaussian ℝ) g ∧
      LocalNormal s ∧ LocalNormal g ∧ p.Coarea s g := by
  obtain ⟨s, g, hs, hg, hZ, hMarg⟩ := polar p.mix p.w p.α hp
  refine ⟨s, g, hs.pdf, hg.pdf,
    square_clt clt hp h2 hs,
    square_clt clt standard_tilt standard_second hg,
    ?_⟩
  constructor
  · intro n
    have hg0 : g n (Count n) ≠ 0 :=
      (hg.positive n (Count n) (by unfold Count; positivity)).ne'
    change normWeight p.w n =
      exp (-p.α * Count n) * (s n (Count n) / g n (Count n))
    rw [hZ n, mul_div_cancel_right₀ _ hg0, neg_mul, Real.exp_neg,
      ← mul_assoc, inv_mul_cancel₀ (Real.exp_ne_zero _), one_mul]
  · intro n φ hφ
    have hs0 : s (n+1) (Count (n+1)) ≠ 0 :=
      (hs.positive (n+1) (Count (n+1)) (by unfold Count; positivity)).ne'
    simp only [ratio, ← mul_div_assoc]
    rw [integral_div]
    apply (eq_div_iff hs0).2
    rw [mul_comm]
    exact hMarg n φ hφ

end Temp

end KacRelaxation
