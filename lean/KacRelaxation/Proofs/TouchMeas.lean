-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Analysis.BoundedVariation
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
public import Mathlib.MeasureTheory.Order.Group.Lattice
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Tactic

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace KacRelaxation

theorem tangent_meas {h : ℝ → ℝ} {K : ℝ≥0} {D : ℝ → ℝ≥0∞}
    (hl : LipschitzOnWith K h (Ici 0))
    (hs : ∀ s, 0 < s → ∃ (m : ℝ → ℝ) (a : ℝ), HasDerivAt m a s ∧ a ≤ 0 ∧
      D s = ENNReal.ofReal (-a) ∧ ∀ t, 0 ≤ t → m t - m s ≤ h t - h s) :
    AEMeasurable D (volume.restrict (Ici 0)) := by
  have hmeas : Measurable (fun s : ℝ => ENNReal.ofReal (-deriv h s)) :=
    (measurable_deriv h).neg.ennreal_ofReal
  have hpos : ∀ᵐ s ∂volume.restrict (Ici (0 : ℝ)), 0 < s := by
    rw [ae_restrict_iff' measurableSet_Ici]
    have hne : ∀ᵐ s : ℝ ∂volume, s ≠ 0 := by
      simp [ae_iff]
    filter_upwards [hne] with s hsne
    intro hmem
    exact lt_of_le_of_ne (mem_Ici.mp hmem) (Ne.symm hsne)
  have hdiff : ∀ᵐ s ∂volume.restrict (Ici (0 : ℝ)),
      DifferentiableWithinAt ℝ h (Ici 0) s := by
    first
    | exact hl.ae_differentiableWithinAt_real
    | exact hl.ae_differentiableWithinAt_real measurableSet_Ici
    | exact (ae_restrict_iff' measurableSet_Ici).2 hl.ae_differentiableWithinAt_real
  refine hmeas.aemeasurable.congr ?_
  filter_upwards [hpos, hdiff] with s hs0 hd
  have hd' : DifferentiableAt ℝ h s :=
    hd.differentiableAt (Ici_mem_nhds hs0)
  obtain ⟨m, a, hm, _, hD, htouch⟩ := hs s hs0
  have hmin : IsLocalMin (fun t => h t - m t) s := by
    filter_upwards [Ici_mem_nhds hs0] with t ht
    change h s - m s ≤ h t - m t
    linarith [htouch t (mem_Ici.mp ht)]
  have heq : deriv h s - a = 0 :=
    hmin.hasDerivAt_eq_zero (hd'.hasDerivAt.sub hm)
  change ENNReal.ofReal (-deriv h s) = D s
  rw [sub_eq_zero.mp heq, hD]

end KacRelaxation
