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

private lemma tangent_bound_of_lt {m : ℝ → ℝ} {K x y : ℝ}
    (hcont : ContinuousOn m (Ici 0))
    (hder : ∀ t, 0 < t → ∃ a : ℝ, HasDerivAt m a t ∧ |a| ≤ K)
    (hx : 0 ≤ x) (hxy : x < y) :
    |m y - m x| ≤ K * |y - x| := by
  have hc : ContinuousOn m (Icc x y) :=
    hcont.mono fun _ ht => hx.trans ht.1
  have hd : DifferentiableOn ℝ m (Ioo x y) := by
    intro t ht
    obtain ⟨a, ha, _⟩ := hder t (hx.trans_lt ht.1)
    exact ha.differentiableAt.differentiableWithinAt
  obtain ⟨c, hc', heq⟩ := exists_deriv_eq_slope m hxy hc hd
  obtain ⟨a, ha, haK⟩ := hder c (hx.trans_lt hc'.1)
  have hpos : 0 < |y - x| := abs_pos.mpr (sub_pos.mpr hxy).ne'
  apply (div_le_iff₀ hpos).mp
  rw [← abs_div, ← heq, ha.deriv]
  exact haK

theorem tangent_lipschitz {h : ℝ → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hs : ∀ s, 0 ≤ s → ∃ m : ℝ → ℝ, ContinuousOn m (Ici 0) ∧
      (∀ t, 0 < t → ∃ a : ℝ, HasDerivAt m a t ∧ |a| ≤ K) ∧
      ∀ t, 0 ≤ t → m t - m s ≤ h t - h s) :
    LipschitzOnWith (Real.toNNReal K) h (Ici 0) := by
  have haux : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → h x - h y ≤ K * |x - y| := by
    intro x y hx hy
    obtain ⟨m, hcont, hder, htan⟩ := hs x hx
    have hm : |m x - m y| ≤ K * |x - y| := by
      rcases lt_trichotomy x y with hxy | hxy | hxy
      · rw [abs_sub_comm (m x) (m y), abs_sub_comm x y]
        exact tangent_bound_of_lt hcont hder hx hxy
      · simp [hxy]
      · exact tangent_bound_of_lt hcont hder hy hxy
    have hcomp := neg_le_neg (htan y hy)
    rw [neg_sub, neg_sub] at hcomp
    exact hcomp.trans ((le_abs_self _).trans hm)
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hK]
  refine abs_le.mpr ⟨?_, haux x y hx hy⟩
  have hrev := haux y x hy hx
  rw [abs_sub_comm y x] at hrev
  simpa only [neg_sub] using neg_le_neg hrev

end KacRelaxation
