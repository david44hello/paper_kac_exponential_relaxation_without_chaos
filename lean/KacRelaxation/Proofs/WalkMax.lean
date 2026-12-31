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

theorem walk_maximum {u d : ℝ → ℝ} {c B : ℝ} (hc : 0 < c)
    (hi : ∀ t : ℝ, 0 ≤ t → IntervalIntegrable d volume 0 t)
    (h : ∀ t : ℝ, 0 ≤ t → u t = u 0 + ∫ s in (0:ℝ)..t, d s)
    (hd : ∀ t : ℝ, 0 ≤ t → d t ≤ B - c * u t) :
    ∀ t : ℝ, 0 ≤ t → u t ≤ max (u 0) (B / c) := by
  intro t ht
  have hI : IntegrableOn d (uIcc 0 t) volume := by
    rw [uIcc_of_le ht, integrableOn_Icc_iff_integrableOn_Ioc]
    exact (hi t ht).1
  have hprim :
      ContinuousOn (fun r : ℝ => ∫ x in (0 : ℝ)..r, d x) (Icc 0 t) := by
    rw [← uIcc_of_le ht]
    apply intervalIntegral.continuousOn_primitive_interval hI
    all_goals simp [uIcc_of_le ht, ht]
  have hu : ContinuousOn u (Icc 0 t) := by
    have hconst : ContinuousOn (fun _ : ℝ => u 0) (Icc 0 t) :=
      continuousOn_const
    exact (hconst.add hprim).congr (fun r hr => h r hr.1)
  have hcont : Continuous (fun x : Icc (0 : ℝ) t => u x) :=
    continuousOn_iff_continuous_restrict.mp hu
  let K : Set (Icc (0 : ℝ) t) :=
    (fun x : Icc (0 : ℝ) t => u x) ⁻¹' Iic (max (u 0) (B / c))
  have hK : IsCompact K := by
    have hclosed : IsClosed K := isClosed_Iic.preimage hcont
    exact hclosed.isCompact
  have hne : K.Nonempty :=
    ⟨⟨0, le_rfl, ht⟩, le_max_left (u 0) (B / c)⟩
  have hval : ContinuousOn (fun x : Icc (0 : ℝ) t => (x : ℝ)) K :=
    continuous_subtype_val.continuousOn
  obtain ⟨⟨s, hs⟩, hsK, hmax⟩ :=
    hK.exists_isMaxOn hne hval
  have hs0 : 0 ≤ s := hs.1
  have hst : s ≤ t := hs.2
  have hus : u s ≤ max (u 0) (B / c) := hsK
  have hds : ∀ r ∈ Ioc s t, d r ≤ 0 := by
    intro r hr
    have hr0 : 0 ≤ r := hs0.trans hr.1.le
    have hBr : B / c ≤ u r := by
      apply le_of_not_gt
      intro hlt
      have hrK : (⟨r, hr0, hr.2⟩ : Icc (0 : ℝ) t) ∈ K :=
        hlt.le.trans (le_max_right (u 0) (B / c))
      have hrs : r ≤ s := hmax hrK
      exact (not_le_of_gt hr.1) hrs
    apply (hd r hr0).trans
    apply sub_nonpos.mpr
    rw [mul_comm c (u r)]
    exact (div_le_iff₀ hc).mp hBr
  have hnonpos : (∫ r in s..t, d r) ≤ 0 := by
    rw [intervalIntegral.integral_of_le hst, ← neg_nonneg, ← integral_neg]
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact neg_nonneg.mpr (hds r hr)
  have hint : IntervalIntegrable d volume s t :=
    (hi s hs0).symm.trans (hi t ht)
  calc
    u t = u s + ∫ r in s..t, d r := by
      rw [h t ht, h s hs0, add_assoc,
        intervalIntegral.integral_add_adjacent_intervals (hi s hs0) hint]
    _ ≤ u s := add_le_of_nonpos_right hnonpos
    _ ≤ max (u 0) (B / c) := hus

end KacRelaxation
