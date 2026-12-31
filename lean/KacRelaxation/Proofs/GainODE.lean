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

private lemma gain_ode_step {ι : Type*} (J : ι → ι) {q : ℝ} (hq : 0 < q)
    (u : ι → ℝ → ℝ) (hzero : ∀ i, u i 0 ≤ 0)
    (hcont : ∀ i, ContinuousOn (u i) (Ici 0))
    (hd : ∀ i t, 0 < t → HasDerivAt (u i) (q * (u (J i) t - u i t)) t)
    {T A : ℝ} (hT : 0 ≤ T) (hA : 0 ≤ A)
    (hb : ∀ i t, t ∈ Icc (0 : ℝ) T → u i t ≤ A) :
    ∀ i t, t ∈ Icc (0 : ℝ) T →
      u i t ≤ (1 - Real.exp (-(q * T))) * A := by
  intro i t ht
  let f : ℝ → ℝ := fun x => Real.exp (q * x) * (u i x - A)
  have huc : ContinuousOn (u i) (Icc (0 : ℝ) T) :=
    (hcont i).mono (fun _ hx => hx.1)
  have hec : Continuous (fun x : ℝ => Real.exp (q * x)) := by
    fun_prop
  have hac : ContinuousOn (fun _ : ℝ => A) (Icc (0 : ℝ) T) :=
    continuousOn_const
  have hfc : ContinuousOn f (Icc (0 : ℝ) T) :=
    hec.continuousOn.mul (huc.sub hac)
  have hder : ∀ x ∈ interior (Icc (0 : ℝ) T),
      HasDerivAt f (Real.exp (q * x) * (q * (u (J i) x - A))) x := by
    intro x hx
    rw [interior_Icc] at hx
    have he : HasDerivAt (fun y : ℝ => Real.exp (q * y))
        (Real.exp (q * x) * q) x := by
      simpa only [mul_one] using ((hasDerivAt_id' x).const_mul q).exp
    rw [show Real.exp (q * x) * (q * (u (J i) x - A)) =
      Real.exp (q * x) * q * (u i x - A) +
        Real.exp (q * x) * (q * (u (J i) x - u i x)) by ring]
    exact he.mul ((hd i x hx.1).sub_const A)
  have hanti : AntitoneOn f (Icc (0 : ℝ) T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hfc
    · intro x hx
      exact (hder x hx).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hder x hx).deriv]
      rw [interior_Icc] at hx
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
        (mul_nonpos_of_nonneg_of_nonpos hq.le
          (sub_nonpos.mpr (hb (J i) x ⟨hx.1.le, hx.2.le⟩)))
  have hh := hanti (show (0 : ℝ) ∈ Icc (0 : ℝ) T from ⟨le_rfl, hT⟩) ht ht.1
  change Real.exp (q * t) * (u i t - A) ≤
    Real.exp (q * 0) * (u i 0 - A) at hh
  rw [mul_zero, Real.exp_zero, one_mul] at hh
  have hh' : Real.exp (q * t) * (u i t - A) ≤ -A := by
    linarith only [hh, hzero i]
  have h1 : u i t - A ≤ Real.exp (-(q * t)) * (-A) := by
    have he := mul_le_mul_of_nonneg_left hh' (Real.exp_pos (-(q * t))).le
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at he
    exact he
  have h2 : Real.exp (-(q * T)) ≤ Real.exp (-(q * t)) :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left ht.2 hq.le))
  calc
    u i t ≤ (1 - Real.exp (-(q * t))) * A := by
      linarith only [h1]
    _ ≤ (1 - Real.exp (-(q * T))) * A :=
      mul_le_mul_of_nonneg_right (sub_le_sub_left h2 1) hA

theorem gain_ode {ι : Type*} (J : ι → ι) {q B : ℝ} (hq : 0 < q)
    (u : ι → ℝ → ℝ) (hbound : ∀ i t, 0 ≤ t → u i t ≤ B)
    (hzero : ∀ i, u i 0 ≤ 0) (hcont : ∀ i, ContinuousOn (u i) (Ici 0))
    (hd : ∀ i t, 0 < t → HasDerivAt (u i) (q * (u (J i) t - u i t)) t) :
    ∀ i t, 0 ≤ t → u i t ≤ 0 := by
  intro i t ht
  let r : ℝ := 1 - Real.exp (-(q * t))
  have hr : 0 ≤ r := by
    apply sub_nonneg.mpr
    exact (Real.exp_le_exp.mpr
      (neg_nonpos.mpr (mul_nonneg hq.le ht))).trans_eq Real.exp_zero
  have hr1 : r < 1 := sub_lt_self _ (Real.exp_pos _)
  have hiter : ∀ n : ℕ, ∀ j s, s ∈ Icc (0 : ℝ) t →
      u j s ≤ r ^ n * max B 0 := by
    intro n
    induction n with
    | zero =>
      intro j s hs
      rw [pow_zero, one_mul]
      exact (hbound j s hs.1).trans (le_max_left _ _)
    | succ n ih =>
      intro j s hs
      have hA : 0 ≤ r ^ n * max B 0 :=
        mul_nonneg (pow_nonneg hr n) (le_max_right _ _)
      rw [pow_succ', mul_assoc]
      exact gain_ode_step J hq u hzero hcont hd ht hA ih j s hs
  have hlim : Tendsto (fun n : ℕ => r ^ n * max B 0) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr hr1).mul_const (max B 0)
  exact ge_of_tendsto hlim
    (Eventually.of_forall (fun n => hiter n i t ⟨ht, le_rfl⟩))

end KacRelaxation
