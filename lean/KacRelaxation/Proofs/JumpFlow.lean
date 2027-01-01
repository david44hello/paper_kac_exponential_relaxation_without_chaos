-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section
open Real Set Filter Topology

namespace KacRelaxation.Relax

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {T : E →L[ℝ] E} {q s t : ℝ}

/-- The semigroup of a jump process with the total rate q, whose jumps act by T. -/
def jumpFlow (T : E →L[ℝ] E) (q t : ℝ) : E →L[ℝ] E := Real.exp (-(q*t)) • NormedSpace.exp ((q*t) • T)

/-- The probability of k jumps. -/
def jumpCount (q t : ℝ) (k : ℕ) : ℝ := Real.exp (-(q*t))*((q*t)^k*(k.factorial:ℝ)⁻¹)

lemma jumpCount_nonneg (hq : 0 ≤ q) (ht : 0 ≤ t) (k : ℕ) : 0 ≤ jumpCount q t k := by
  have := mul_nonneg hq ht
  unfold jumpCount
  positivity

lemma jumpCount_sum (q t : ℝ) : HasSum (jumpCount q t) 1 := by
  have h1 := (NormedSpace.exp_series_hasSum_exp' (𝕂:=ℝ) (q*t)).mul_left (Real.exp (-(q*t)))
  have h2 : Real.exp (-(q*t))*NormedSpace.exp (q*t) = 1 := by
    rw [← Real.exp_eq_exp_ℝ,← Real.exp_add,neg_add_cancel,Real.exp_zero]
  rw [h2] at h1
  refine h1.congr_fun fun k => ?_
  unfold jumpCount
  rw [smul_eq_mul,mul_comm ((q*t)^k)]

/-- The sum over the number of jumps. -/
lemma jumpFlow_sum (T : E →L[ℝ] E) (q t : ℝ) (f : E) :
    HasSum (fun k => jumpCount q t k • (T^k) f) (jumpFlow T q t f) := by
  have h1 := (NormedSpace.exp_series_hasSum_exp' (𝕂:=ℝ) ((q*t) • T)).const_smul (Real.exp (-(q*t)))
  have h2 := (ContinuousLinearMap.apply ℝ E f).hasSum h1
  refine h2.congr_fun fun k => ?_
  change _ = (Real.exp (-(q*t)) • ((k.factorial:ℝ)⁻¹ • ((q*t) • T)^k)) f
  rw [smul_pow,smul_smul,smul_smul]
  unfold jumpCount
  rw [mul_comm ((q*t)^k),← mul_assoc]
  rfl

/-- A closed cone that is kept by one jump is kept by the semigroup. -/
theorem jumpFlow_cone {C : Set E} (hC : IsClosed C) (h0 : 0 ∈ C) (hadd : ∀ x ∈ C, ∀ y ∈ C, x+y ∈ C)
    (hsmul : ∀ r : ℝ, 0 ≤ r → ∀ x ∈ C, r • x ∈ C) (hT : MapsTo T C C) (hq : 0 ≤ q) (ht : 0 ≤ t) :
    MapsTo (jumpFlow T q t) C C := by
  intro f hf
  have hk (k : ℕ) : (T^k) f ∈ C := by
    induction k with
    | zero => simpa using hf
    | succ k ih =>
      rw [pow_succ']
      exact hT ih
  refine hC.mem_of_tendsto (jumpFlow_sum T q t f) (Eventually.of_forall fun S => ?_)
  exact Finset.sum_induction _ (· ∈ C) (fun x y hx hy => hadd x hx y hy) h0
    fun k _ => hsmul _ (jumpCount_nonneg hq ht k) _ (hk k)

/-- What one jump does not change is not changed by the semigroup. -/
theorem jumpFlow_invariant (l : E →L[ℝ] F) (h : ∀ f, l (T f) = l f) (f : E) : l (jumpFlow T q t f) = l f := by
  have hk (k : ℕ) : l ((T^k) f) = l f := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ']
      exact (h _).trans ih
  have h1 := l.hasSum (jumpFlow_sum T q t f)
  have h2 := (jumpCount_sum q t).smul_const (l f)
  rw [one_smul] at h2
  refine h1.unique (h2.congr_fun fun k => ?_)
  change l (jumpCount q t k • (T^k) f) = _
  rw [map_smul,hk]

/-- A state that one jump keeps is kept. -/
theorem jumpFlow_fixed {u : E} (h : T u = u) : jumpFlow T q t u = u := by
  have hk (k : ℕ) : (T^k) u = u := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ']
      exact (congrArg T ih).trans h
  have h1 := jumpFlow_sum T q t u
  simp only [hk] at h1
  have h2 := (jumpCount_sum q t).smul_const u
  rw [one_smul] at h2
  exact h1.unique h2

lemma jumpFlow_zero (T : E →L[ℝ] E) (q : ℝ) : jumpFlow T q 0 = 1 := by
  unfold jumpFlow
  rw [mul_zero,neg_zero,Real.exp_zero,zero_smul,NormedSpace.exp_zero,one_smul]

theorem jumpFlow_add (T : E →L[ℝ] E) (q s t : ℝ) : jumpFlow T q (s+t) = jumpFlow T q t*jumpFlow T q s := by
  letI := NormedAlgebra.restrictScalars ℚ ℝ (E →L[ℝ] E)
  have hc : Commute ((q*t) • T) ((q*s) • T) := ((Commute.refl T).smul_left _).smul_right _
  unfold jumpFlow
  rw [show q*(s+t) = q*t+q*s by ring,add_smul,NormedSpace.exp_add_of_commute hc,neg_add,Real.exp_add,
    smul_mul_smul_comm]

/-- A symmetry of one jump is a symmetry of the semigroup. -/
theorem jumpFlow_commute {S : E →L[ℝ] E} (h : Commute S T) : Commute S (jumpFlow T q t) :=
  ((h.smul_right (q*t)).exp_right).smul_right _

/-- The master equation of the semigroup. -/
theorem jumpFlow_deriv (T : E →L[ℝ] E) (q t : ℝ) (f : E) :
    HasDerivAt (fun r => jumpFlow T q r f) (q • (T (jumpFlow T q t f)-jumpFlow T q t f)) t := by
  have h0 : HasDerivAt (fun r : ℝ => q*r) q t := by simpa using (hasDerivAt_id t).const_mul q
  have h1 : HasDerivAt (fun r : ℝ => Real.exp (-(q*r))) (Real.exp (-(q*t))*(-q)) t := h0.neg.exp
  have h2 : HasDerivAt (fun r : ℝ => NormedSpace.exp ((q*r) • T)) (q • (T*NormedSpace.exp ((q*t) • T))) t :=
    (hasDerivAt_exp_smul_const' T (q*t)).scomp t h0
  have h3 := h1.smul h2
  have h4 := ((ContinuousLinearMap.apply ℝ E f).hasFDerivAt.comp_hasDerivAt t h3)
  refine h4.congr_deriv ?_
  let X : E →L[ℝ] E := NormedSpace.exp ((q*t) • T)
  change Real.exp (-(q*t)) • (q • T (X f))+(Real.exp (-(q*t))*(-q)) • X f =
    q • (T (Real.exp (-(q*t)) • X f)-Real.exp (-(q*t)) • X f)
  rw [map_smul]
  module

end KacRelaxation.Relax
