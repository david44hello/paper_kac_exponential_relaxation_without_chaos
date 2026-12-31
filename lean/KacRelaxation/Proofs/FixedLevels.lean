-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.EntropyBasic

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation

namespace Shell

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {f : Ω → ℝ} {P : Ω → Measure Ω} {s T p κ D : ℝ}

def high (f : Ω → ℝ) (u : ℝ) := {x | exp u ≤ f x}

def rootCost (f : Ω → ℝ) := fun x => (√(f x) - 1)^2

def localCost (P : Ω → Measure Ω) (f : Ω → ℝ) (x : Ω) :=
  ∫⁻ y, diss (f y) (f x) ∂P x

/-- A set from which jumps rarely leave a second set must be smaller still. -/
def Expansion (μ : Measure Ω) (P : Ω → Measure Ω) (p κ D : ℝ) :=
  ∀ A B : Set Ω, MeasurableSet A → MeasurableSet B →
    (∀ᵐ x ∂μ, x ∈ A → P x Bᶜ < ENNReal.ofReal p) →
      μ.real A ≤ D * μ.real B ^ (1+κ)

def level (f g : Ω → ℝ) (s p u : ℝ) :=
  {x | exp u ≤ f x ∧ f x < exp (u+1) ∧ g x < p * ((1-s)/2) * (f x * log (f x))}

lemma measurable_high (hf : Measurable f) (u : ℝ) : MeasurableSet (high f u) :=
  measurableSet_le measurable_const hf

lemma measurable_level {g : Ω → ℝ} (hf : Measurable f) (hg : Measurable g) (s p u : ℝ) :
    MeasurableSet (level f g s p u) :=
  (measurable_high hf u).inter ((measurableSet_lt hf measurable_const).inter
    (measurableSet_lt hg (measurable_const.mul (hf.mul hf.log))))

lemma high_mass (hf : Density μ f) (hi : Integrable (rootCost f) μ)
    {u : ℝ} (hu : 4 ≤ exp u) :
    μ.real (high f u) * exp u ≤ 1 ∧
    μ.real (high f u) * exp u ≤ 4 * ∫ x, rootCost f x ∂μ := by
  have hm := measurable_high hf.meas u
  let a := (high f u).indicator (fun _ => exp u)
  have ha : Integrable a μ := (integrable_const _).indicator hm
  have he : (∫ x, a x ∂μ) = μ.real (high f u) * exp u := by
    rw [show a = _ from rfl, integral_indicator hm, setIntegral_const, smul_eq_mul]
  rw [← he, ← hf.mass, ← integral_const_mul]
  constructor
  · refine integral_mono_ae ha (density_integrable hf) ?_
    filter_upwards [hf.nonneg] with x hx
    by_cases h : x ∈ high f u
    · exact (indicator_of_mem h _).le.trans (show exp u ≤ f x from h)
    · exact (indicator_of_notMem h _).le.trans hx
  · refine integral_mono_ae ha (hi.const_mul 4) ?_
    filter_upwards [hf.nonneg] with x hx
    change a x ≤ 4 * (√(f x) - 1)^2
    by_cases h : x ∈ high f u
    · have h4 : 4 ≤ f x := hu.trans h
      have h2 : 2 ≤ √(f x) := (le_sqrt (by norm_num) hx).mpr (by linarith)
      have hh : a x = exp u := indicator_of_mem h _
      rw [hh]
      exact (show exp u ≤ f x from h).trans (by nlinarith [sq_sqrt hx])
    · rw [show a x = 0 from indicator_of_notMem h _]
      positivity

lemma large_drop {x y u : ℝ} (hs : 0 < s) (hs' : s < 1) (hu : 0 ≤ u)
    (hsep : log 2 ≤ (1-s)*u) (hx : exp u ≤ x) (hy : 0 ≤ y) (h : y < exp (s*u)) :
    ENNReal.ofReal (((1-s)/2) * (x * log x)) ≤ diss y x := by
  have hx0 := (exp_pos u).trans_le hx
  have hx1 := log_le_log (exp_pos u) hx
  rw [log_exp] at hx1
  have hyx : y < x := lt_of_lt_of_le h ((exp_le_exp.mpr (by nlinarith)).trans hx)
  unfold diss
  rw [if_neg hyx.ne]
  split
  · exact le_top
  next hz =>
    have hy0 : 0 < y := lt_of_le_of_ne hy (Ne.symm fun he => hz (Or.inl he))
    have hl := log_lt_log hy0 h
    rw [log_exp] at hl
    have hl' : (1-s)*log x ≤ log x - log y := by nlinarith
    have h2 : x/2 ≤ x - y := by
      have hle : log (2*y) ≤ log x := by rw [log_mul (by norm_num) hy0.ne']; linarith
      linarith [(log_le_log_iff (by positivity) hx0).mp hle]
    apply ENNReal.ofReal_le_ofReal
    have hmul := mul_le_mul h2 hl' (mul_nonneg (sub_nonneg.mpr hs'.le) (hu.trans hx1))
      (by linarith)
    linarith

end Shell

end KacRelaxation
