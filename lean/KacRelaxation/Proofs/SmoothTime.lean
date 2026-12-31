-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.WalkSymmetry
public import KacRelaxation.Proofs.TouchTime
public import KacRelaxation.Proofs.SmoothTest
public import KacRelaxation.Proofs.SmoothTangent

@[expose] public section
noncomputable section
open Real Set MeasureTheory

namespace KacRelaxation

variable {n : ℕ} {F : ℝ → Walk n → ℝ} {B ε : ℝ}

def testValue (F : ℝ → Walk n → ℝ) (ε B : ℝ) (φ : Walk n → ℝ) (r : ℝ) :=
  logRange ε B / Count n * meanTest (σ n) (F r) φ

def testSlope (f : Walk n → ℝ) (ε B : ℝ) (φ : Walk n → ℝ) :=
  logRange ε B * (meanTest (σ n) f (walkGain φ) - meanTest (σ n) f φ)

theorem test_time (hF : WalkSolution F) (he : 0 < ε) (hb : 0 < B)
    {φ : Walk n → ℝ} (hp : Test φ) :
    ContinuousOn (testValue F ε B φ) (Ici 0) ∧
      ∀ r, 0 < r → HasDerivAt (testValue F ε B φ) (testSlope (F r) ε B φ) r ∧
        |testSlope (F r) ε B φ| ≤ logRange ε B := by
  have hj := walk_jump n
  obtain ⟨hc, hd⟩ := gain_equation hj hF.1 hp
  refine ⟨continuousOn_const.mul hc, ?_⟩
  intro r hr
  constructor
  · have h := (hd r hr).const_mul (logRange ε B / Count n)
    rw [← mul_assoc, div_mul_cancel₀ _ hj.freq.ne'] at h
    exact h
  · have hf := hF.1.1 r hr.le
    obtain ⟨h1, h2, _⟩ := mean_bounds hf hp
    obtain ⟨h3, h4, _⟩ := mean_bounds hf (hj.maps φ hp)
    have hpos := (log_test hf.meas he hb).1
    rw [testSlope, abs_mul, abs_of_pos hpos]
    exact mul_le_of_le_one_right hpos.le (abs_le.mpr ⟨by linarith, by linarith⟩)

/-- Freeze the logarithm at one time. Convexity supplies a lower tangent
at this time and the weak master equation differentiates that tangent. -/
theorem test_touch (hF : WalkSolution F) (he : 0 < ε) (hb : 0 < B)
    (hc : ∀ t, 0 ≤ t → ∀ᵐ v ∂σ n, F t v ≤ B)
    {s : ℝ} (hs : 0 ≤ s) (t : ℝ) (ht : 0 ≤ t) :
    let φ := logTest ε B (F s)
    testValue F ε B φ t - testValue F ε B φ s ≤
      smoothH (σ n) ε (F t) / Count n - smoothH (σ n) ε (F s) / Count n := by
  let _ := walk_probability n
  have hf := hF.1.1 s hs
  obtain ⟨_, hp, hlog⟩ := log_test hf.meas he hb
  have h := smooth_tangent he hf (hF.1.1 t ht) (hc s hs) (hc t ht) hp
    (by filter_upwards [hf.nonneg, hc s hs] with v hv hv'; exact hlog v hv hv')
  dsimp only [testValue]
  rw [← mul_sub, div_mul_eq_mul_div, ← sub_div]
  exact div_le_div_of_nonneg_right h (walk_jump n).freq.le

theorem smooth_lipschitz (hF : WalkSolution F) (he : 0 < ε) (hb : 0 < B)
    (hc : ∀ t, 0 ≤ t → ∀ᵐ v ∂σ n, F t v ≤ B) :
    LipschitzOnWith (logRange ε B).toNNReal
      (fun t => smoothH (σ n) ε (F t) / Count n) (Ici 0) := by
  apply tangent_lipschitz (log_test (hF.1.1 0 le_rfl).meas he hb).1.le
  intro s hs
  obtain ⟨hc', hd⟩ := test_time hF he hb (log_test (hF.1.1 s hs).meas he hb).2.1
  exact ⟨_, hc', fun r hr => ⟨_, hd r hr⟩, test_touch hF he hb hc hs⟩

end KacRelaxation
