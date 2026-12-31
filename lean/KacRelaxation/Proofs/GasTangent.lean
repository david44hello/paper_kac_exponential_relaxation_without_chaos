-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.CutSymmetry
public import KacRelaxation.Proofs.TouchTime
public import KacRelaxation.Proofs.SmoothTest
public import KacRelaxation.Proofs.SmoothTangent

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation

variable {n : ℕ} {b : Kernel} {γ q ε B : ℝ} {F : ℝ → Gas n → ℝ}
    {J : (Gas n → ℝ) → Gas n → ℝ}

def gasValue (F : ℝ → Gas n → ℝ) (ε B : ℝ) (φ : Gas n → ℝ) (t : ℝ) :=
  logRange ε B / Count n * meanTest (πN n) (F t) φ

def gasSlope (γ : ℝ) (b : Kernel) (f : Gas n → ℝ) (ε B : ℝ) (φ : Gas n → ℝ) :=
  logRange ε B / Count n * ∫ v, gasGenerator γ b φ v * f v ∂πN n

theorem gas_slope_eq (hj : Jump (πN n) (gasGenerator γ b) J q)
    {f φ : Gas n → ℝ} (hf : Density (πN n) f) (hp : Test φ) :
    gasSlope γ b f ε B φ = logRange ε B / Count n *
      (q * (meanTest (πN n) f (J φ) - meanTest (πN n) f φ)) := by
  have he : (fun v => gasGenerator γ b φ v * f v) =ᵐ[πN n]
      (fun v => q * (J φ v * f v - φ v * f v)) := by
    filter_upwards [hj.gen φ hp] with v hv
    rw [hv, mul_assoc, sub_mul]
  rw [gasSlope, integral_congr_ae he, integral_const_mul,
    integral_sub (mean_bounds hf (hj.maps φ hp)).2.2 (mean_bounds hf hp).2.2]
  rfl

theorem gas_test_time (hj : Jump (πN n) (gasGenerator γ b) J q)
    (hF : CutSolution γ b F) (he : 0 < ε) (hb : 0 < B)
    {φ : Gas n → ℝ} (hp : Test φ) :
    ContinuousOn (gasValue F ε B φ) (Ici 0) ∧
      ∀ r, 0 < r → HasDerivAt (gasValue F ε B φ) (gasSlope γ b (F r) ε B φ) r ∧
        |gasSlope γ b (F r) ε B φ| ≤ logRange ε B / Count n * q := by
  obtain ⟨hc,hd⟩ := gain_equation hj hF.1 hp
  refine ⟨continuousOn_const.mul hc, ?_⟩
  intro r hr
  have hf := hF.1.1 r hr.le
  rw [gas_slope_eq hj hf hp]
  refine ⟨(hd r hr).const_mul _, ?_⟩
  obtain ⟨h1,h2,_⟩ := mean_bounds hf hp
  obtain ⟨h3,h4,_⟩ := mean_bounds hf (hj.maps φ hp)
  have hR : 0 < logRange ε B / Count n * q :=
    mul_pos (div_pos (log_test hf.meas he hb).1 (by unfold Count; positivity)) hj.freq
  rw [← mul_assoc, abs_mul, abs_of_pos hR]
  exact mul_le_of_le_one_right hR.le (abs_le.mpr ⟨by linarith, by linarith⟩)

theorem gas_touch (hF : CutSolution γ b F) (he : 0 < ε) (hb : 0 < B)
    (hc : ∀ t, 0 ≤ t → ∀ᵐ v ∂πN n, F t v ≤ B)
    {s : ℝ} (hs : 0 ≤ s) (t : ℝ) (ht : 0 ≤ t) :
    let φ := logTest ε B (F s)
    gasValue F ε B φ t - gasValue F ε B φ s ≤
      smoothH (πN n) ε (F t) / Count n - smoothH (πN n) ε (F s) / Count n := by
  let _ := gas_probability n
  have hf := hF.1.1 s hs
  obtain ⟨_, hp, hlog⟩ := log_test hf.meas he hb
  have h := smooth_tangent he hf (hF.1.1 t ht) (hc s hs) (hc t ht) hp
    (by filter_upwards [hf.nonneg, hc s hs] with v hv hv'; exact hlog v hv hv')
  dsimp only [gasValue]
  rw [← mul_sub, div_mul_eq_mul_div, ← sub_div]
  exact div_le_div_of_nonneg_right h (by unfold Count; positivity)

theorem gas_smooth_lipschitz (hj : Jump (πN n) (gasGenerator γ b) J q)
    (hF : CutSolution γ b F) (he : 0 < ε) (hb : 0 < B)
    (hc : ∀ t, 0 ≤ t → ∀ᵐ v ∂πN n, F t v ≤ B) :
    LipschitzOnWith (logRange ε B / Count n * q).toNNReal
      (fun t => smoothH (πN n) ε (F t) / Count n) (Ici 0) := by
  have hR := (log_test (hF.1.1 0 le_rfl).meas he hb).1
  apply tangent_lipschitz (mul_nonneg (div_nonneg hR.le (by unfold Count; positivity)) hj.freq.le)
  intro s hs
  obtain ⟨hc',hd⟩ := gas_test_time hj hF he hb (log_test (hF.1.1 s hs).meas he hb).2.1
  exact ⟨_, hc', fun r hr => ⟨_, hd r hr⟩, gas_touch hF he hb hc hs⟩

end KacRelaxation
