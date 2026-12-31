-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.GasSlope
public import KacRelaxation.Proofs.TouchFTC
public import KacRelaxation.Proofs.TouchMeas
public import KacRelaxation.Proofs.DissFatou

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation

variable {n : ℕ} {γ : ℝ} {b : Kernel} {q : ℝ}

/-- Entropy loss at fixed smoothing parameter on the bounded jump process. -/
theorem smooth_gas_law (h : CollisionGeometry) (hb : Cutoff b) (hγ : 0 ≤ γ)
    (hp : ChangeCommutes n)
    (hj : Jump (πN n) (gasGenerator γ b) (gasGain γ b q) q)
    (hsym : CutSymmetry γ b)
    {F : ℝ → Gas n → ℝ} (hF : CutSolution γ b F) {ε B : ℝ} (he : 0 < ε) (hB : 0 < B)
    (hc : ∀ t, 0 ≤ t → ∀ᵐ v ∂πN n, F t v ≤ B) :
    Dissipates (fun t => smoothH (πN n) ε (F t) / Count n)
      (fun t => smoothGasD γ b ε (F t)) ∧
    AEMeasurable (fun t => smoothGasD γ b ε (F t)) (volume.restrict (Ici 0)) := by
  let _ := gas_probability n
  let u (r : ℝ) := smoothH (πN n) ε (F r) / Count n
  have hn (r : ℝ) (hr : 0 ≤ r) : 0 ≤ u r :=
    div_nonneg (smooth_nonneg (hF.1.1 r hr) ⟨B, hc r hr⟩ he) (by unfold Count; positivity)
  have hl := gas_smooth_lipschitz hj hF he hB hc
  have hs (s : ℝ) (hs : 0 < s) :
      ∃ (m : ℝ → ℝ) (a : ℝ), HasDerivAt m a s ∧ a ≤ 0 ∧
        smoothGasD γ b ε (F s) = ENNReal.ofReal (-a) ∧
        ∀ t, 0 ≤ t → m t - m s ≤ u t - u s := by
    have hf := hF.1.1 s hs.le
    have ht := (log_test hf.meas he hB).2.1
    have hder := ((gas_test_time hj hF he hB ht).2 s hs).1
    have hpair := gas_pair_slope h hb hγ hp he hB hf (hc s hs.le) (hsym n F hF s hs.le)
    exact ⟨_, _, hder, hpair.1, hpair.2, gas_touch hF he hB hc hs.le⟩
  exact ⟨tangent_integral hl hn hs, tangent_meas hl hs⟩

end KacRelaxation
