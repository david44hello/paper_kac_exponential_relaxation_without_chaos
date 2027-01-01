-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.LimitUpper
public import KacRelaxation.Proofs.StirlingGamma
public import KacRelaxation.Proofs.NormalForm
public import KacRelaxation.Proofs.ThinBall
public import KacRelaxation.Proofs.LowerConstant
public import KacRelaxation.Proofs.ProductDensity
public import KacRelaxation.Proofs.ShellSplit

@[expose] public section
noncomputable section
open Real Set MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KacRelaxation.Fast

/-- The probability of a thin shell around the sphere with momentum zero and energy 3N, for independent
normal velocities, is at least of the order δ⁴/N². -/
theorem limit_lower : ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
    ENNReal.ofReal (c*δ^4/(Count n)^2) ≤ free n (shell n δ) := by
  obtain ⟨c,hc,h⟩ := lower_constant Tell.stirling_gamma
  refine ⟨c,hc,fun n => ⟨1,one_pos,fun δ h0 h1 => ?_⟩⟩
  have hN : 2 ≤ n+2 := by omega
  have hNr : (2:ℝ) ≤ Count n := by unfold Count; exact_mod_cast hN
  have hN0 : 0 < Count n := by linarith
  have hcast : ((3*(n+2)-3 : ℕ):ℝ) = 3*Count n-3 := by
    rw [Nat.cast_sub (by omega)]; unfold Count; push_cast; ring
  have p1 := pi_density_lower (n+2) normal Tell.normal_density (shell n δ) (shell_meas n δ)
    (3*Count n+δ) (fun x hx => by
      have := (abs_lt.mp hx.2).2
      change energy x ≤ _
      linarith)
  have p2 := split_volume (n+2) hN δ h0 h1
  have p3 := thin_ball (3*(n+2)-3) (by omega) (3*Count n) δ h0 (by linarith)
  rw [hcast] at p3
  have p4 : volume (Metric.ball (0 : V) (δ/√(Count n))) = ENNReal.ofReal ((δ/√(Count n))^3*(π*4/3)) := by
    rw [EuclideanSpace.volume_ball_fin_three,← ENNReal.ofReal_pow (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
  have hb : 0 < 3*Count n-1/2 := by linarith
  have hG : 0 < Real.Gamma ((3*Count n-3)/2+1) := Real.Gamma_pos_of_pos (by linarith)
  have hd : 0 < (3*Count n-3)/2 := by linarith
  have hfin : c*δ^4/(Count n)^2 ≤
      ((2*π)^(-(3*(Count n)/2))*exp (-(3*Count n+δ)/2))*(((δ/√(Count n))^3*(π*4/3))*
        (π^((3*Count n-3)/2)/Real.Gamma ((3*Count n-3)/2+1)*((3*Count n-3)/2)*
          (3*Count n-δ/2)^((3*Count n-3)/2-1)*δ)) := by
    have h2 := mul_le_mul_of_nonneg_right (h (n+2) hN) (by positivity : 0 ≤ δ^4)
    have e1 : exp (-(3*Count n+1)/2) ≤ exp (-(3*Count n+δ)/2) := exp_le_exp.mpr (by linarith)
    have e2 : (3*Count n-1/2)^((3*Count n-3)/2-1) ≤ (3*Count n-δ/2)^((3*Count n-3)/2-1) :=
      rpow_le_rpow hb.le (by linarith) (by linarith)
    calc c*δ^4/(Count n)^2 = c/(Count n)^2*δ^4 := by ring
      _ ≤ _ := h2
      _ = ((2*π)^(-(3*(Count n)/2))*exp (-(3*Count n+1)/2))*(((δ/√(Count n))^3*(π*4/3))*
        (π^((3*Count n-3)/2)/Real.Gamma ((3*Count n-3)/2+1)*((3*Count n-3)/2)*
          (3*Count n-1/2)^((3*Count n-3)/2-1)*δ)) := by
        simp only [Count]; ring
      _ ≤ _ := by gcongr
  calc ENNReal.ofReal (c*δ^4/(Count n)^2) ≤ _ := ENNReal.ofReal_le_ofReal hfin
    _ = ENNReal.ofReal ((2*π)^(-(3*(Count n)/2))*exp (-(3*Count n+δ)/2))*
        (volume (Metric.ball (0 : V) (δ/√(Count n)))*
          ENNReal.ofReal (π^((3*Count n-3)/2)/Real.Gamma ((3*Count n-3)/2+1)*((3*Count n-3)/2)*
          (3*Count n-δ/2)^((3*Count n-3)/2-1)*δ)) := by
      rw [p4,← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
    _ ≤ ENNReal.ofReal ((2*π)^(-(3*(Count n)/2))*exp (-(3*Count n+δ)/2))*volume (shell n δ) :=
      mul_le_mul' le_rfl ((mul_le_mul' le_rfl p3).trans p2)
    _ ≤ _ := p1

/-- Both bounds of local limit type in the proof of Lemma 5.9. -/
theorem local_limit : LocalLimit := ⟨limit_upper Tell.normal_density,limit_lower⟩

end KacRelaxation.Fast
