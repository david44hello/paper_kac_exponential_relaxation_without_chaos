-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.CreateChange
public import KacRelaxation.Proofs.CreateKernel
public import KacRelaxation.Proofs.CutPair

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology InnerProductGeometry

namespace KacRelaxation.Create

variable {b : Kernel} {M₁ g₀ r₀ γ s τ e ε A₀ B₀ Y₀ c K : ℝ}

/-- Thresholds for hot pairs. They depend only on the constants of the kernel class. -/
lemma thresholds (hs : 0 < s) (hs1 : s ≤ 1) (M₁ r₀ : ℝ) (hε : 0 < ε) :
    ∃ A₀ B₀ : ℝ, 32 ≤ B₀ ∧ 17*B₀ ≤ A₀ ∧
      (∀ Y, B₀ ≤ Y → 4*(24*Y*exp (-(2*Y/5)) + 2*(32*π/√Y/r₀)) ≤ ε) ∧
      ∀ ρ, A₀ ≤ ρ → 4*(3*quad s ρ*exp (-(ρ/5))*M₁) ≤ ε := by
  have h1 : Tendsto (fun Y : ℝ => 4*(24*Y*exp (-(2*Y/5)) + 2*(32*π/√Y/r₀))) atTop (𝓝 0) := by
    have a1 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (2/5) (by norm_num)
    have a2 := tendsto_sqrt_atTop.const_div_atTop (32*π)
    have a3 := ((a1.const_mul 24).add ((a2.div_const r₀).const_mul 2)).const_mul 4
    simp only [mul_zero,zero_div,add_zero] at a3
    refine a3.congr fun Y => ?_
    rw [rpow_one,show -(2/5)*Y = -(2*Y/5) by ring]
    ring
  let κ := (2/s)^(1/s)
  have hκ : 0 ≤ κ := by unfold κ; positivity
  have hp : 1 ≤ 1/s := by rw [le_div_iff₀ hs]; linarith
  have hquad (ρ : ℝ) (hρ : 1 ≤ ρ) : quad s ρ ≤ ((2+κ)+2*(2+κ)^2)*ρ^(2*(1/s)) := by
    have hρ0 : 0 ≤ ρ := by linarith
    have b1 : ρ ≤ ρ^(1/s) := by simpa using rpow_le_rpow_of_exponent_le hρ hp
    have b2 : (2*ρ/s)^(1/s) = κ*ρ^(1/s) := by
      rw [show 2*ρ/s = 2/s*ρ by ring,mul_rpow (by positivity) hρ0]
    have b3 : base s ρ ≤ (2+κ)*ρ^(1/s) := by unfold base; rw [b2]; linarith
    have b4 := pow_le_pow_left₀ (base_nonneg hs hρ0) b3 2
    have b5 : (ρ^(1/s))^2 = ρ^(2*(1/s)) := by rw [mul_comm,rpow_mul hρ0,rpow_two]
    have b6 : ρ^(1/s) ≤ ρ^(2*(1/s)) := rpow_le_rpow_of_exponent_le hρ (by linarith)
    have b7 := mul_le_mul_of_nonneg_left b6 (show 0 ≤ 2+κ by linarith)
    rw [mul_pow,b5] at b4
    unfold quad
    linarith
  have h2 : Tendsto (fun ρ : ℝ => 4*(3*(((2+κ)+2*(2+κ)^2)*ρ^(2*(1/s)))*exp (-(ρ/5))*|M₁|)) atTop
      (𝓝 0) := by
    have a1 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2*(1/s)) (1/5) (by norm_num)
    have a2 := a1.const_mul (4*3*((2+κ)+2*(2+κ)^2)*|M₁|)
    rw [mul_zero] at a2
    refine a2.congr fun ρ => ?_
    rw [show -(1/5)*ρ = -(ρ/5) by ring]
    ring
  obtain ⟨B₁,hB₁⟩ := eventually_atTop.mp (h1.eventually_le_const hε)
  obtain ⟨A₁,hA₁⟩ := eventually_atTop.mp (h2.eventually_le_const hε)
  let B₀ := max B₁ 32
  refine ⟨max A₁ (max 1 (17*B₀)),B₀,le_max_right _ _,
    (le_max_right _ _).trans (le_max_right _ _),
    fun Y hY => hB₁ Y ((le_max_left _ _).trans hY),fun ρ hρ => ?_⟩
  have hρ1 : 1 ≤ ρ := (le_max_left _ _).trans ((le_max_right _ _).trans hρ)
  refine le_trans ?_ (hA₁ ρ ((le_max_left _ _).trans hρ))
  have h3 := mul_le_mul_of_nonneg_right (hquad ρ hρ1) (exp_pos (-(ρ/5))).le
  have h4 := quad_nonneg hs (show 0 ≤ ρ by linarith)
  have h5 := mul_le_mul_of_nonneg_left (le_abs_self M₁)
    (show 0 ≤ 12*(quad s ρ*exp (-(ρ/5))) by positivity)
  have h6 := mul_le_mul_of_nonneg_right h3 (show 0 ≤ 12*|M₁| by positivity)
  linarith only [h5,h6]

lemma three_mean (hb : Cutoff b) (p₁ p₂ p₃ r X Y : ℝ) :
    angleMean b (fun θ => p₁*cut r θ + p₂*fraction θ + p₃*rare X Y θ) =
      p₁*gain b r + p₂*effective b + p₃*angleMean b (rare X Y) := by
  have m1 := (cut_meas r).const_mul p₁
  have m2 := fraction_meas.const_mul p₂
  have m3 := (rare_meas X Y).const_mul p₃
  have c1 (θ : ℝ) : |p₁*cut r θ| ≤ |p₁| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (cut_abs r θ)
  have c2 (θ : ℝ) : |p₂*fraction θ| ≤ |p₂| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (fraction_abs θ)
  have c3 (θ : ℝ) : |p₃*rare X Y θ| ≤ |p₃| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (rare_abs X Y θ)
  refine (angleMean_add hb (R:=fun θ => p₁*cut r θ + p₂*fraction θ) (m1.add m2)
    (fun θ => (abs_add_le _ _).trans (add_le_add (c1 θ) (c2 θ))) m3 c3).trans ?_
  rw [angleMean_add hb m1 c1 m2 c2,angleMean_const,angleMean_const,angleMean_const,fraction_mean]
  rfl

/-- From a bound for each angle to a bound for the pair. Equal velocities are included. -/
lemma pair_bound (h : CollisionGeometry) (hb : Cutoff b) (hγ : 0 < γ) {ψ : ℝ → ℝ}
    (hψ : Continuous ψ) {v w : V} (p₁ p₂ p₃ r X Y : ℝ)
    (hle : ∀ δ z : ℝ, ∀ θ : ℝ, δ = fraction θ → 0 ≤ δ → δ ≤ 1/2 →
      z^2 ≤ 4*δ*(1-δ)*‖v‖^2*‖w‖^2 → |z| ≤ ‖v‖^2-δ*(‖v‖^2-‖w‖^2) →
      |z| ≤ ‖w‖^2+δ*(‖v‖^2-‖w‖^2) →
      balanced ψ e (‖v‖^2) (‖w‖^2) δ z ≤ p₁*cut r θ + p₂*fraction θ + p₃*rare X Y θ) :
    pairMean γ b ψ e v w ≤ ‖v-w‖^γ *
      (p₁*gain b r + p₂*effective b + p₃*angleMean b (rare X Y)) := by
  by_cases hvw : v-w = 0
  · have h0 : pairMean γ b ψ e v w = 0 := by
      unfold pairMean rate
      simp [hvw,zero_rpow hγ.ne']
    rw [h0,hvw,norm_zero,zero_rpow hγ.ne',zero_mul]
  rw [← three_mean hb]
  refine mirror_bound h hb hψ (((cut_meas r).const_mul p₁).add (fraction_meas.const_mul p₂) |>.add
    ((rare_meas X Y).const_mul p₃)) (C:=|p₁|+|p₂|+|p₃|) (fun θ => ?_) hvw fun u hu => ?_
  · refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_) <;>
      rw [abs_mul]
    · exact mul_le_of_le_one_right (abs_nonneg _) (cut_abs r θ)
    · exact mul_le_of_le_one_right (abs_nonneg _) (fraction_abs θ)
    · exact mul_le_of_le_one_right (abs_nonneg _) (rare_abs X Y θ)
  · obtain ⟨z,h1,h2,h3,h4⟩ := pair_average hvw hu
    rw [h4]
    have := fraction_bounds (angle (v-w) u)
    exact hle _ z _ rfl this.1 this.2.1 h1 h2 h3

lemma sharp_weak {δ x y z : ℝ} (hδ : 0 ≤ δ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : z^2 ≤ 4*δ*(1-δ)*x*y) : z^2 ≤ 4*δ*x*y := by
  have : 0 ≤ δ*δ*(x*y) := by positivity
  linarith

/-- The faster particle keeps its energy, when it is much faster. -/
lemma keep_fast {δ x y z : ℝ} (hδ1 : δ ≤ 1/2) (hy : 0 ≤ y) (h : 16*y ≤ x)
    (hz : z^2 ≤ 4*δ*(1-δ)*x*y) : (x+y)/5 ≤ x-δ*(x-y)-|z| := by
  have hx : 0 ≤ x := by linarith
  have h1 : |z| ≤ x/4 := by
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    have a1 := mul_nonneg (sq_nonneg (1-2*δ)) (mul_nonneg hx hy)
    have a2 := mul_le_mul_of_nonneg_left h hx
    linarith only [hz,a1,a2]
  have h2 := mul_le_mul_of_nonneg_right hδ1 (show 0 ≤ x-y by linarith)
  linarith

lemma keep_both {δ x y z : ℝ} (hδ : 0 ≤ δ) (hy : 0 ≤ y) (hxy : y ≤ x) (h : 16*(δ*x) ≤ y)
    (hz : z^2 ≤ 4*δ*x*y) : (x+y)/5 ≤ x-δ*(x-y)-|z| ∧ 2*y/5 ≤ y+δ*(x-y)-|z| := by
  have h1 : |z| ≤ y/2 := by
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    have := mul_le_mul_of_nonneg_right h hy
    linarith
  have h2 : 0 ≤ δ*(x-y) := mul_nonneg hδ (by linarith)
  have h3 : 0 ≤ δ*y := mul_nonneg hδ hy
  constructor <;> linarith

end KacRelaxation.Create
