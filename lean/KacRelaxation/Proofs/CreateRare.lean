-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.CreateMajor
public import KacRelaxation.Proofs.Effective

@[expose] public section
noncomputable section
open Real Set MeasureTheory

namespace KacRelaxation.Create

variable {X Y Λ : ℝ}

/-- Fraction of the relative energy that is exchanged, on the first half of the angles. -/
def part (θ : ℝ) := (1-cos θ)/2

lemma part_deriv (θ : ℝ) : HasDerivAt part (sin θ/2) θ := by
  have := ((hasDerivAt_cos θ).const_sub 1).div_const 2
  rwa [neg_neg] at this

lemma part_cont : Continuous part := by unfold part; fun_prop

lemma part_mono {θ η : ℝ} (h0 : 0 ≤ θ) (h : θ ≤ η) (h1 : η ≤ π) : part θ ≤ part η := by
  have := cos_le_cos_of_nonneg_of_le_pi h0 h1 h
  unfold part
  linarith

lemma part_pos {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ π) : 0 < part θ := by
  have := cos_lt_cos_of_nonneg_of_le_pi le_rfl h1 h0
  rw [cos_zero] at this
  unfold part
  linarith

lemma part_half {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ π/2) : part θ ≤ 1/2 ∧ fraction θ = part θ := by
  have : 0 ≤ cos θ := cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [pi_pos]) h1
  unfold fraction part
  rw [abs_of_nonneg this]
  exact ⟨by linarith,rfl⟩

/-- Remaining energy of the partner in units of the slope. -/
def rest (X Y δ : ℝ) := √(δ*X) - √((1-δ)*Y)

lemma rest_cont (X Y : ℝ) : Continuous (rest X Y) := by unfold rest; fun_prop

/-- An almost complete exchange needs an angle in a short interval. -/
lemma rare_initial (hX : 0 < X) (hY : 0 < Y) (hΛ : 0 < Λ) (hΛ2 : Λ ≤ π/2) :
    (∫ θ in (0:ℝ)..Λ, exp (-(rest X Y (part θ))^2) * sin θ) ≤ 4*π*√(part Λ/X) := by
  let C := 4*√(part Λ/X)
  let φ := fun θ => rest X Y (part θ)
  let φ' := fun θ => sin θ/2*X/(2*√(part θ*X)) - -(sin θ/2)*Y/(2*√((1-part θ)*Y))
  have hC : 0 ≤ C := by unfold C; positivity
  have hφc : Continuous φ := (rest_cont X Y).comp part_cont
  have hd (θ : ℝ) (hθ : θ ∈ Ioo 0 Λ) : HasDerivAt φ (φ' θ) θ := by
    have h1 := part_pos hθ.1 (by linarith [hθ.2,pi_pos])
    have h2 := (part_half hθ.1.le (hθ.2.le.trans hΛ2)).1
    exact (((part_deriv θ).mul_const X).sqrt (mul_pos h1 hX).ne').sub
      ((((part_deriv θ).const_sub 1).mul_const Y).sqrt (mul_pos (by linarith) hY).ne')
  have hle := intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le (a:=0) (b:=Λ)
    (g:=fun θ => C*arctan (φ θ)) (g':=fun θ => C*(1/(1+φ θ^2)*φ' θ))
    (φ:=fun θ => exp (-(φ θ)^2) * sin θ) hΛ.le
    (continuous_const.mul (continuous_arctan.comp hφc)).continuousOn
    (fun θ hθ => ((hd θ hθ).arctan.const_mul C).hasDerivWithinAt)
    (Continuous.integrableOn_Icc (by fun_prop)) ?_
  · refine hle.trans ?_
    have h1 := (arctan_lt_pi_div_two (φ Λ)).le
    have h2 := (neg_pi_div_two_lt_arctan (φ 0)).le
    have := mul_le_mul_of_nonneg_left (show arctan (φ Λ) - arctan (φ 0) ≤ π by linarith) hC
    unfold C at this ⊢
    linarith only [this]
  · intro θ hθ
    have hs : 0 ≤ sin θ := sin_nonneg_of_nonneg_of_le_pi hθ.1.le (by linarith [hθ.2,pi_pos])
    have h1 := part_pos hθ.1 (by linarith [hθ.2,pi_pos])
    have h2 := (part_half hθ.1.le (hθ.2.le.trans hΛ2)).1
    have h3 := part_mono hθ.1.le hθ.2.le (by linarith [pi_pos])
    have he : exp (-(φ θ)^2) ≤ 1/(1+φ θ^2) := by
      rw [exp_neg,one_div]
      exact inv_anti₀ (by positivity) (by linarith [add_one_le_exp (φ θ^2)])
    have hh : sin θ ≤ C*φ' θ := by
      have a1 : sin θ ≤ C*(sin θ/2*X/(2*√(part θ*X))) := by
        have b0 : 0 < √(part θ) := sqrt_pos.mpr h1
        have b1 : 0 < √X := sqrt_pos.mpr hX
        have b2 : √X*√X = X := mul_self_sqrt hX.le
        have b3 : √(part θ) ≤ √(part Λ) := sqrt_le_sqrt h3
        have : C*(sin θ/2*X/(2*√(part θ*X))) = sin θ*(√(part Λ)/√(part θ)) := by
          unfold C
          rw [sqrt_mul h1.le,sqrt_div (h1.le.trans h3)]
          field_simp
          linear_combination (-(4*√(part Λ)*sin θ))*b2
        rw [this]
        exact le_mul_of_one_le_right hs ((one_le_div b0).mpr b3)
      have a2 : 0 ≤ C*(sin θ/2*Y/(2*√((1-part θ)*Y))) := by positivity
      have a3 : C*φ' θ = C*(sin θ/2*X/(2*√(part θ*X))) + C*(sin θ/2*Y/(2*√((1-part θ)*Y))) := by
        unfold φ'; ring
      rw [a3]
      linarith
    calc exp (-(φ θ)^2) * sin θ ≤ 1/(1+φ θ^2)*(C*φ' θ) :=
          mul_le_mul he hh hs (by positivity)
      _ = _ := by ring

lemma common_initial (hΛ : 0 < Λ) (hΛ2 : Λ ≤ π/2) (h : 1 ≤ part Λ*X) :
    part Λ ≤ ∫ θ in (0:ℝ)..Λ, min 1 (part θ*X) * sin θ := by
  have hp := part_pos hΛ (by linarith [pi_pos])
  have hd (θ : ℝ) : HasDerivAt (fun θ => part θ^2/part Λ) (part θ/part Λ*sin θ) θ := by
    convert ((part_deriv θ).pow 2).div_const (part Λ) using 1
    norm_num
    ring
  have hc : Continuous (fun θ => part θ/part Λ*sin θ) := by unfold part; fun_prop
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=Λ) (fun θ _ => hd θ)
    (hc.intervalIntegrable _ _)
  have h2 : part 0 = 0 := by unfold part; simp
  have h3 : part Λ^2/part Λ - part 0^2/part Λ = part Λ := by rw [h2]; field_simp; ring
  rw [h3] at h1
  rw [← h1]
  refine intervalIntegral.integral_mono_on hΛ.le (hc.intervalIntegrable _ _)
    (Continuous.intervalIntegrable (by unfold part; fun_prop) _ _) fun θ hθ => ?_
  have hθ0 : 0 ≤ part θ := by
    have := cos_le_one θ
    unfold part; linarith
  have h4 := part_mono hθ.1 hθ.2 (by linarith [pi_pos])
  refine mul_le_mul_of_nonneg_right (le_min ((div_le_one hp).mpr h4) ?_)
    (sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2,pi_pos]))
  rw [div_le_iff₀ hp]
  have := mul_le_mul_of_nonneg_left h hθ0
  linarith

end KacRelaxation.Create
