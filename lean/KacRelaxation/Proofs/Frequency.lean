-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.CollisionLaw
public import KacRelaxation.Proofs.Pair

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation

open InnerProductGeometry
variable {γ : ℝ} {b : Kernel} {n : ℕ}

theorem rate_nonneg (hb : Angular b) (γ : ℝ) (v w u : V) : 0 ≤ rate γ b v w u :=
  mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
    (hb.2 _ ⟨angle_nonneg _ _, angle_le_pi _ _⟩)

theorem angular_integral (h : CollisionGeometry) (hb : Angular b) (hfin : angularMass b < ∞)
    (a : V) :
    (∫⁻ u, ENNReal.ofReal (b (angle a u)) ∂angular) ≤
      ENNReal.ofReal (1 + |b (π / 2)| + (angularMass b).toReal) := by
  let _ := angle_probability
  by_cases ha : a = 0
  · subst a
    simp only [angle_zero_left, lintegral_const, measure_univ, mul_one]
    have hz : 0 ≤ (angularMass b).toReal := ENNReal.toReal_nonneg
    exact ENNReal.ofReal_le_ofReal (by linarith [le_abs_self (b (π/2))])
  rw [h.polar a ha b hb]
  calc
    _ ≤ angularMass b / 1 := ENNReal.div_le_div_left (by norm_num) _
    _ = ENNReal.ofReal (angularMass b).toReal := by rw [div_one, ENNReal.ofReal_toReal hfin.ne]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left (by positivity))

theorem relative_rate (hγ : 0 ≤ γ) (v : Gas n) (hv : energy v = 3 * Count n)
    (i j : Idx n) : ‖v i - v j‖ ^ γ ≤ 12 ^ (γ/2) * Count n ^ (γ/2) := by
  have h (k : Idx n) : ‖v k‖ ^ 2 ≤ 3 * Count n := by
    rw [← hv]
    exact Finset.single_le_sum (f := fun l => ‖v l‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ _)
  have hi : ‖v i - v j‖ ^ 2 ≤ 12 * Count n := by
    have hsum := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (v i) (v j)) 2
    nlinarith [h i, h j, sq_nonneg (‖v i‖ - ‖v j‖)]
  have hn : 0 ≤ Count n := by unfold Count; positivity
  have hp := Real.rpow_le_rpow (sq_nonneg _) hi (by positivity : 0 ≤ γ/2)
  rw [Real.mul_rpow (by norm_num) hn, ← Real.rpow_two, ← Real.rpow_mul (norm_nonneg _),
    show (2:ℝ) * (γ/2) = γ by ring] at hp
  exact hp

theorem frequency_bound (h : CollisionGeometry) (hγ : 0 ≤ γ) (hb : Angular b)
    (hfin : angularMass b < ∞) : FrequencyBound γ b := by
  let M := 1 + |b (π / 2)| + (angularMass b).toReal
  have hm : 0 < M := by unfold M; positivity
  refine ⟨12 ^ (γ/2) * M, by positivity, ?_⟩
  intro n i j v hv
  have hθ (u : V) : 0 ≤ b (angle (v i - v j) u) :=
    hb.2 _ ⟨angle_nonneg _ _, angle_le_pi _ _⟩
  have hn : 0 ≤ Count n := by unfold Count; positivity
  have hq : Measurable (fun u => ENNReal.ofReal (b (angle (v i - v j) u))) := by
    apply Measurable.ennreal_ofReal
    apply hb.1.comp
    unfold angle
    apply Real.continuous_arccos.measurable.comp
    exact (continuous_const.inner continuous_id).measurable.div
      (measurable_const.mul measurable_id.norm)
  simp only [rate, ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) γ)]
  rw [lintegral_const_mul _ hq, mul_right_comm, ENNReal.ofReal_mul (by positivity)]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal (relative_rate hγ v hv i j))
    (angular_integral h hb hfin _)

end KacRelaxation
