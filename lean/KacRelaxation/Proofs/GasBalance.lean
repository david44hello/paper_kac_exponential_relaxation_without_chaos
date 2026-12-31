-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.CollisionLaw
public import KacRelaxation.Proofs.Refresh
public import KacRelaxation.Proofs.Pair
public import KacRelaxation.Proofs.GasReference

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation

open InnerProductGeometry ProbabilityTheory
variable {n : ℕ} {i j : Idx n} {b : Kernel} {γ : ℝ}

theorem angular_unit : ∀ᵐ u ∂angular, ‖u‖ = 1 := by
  let _ := normalV_null
  have hm : MeasurableSet {u : V | ‖u‖ = 1} :=
    measurableSet_eq_fun measurable_id.norm measurable_const
  rw [angular, ae_map_iff (by fun_prop) hm]
  have hn : ∀ᵐ u ∂stdGaussian V, u ≠ 0 := by rw [ae_iff]; simp
  filter_upwards [hn] with u hu
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]

theorem pair_relative (v w u : V) :
    post v w u - post v w (-u) = ‖v-w‖ • u := by
  unfold post
  module

theorem gas_change_meas (i j : Idx n) :
    Measurable (fun z : Gas n × V => changePair i j z.1 z.2) := by
  apply measurable_pi_lambda
  intro k
  by_cases hj : k = j
  · subst k
    simp only [changePair, Function.update_self, post]
    fun_prop
  by_cases hi : k = i
  · subst k
    simp only [changePair, Function.update_of_ne hj, Function.update_self, post]
    fun_prop
  simp only [changePair, Function.update_of_ne hj, Function.update_of_ne hi]
  exact (measurable_pi_apply _).comp measurable_fst

theorem angle_meas : Measurable (fun p : V × V => angle p.1 p.2) := by
  unfold angle
  apply Real.continuous_arccos.measurable.comp
  exact (continuous_fst.inner continuous_snd).measurable.div
    (measurable_fst.norm.mul measurable_snd.norm)

theorem gas_rate_meas (i j : Idx n) (γ : ℝ) (hb : Angular b) :
    Measurable (fun z : Gas n × V => rate γ b (z.1 i) (z.1 j) z.2) := by
  have hd : Measurable (fun z : Gas n × V => z.1 i - z.1 j) := by fun_prop
  have ha : Measurable (fun z : Gas n × V => angle (z.1 i - z.1 j) z.2) := by
    unfold angle
    exact Real.continuous_arccos.measurable.comp
      ((hd.inner measurable_snd).div (hd.norm.mul measurable_snd.norm))
  unfold rate
  exact (hd.norm.pow_const γ).mul (hb.1.comp ha)

theorem change_change (hij : i ≠ j) (v : Gas n) (u w : V) (hu : ‖u‖ = 1) :
    changePair i j (changePair i j v u) w = changePair i j v w := by
  have he (z : V) : post (post (v i) (v j) u) (post (v i) (v j) (-u)) z =
      post (v i) (v j) z := by
    rw [post]
    rw [post_momentum, pair_relative, norm_smul, Real.norm_eq_abs, abs_norm, hu, mul_one]
    rfl
  funext k
  by_cases h : k = j
  · subst k
    simp only [changePair, Function.update_self, Function.update_of_ne hij, he]
  by_cases h' : k = i
  · subst k
    simp only [changePair, Function.update_of_ne hij, Function.update_self, he]
  simp only [changePair, Function.update_of_ne h, Function.update_of_ne h']

theorem rate_exchange (hij : i ≠ j) (v : Gas n) (u w : V) (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) :
    rate γ b (changePair i j v u i) (changePair i j v u j) w =
    rate γ b (changePair i j v w i) (changePair i j v w j) u := by
  simp only [rate, changePair, Function.update_of_ne hij, Function.update_self, pair_relative,
    norm_smul, Real.norm_eq_abs, abs_norm, hu, hw, mul_one]
  rcases (norm_nonneg (v i - v j)).eq_or_lt with he|he
  · simp [← he, angle]
  · rw [angle_smul_left_of_pos _ _ he, angle_smul_left_of_pos _ _ he, angle_comm]

theorem gas_balance (h : CollisionGeometry) : Balance := by
  let _ := angle_probability
  intro n i j hij γ b hb g hg
  let W := fun (v : Gas n) (u : V) => ENNReal.ofReal (rate γ b (v i) (v j) u)
  refine refresh_swap (T := changePair i j) (W := W) (μ := πN n) (ν := angular)
    (gas_change_meas i j) (gas_rate_meas i j γ hb).ennreal_ofReal
    (h.uniform n i j hij) ?_ g hg
  intro x
  filter_upwards [angular_unit] with u hu
  filter_upwards [angular_unit] with w hw
  exact ⟨change_change hij x u w hu, change_change hij x w u hw,
    congrArg ENNReal.ofReal (rate_exchange hij x u w hu hw)⟩

end KacRelaxation
