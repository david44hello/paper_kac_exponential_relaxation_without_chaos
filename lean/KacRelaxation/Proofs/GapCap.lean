-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.GapWalk

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology InnerProductGeometry
open scoped ENNReal

namespace KacRelaxation.Shell

variable {n : ℕ} {γ a m ε : ℝ} {b : Kernel} {u : Gas n → ℝ}

/-- A continuous even kernel controls the variance on the sphere of directions. -/
def SphereGap (b : Kernel) : Prop := ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ g : V → ℝ, Measurable g →
  ∫⁻ p, ∫⁻ q, ENNReal.ofReal ((g p-g q)^2) ∂angular ∂angular ≤
    C*∫⁻ p, ∫⁻ q, ENNReal.ofReal (b (angle p q))*ENNReal.ofReal ((g p-g q)^2) ∂angular ∂angular

lemma change_apart {e : Label n} (x : Gas n) {s : V} (hs : ‖s‖ = 1) :
    changePair (e 0) (e 1) x s ∈ apart ε e ↔ x ∈ apart ε e := by
  have he : e 0 ≠ e 1 := e.injective.ne Fin.zero_ne_one
  have h : changePair (e 0) (e 1) x s (e 0)-changePair (e 0) (e 1) x s (e 1) = ‖x (e 0)-x (e 1)‖ • s := by
    simp only [changePair,Function.update_of_ne he,Function.update_self,pair_relative]
  change ε ≤ ‖_‖ ↔ ε ≤ ‖_‖
  rw [h,norm_smul,norm_norm,hs,mul_one]

lemma change_angle {e : Label n} (x : Gas n) (hx : 0 < ‖x (e 0)-x (e 1)‖) (s t : V) :
    angle (changePair (e 0) (e 1) x s (e 0)-changePair (e 0) (e 1) x s (e 1)) t = angle s t := by
  have he : e 0 ≠ e 1 := e.injective.ne Fin.zero_ne_one
  have h : changePair (e 0) (e 1) x s (e 0)-changePair (e 0) (e 1) x s (e 1) = ‖x (e 0)-x (e 1)‖ • s := by
    simp only [changePair,Function.update_of_ne he,Function.update_self,pair_relative]
  rw [h,angle_smul_left_of_pos _ _ hx]

set_option maxHeartbeats 800000 in
/-- A new uniform direction for a pair that is not too close costs at most a constant times the
collisions with the kernel b. -/
theorem turn_flow (h : CollisionGeometry) (hb : Angular b) (hs : SphereGap b) (hγ : 0 ≤ γ) (hε : 0 < ε) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (e : Label n) (u : Gas n → ℝ), Measurable u →
      turnCost ε e u ≤ C*flow γ b (e 0) (e 1) (gapSq u) := by
  have _ := angle_probability
  obtain ⟨C,hC,hs⟩ := hs
  refine ⟨C*ENNReal.ofReal (ε^γ)⁻¹,ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top,fun e u hu => ?_⟩
  have he : e 0 ≠ e 1 := e.injective.ne Fin.zero_ne_one
  have hc := gas_change_meas (e 0) (e 1)
  have hp : Measurable fun q : Gas n × V => gapSq u q.1 (changePair (e 0) (e 1) q.1 q.2) :=
    (gapSq_meas hu).comp (measurable_fst.prodMk hc)
  have d1 : Measurable fun q : Gas n × V => q.1 (e 0)-q.1 (e 1) := by fun_prop
  have d2 := angle_meas.comp (d1.prodMk measurable_snd)
  have ha : Measurable fun q : Gas n × V => ENNReal.ofReal (b (angle (q.1 (e 0)-q.1 (e 1)) q.2)) :=
    (hb.1.comp d2).ennreal_ofReal
  have m1 : Measurable ((apart ε e).indicator fun x => ∫⁻ s, gapSq u x (changePair (e 0) (e 1) x s) ∂angular) :=
    (hp.lintegral_prod_right' (ν:=angular)).indicator (apart_meas ε e)
  have m2 : Measurable ((apart ε e).indicator fun x => ∫⁻ s, ENNReal.ofReal (b (angle (x (e 0)-x (e 1)) s))*
      gapSq u x (changePair (e 0) (e 1) x s) ∂angular) :=
    ((ha.mul hp).lintegral_prod_right' (ν:=angular)).indicator (apart_meas ε e)
  have h1 : turnCost ε e u ≤ C*∫⁻ x, (apart ε e).indicator (fun x => ∫⁻ s,
      ENNReal.ofReal (b (angle (x (e 0)-x (e 1)) s))*gapSq u x (changePair (e 0) (e 1) x s) ∂angular) x ∂πN n := by
    unfold turnCost
    rw [h.uniform n (e 0) (e 1) he _ m1,h.uniform n (e 0) (e 1) he _ m2,← lintegral_const_mul' _ _ hC]
    refine lintegral_mono fun x => ?_
    by_cases hx : x ∈ apart ε e
    · have hx0 : 0 < ‖x (e 0)-x (e 1)‖ := hε.trans_le hx
      have hg : Measurable fun s => u (changePair (e 0) (e 1) x s) :=
        hu.comp (change_meas (e 0) (e 1) x)
      refine (lintegral_congr_ae ?_).trans_le ((hs _ hg).trans_eq ?_)
      · filter_upwards [angular_unit] with s hs
        rw [indicator_of_mem ((change_apart x hs).mpr hx)]
        refine lintegral_congr fun t => ?_
        rw [change_change he x s t hs]
        rfl
      · congr 1
        refine lintegral_congr_ae ?_
        filter_upwards [angular_unit] with s hs
        rw [indicator_of_mem ((change_apart x hs).mpr hx)]
        refine lintegral_congr fun t => ?_
        rw [change_change he x s t hs,change_angle x hx0]
        rfl
    · refine (lintegral_congr_ae ?_).trans_le (lintegral_zero.trans_le zero_le)
      filter_upwards [angular_unit] with s hs
      rw [indicator_of_notMem fun h => hx ((change_apart x hs).mp h)]
  refine h1.trans ?_
  rw [mul_assoc]
  refine mul_le_mul' le_rfl ?_
  unfold flow
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun x => ?_
  by_cases hx : x ∈ apart ε e
  · rw [indicator_of_mem hx,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun s => ?_
    rw [← mul_assoc]
    refine mul_le_mul' ?_ le_rfl
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hr : ε^γ ≤ ‖x (e 0)-x (e 1)‖^γ := rpow_le_rpow hε.le hx hγ
    have hq : 0 < ε^γ := rpow_pos_of_pos hε _
    have hb0 : 0 ≤ b (angle (x (e 0)-x (e 1)) s) := hb.2 _ ⟨angle_nonneg _ _,angle_le_pi _ _⟩
    unfold rate
    rw [← mul_assoc]
    refine le_mul_of_one_le_left hb0 ?_
    rw [inv_mul_eq_div,one_le_div hq]
    exact hr
  · rw [indicator_of_notMem hx]
    exact zero_le

/-- The collision flows of all ordered pairs make up the jump form. -/
lemma jump_form (hb : Angular b) (hu : Measurable u) :
    (∫⁻ x, ∫⁻ y, ENNReal.ofReal ((u y-u x)^2) ∂jumps n γ b x ∂πN n) =
      ∑ e : Label n, flow γ b (e 0) (e 1) (gapSq u) := by
  have _ := angle_probability
  have hm (e : Label n) : Measurable fun x : Gas n => ∫⁻ s, ENNReal.ofReal (rate γ b (x (e 0)) (x (e 1)) s)*
      gapSq u x (changePair (e 0) (e 1) x s) ∂angular := by
    have hp : Measurable fun q : Gas n × V => gapSq u q.1 (changePair (e 0) (e 1) q.1 q.2) :=
      (gapSq_meas hu).comp (measurable_fst.prodMk (gas_change_meas (e 0) (e 1)))
    exact ((gas_rate_meas (e 0) (e 1) γ hb).ennreal_ofReal.mul hp).lintegral_prod_right' (ν:=angular)
  unfold flow
  rw [← lintegral_finsetSum _ fun e _ => hm e]
  refine lintegral_congr fun x => ?_
  unfold jumps
  rw [lintegral_finsetSum_measure]
  refine Finset.sum_congr rfl fun e _ => ?_
  have hc := change_meas (e 0) (e 1) x
  have hg : Measurable fun y : Gas n => ENNReal.ofReal ((u y-u x)^2) :=
    ((hu.sub_const _).pow_const 2).ennreal_ofReal
  unfold pairJump
  rw [lintegral_map hg hc]
  refine (lintegral_withDensity_eq_lintegral_mul _ (rate_meas (e 0) (e 1) γ hb x) (hg.comp hc)).trans ?_
  refine lintegral_congr fun s => ?_
  change _*ENNReal.ofReal ((u (changePair (e 0) (e 1) x s)-u x)^2) = _*ENNReal.ofReal ((u x-_)^2)
  rw [sub_sq_comm]

end KacRelaxation.Shell
