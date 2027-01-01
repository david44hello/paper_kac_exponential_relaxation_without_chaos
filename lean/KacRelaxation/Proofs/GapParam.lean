-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.GapRank
public import KacRelaxation.Proofs.GapWalk
public import KacRelaxation.Proofs.AxisAngle

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ENNReal

namespace KacRelaxation.Shell

variable {n : ℕ} {ε : ℝ}

/-- Half of the skew map of a rotation vector. -/
def halfTurn (J : V ≃ₗ[ℝ] LinearMap.range skewMap) (w : V) : Op := (1/2:ℝ) • (J w : Op)

lemma skew_value (A : Op) : skewMap A = A-star A := rfl

lemma skew_star (A : Op) : star (A-star A) = -(A-star A) := by
  have h : A - star A ∈ skewAdjoint Op := by
    rw [skewAdjoint.mem_iff,star_sub,star_star,neg_sub]
  exact skewAdjoint.mem_iff.mp h

lemma half_skew (J : V ≃ₗ[ℝ] LinearMap.range skewMap) (w : V) :
    halfTurn J w-star (halfTurn J w) = (J w : Op) := by
  obtain ⟨A,hA⟩ := (J w).2
  have hs : star (J w : Op) = -(J w : Op) := by
    rw [← hA]
    exact skew_star A
  unfold halfTurn
  rw [star_smul,star_trivial,hs,smul_neg,sub_neg_eq_add,← two_smul ℝ,smul_smul]
  norm_num

lemma half_angle (J : V ≃ₗ[ℝ] LinearMap.range skewMap) (w : V) :
    angleOp (halfTurn J w) = NormedSpace.exp (J w : Op) := by
  rw [angleOp,half_skew]

lemma half_cont (J : V ≃ₗ[ℝ] LinearMap.range skewMap) : Continuous (halfTurn J) := by
  let T : V →ₗ[ℝ] Op := (LinearMap.range skewMap).subtype.comp J.toLinearMap
  have h : Continuous T := T.continuous_of_finiteDimensional
  exact h.const_smul (1/2:ℝ)

lemma half_zero (J : V ≃ₗ[ℝ] LinearMap.range skewMap) : halfTurn J 0 = 0 := by
  have h : ((J 0 : LinearMap.range skewMap) : Op) = 0 := by rw [map_zero]; rfl
  unfold halfTurn
  rw [h]
  exact smul_zero (A:=Op) (1/2:ℝ)

lemma sinc_half {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : 1/2 ≤ sinc t := by
  rcases h0.eq_or_lt with h | h
  · rw [← h,sinc_zero]; norm_num
  · rw [sinc_of_ne_zero h.ne',le_div_iff₀ h]
    have h2 := sin_gt_sub_cube h
    nlinarith [mul_pos h h,mul_le_mul_of_nonneg_left h1 h.le,mul_nonneg h.le (mul_nonneg h.le (sub_nonneg.mpr h1))]

/-- Near zero the density of a uniform rotation in rotation-vector coordinates is bounded below. -/
lemma axis_lower : ∃ κ : ℝ≥0∞, κ ≠ 0 ∧ κ ≠ ∞ ∧ ∀ ρ : ℝ, ρ ≤ 1 → ∀ g : V → ℝ≥0∞, Measurable g →
    κ*∫⁻ v in ball (0:V) ρ, g v ≤ ∫⁻ v, g v ∂axisMeasure := by
  have hc : 0 < (1/2:ℝ)^2/(8*π^2) := by positivity
  refine ⟨ENNReal.ofReal ((1/2:ℝ)^2/(8*π^2)),(ENNReal.ofReal_pos.mpr hc).ne',ENNReal.ofReal_ne_top,
    fun ρ hρ g hg => ?_⟩
  have hd : Measurable fun v : V => ENNReal.ofReal ((sinc (‖v‖/2))^2/(8*π^2)) := by
    have : Continuous fun v : V => (sinc (‖v‖/2))^2/(8*π^2) :=
      ((continuous_sinc.comp (continuous_norm.div_const 2)).pow 2).div_const _
    exact this.measurable.ennreal_ofReal
  rw [axisMeasure,lintegral_withDensity_eq_lintegral_mul _ hd hg,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hsub : ball (0:V) ρ ⊆ closedBall 0 π := ball_subset_closedBall.trans
    (closedBall_subset_closedBall (by linarith [pi_gt_three]))
  refine le_trans (setLIntegral_mono' measurableSet_ball fun v hv => ?_) (lintegral_mono_set hsub)
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
  rw [mem_ball_zero_iff] at hv
  have h1 := sinc_half (t:=‖v‖/2) (by positivity) (by linarith)
  gcongr

lemma walk_anti {ε ε' : ℝ} (h : ε ≤ ε') (w : List (Label n)) (g : Gas n → ℝ≥0∞) (x : Gas n) :
    walk ε' w g x ≤ walk ε w g x := by
  induction w generalizing x with
  | nil => exact le_rfl
  | cons e w ih =>
    by_cases hx : x ∈ apart ε' e
    · have hx' : x ∈ apart ε e := h.trans hx
      simp only [walk,indicator_of_mem hx,indicator_of_mem hx']
      exact lintegral_mono fun s => ih _
    · simp only [walk,indicator_of_notMem hx]
      exact zero_le

lemma end_param_cont (J : V ≃ₗ[ℝ] LinearMap.range skewMap) (w : List (Label n)) (B : Fin w.length → Frame) :
    Continuous fun q : Gas n × (Fin w.length → V) => endpoint w B (fun i => halfTurn J (q.2 i)) q.1 := by
  have h1 : Continuous fun q : Gas n × (Fin w.length → Op) => endpoint w B q.2 q.1 :=
    continuous_iff_continuousAt.mpr fun p => (endpoint_analytic w B p).continuousAt
  have h2 : Continuous fun q : Gas n × (Fin w.length → V) => (q.1,fun i => halfTurn J (q.2 i)) :=
    continuous_fst.prodMk (continuous_pi fun i => (half_cont J).comp ((continuous_apply i).comp continuous_snd))
  exact h1.comp h2

/-- The walk is bounded below by the integral over small rotation vectors along a path without equal pairs. -/
theorem walk_param {J : V ≃ₗ[ℝ] LinearMap.range skewMap} (hJ : ∀ v : V, ∀ g : V → ℝ≥0∞, Measurable g →
      (∫⁻ w, g (NormedSpace.exp (J w : Op) v) ∂axisMeasure) = ∫⁻ u, g (‖v‖ • u) ∂angular)
    {κ : ℝ≥0∞} (hκ : κ ≠ ∞) (hax : ∀ ρ : ℝ, ρ ≤ 1 → ∀ g : V → ℝ≥0∞, Measurable g →
      κ*∫⁻ v in ball (0:V) ρ, g v ≤ ∫⁻ v, g v ∂axisMeasure)
    (w : List (Label n)) (B : Fin w.length → Frame) (x : Gas n) (hw : Clear w B x) :
    ∃ ε > 0, ∃ ρ > 0, ∃ U ∈ 𝓝 x, ∀ y ∈ U, ∀ h : Gas n → ℝ≥0∞, Measurable h → ∀ r, 0 < r → r ≤ ρ →
      κ^w.length*∫⁻ C in ball (0 : Fin w.length → V) r, h (endpoint w B (fun i => halfTurn J (C i)) y) ≤
        walk ε w h y := by
  induction w generalizing x with
  | nil =>
    refine ⟨1,one_pos,1,one_pos,univ,univ_mem,fun y _ h _ r _ _ => ?_⟩
    simp only [List.length_nil,pow_zero,one_mul]
    change ∫⁻ _C in ball (0 : Fin 0 → V) r, h y ≤ h y
    rw [setLIntegral_const]
    refine mul_le_of_le_one_right zero_le ((measure_mono (subset_univ _)).trans ?_)
    have h0 : (volume : Measure (Fin 0 → V)) = Measure.dirac isEmptyElim := by rw [volume_pi,Measure.pi_of_empty]
    rw [h0,Measure.dirac_apply_of_mem (mem_univ _)]
  | cons e w ih =>
    obtain ⟨hd,hw⟩ := hw
    obtain ⟨ε₁,hε₁,ρ₁,hρ₁,U₁,hU₁,h₁⟩ := ih (fun i => B i.succ) _ hw
    have hn : 0 < ‖deltaMap e x‖ := norm_pos_iff.mpr hd
    let G : Gas n × V → Gas n := fun q => edgeChart e (B 0) (halfTurn J q.2) q.1
    have hG : Continuous G := by
      have h1 := end_param_cont J [e] (fun _ => B 0)
      have h2 : Continuous fun q : Gas n × V => (q.1,(fun _ => q.2 : Fin 1 → V)) := by fun_prop
      exact h1.comp h2
    have hG0 : G (x,0) = edgeChart e (B 0) 0 x := by change edgeChart e (B 0) (halfTurn J 0) x = _; rw [half_zero]
    have hpre : G ⁻¹' U₁ ∈ 𝓝 (x,(0:V)) := hG.continuousAt.preimage_mem_nhds (by rw [hG0]; exact hU₁)
    obtain ⟨U₂,hU₂,W₂,hW₂,hsub⟩ := mem_nhds_prod_iff.mp hpre
    obtain ⟨ρ₂,hρ₂,hball⟩ := Metric.mem_nhds_iff.mp hW₂
    have hU₃ : {y : Gas n | ‖deltaMap e x‖/2 < ‖deltaMap e y‖} ∈ 𝓝 x :=
      (isOpen_lt continuous_const (deltaMap e).continuous.norm).mem_nhds (by
        change _ < _; linarith)
    refine ⟨min ε₁ (‖deltaMap e x‖/2),lt_min hε₁ (by positivity),min 1 (min ρ₁ ρ₂),
      lt_min one_pos (lt_min hρ₁ hρ₂),U₂ ∩ {y : Gas n | ‖deltaMap e x‖/2 < ‖deltaMap e y‖},inter_mem hU₂ hU₃,fun y hy h hh r hr0 hr => ?_⟩
    set ε := min ε₁ (‖deltaMap e x‖/2)
    have hr1 : r ≤ 1 := hr.trans (min_le_left _ _)
    have hr2 : r ≤ ρ₁ := hr.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hr3 : r ≤ ρ₂ := hr.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hyA : y ∈ apart ε e := by
      have h1 : ‖deltaMap e x‖/2 < ‖deltaMap e y‖ := hy.2
      change ε ≤ ‖deltaMap e y‖
      exact (min_le_right _ _).trans h1.le
    have hwm : Measurable (walk ε w h) :=
      (walk_meas ε w (G:=fun _ => h) (hh.comp measurable_snd)).comp (measurable_const (a:=y) |>.prodMk measurable_id)
    let F : (Fin (w.length+1) → V) → ℝ≥0∞ := fun C => h (endpoint (e::w) B (fun i => halfTurn J (C i)) y)
    have hF : Measurable F := hh.comp ((end_param_cont J (e::w) B).measurable.comp
      (measurable_const.prodMk measurable_id))
    have hmp := (volume_preserving_piFinSuccAbove (fun _ : Fin (w.length+1) => V) 0).symm
    have e0 (a : V) (C : Fin w.length → V) :
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (w.length+1) => V) 0).symm (a,C) = Fin.cons a C :=
      Fin.insertNth_zero' a C
    have hfac (a : V) (C : Fin w.length → V) :
        F ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (w.length+1) => V) 0).symm (a,C)) =
          h (endpoint w (fun i => B i.succ) (fun i => halfTurn J (C i)) (G (y,a))) := by
      rw [e0]
      rfl
    have hset : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (w.length+1) => V) 0).symm ⁻¹'
        (ball (0 : Fin (w.length+1) → V) r) = ball (0:V) r ×ˢ ball (0 : Fin w.length → V) r := by
      ext ⟨a,C⟩
      rw [mem_preimage,e0,Set.mem_prod,mem_ball_zero_iff,mem_ball_zero_iff,mem_ball_zero_iff,
        pi_norm_lt_iff hr0,pi_norm_lt_iff hr0,Fin.forall_fin_succ]
      rfl
    have hFm : Measurable fun q : V × (Fin w.length → V) =>
        F ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (w.length+1) => V) 0).symm q) := hF.comp hmp.measurable
    have hint : ∫⁻ C in ball (0 : Fin (w.length+1) → V) r, F C =
        ∫⁻ a in ball (0:V) r, ∫⁻ C in ball (0 : Fin w.length → V) r,
          h (endpoint w (fun i => B i.succ) (fun i => halfTurn J (C i)) (G (y,a))) := by
      rw [← hmp.setLIntegral_comp_preimage measurableSet_ball hF,hset,Measure.volume_eq_prod,
        ← Measure.prod_restrict,lintegral_prod _ hFm.aemeasurable]
      exact lintegral_congr fun a => lintegral_congr fun C => hfac a C
    change κ^(w.length+1)*∫⁻ C in ball (0 : Fin (w.length+1) → V) r, F C ≤ _
    rw [hint]
    simp only [walk,indicator_of_mem hyA]
    have hstep := hJ (B 0 (deltaMap e y)) (fun v => walk ε w h (replaceDelta e y v)) (hwm.comp (replace_meas e y))
    simp only [LinearIsometryEquiv.norm_map,replace_eq] at hstep
    rw [← hstep]
    have hgm : Measurable fun a : V => walk ε w h (replaceDelta e y (NormedSpace.exp (J a : Op) (B 0 (deltaMap e y)))) := by
      have h1 : Measurable fun a : V => G (y,a) := hG.measurable.comp (measurable_const.prodMk measurable_id)
      have h2 : (fun a : V => walk ε w h (replaceDelta e y (NormedSpace.exp (J a : Op) (B 0 (deltaMap e y))))) =
          fun a => walk ε w h (G (y,a)) := by
        funext a
        change _ = walk ε w h (edgeChart e (B 0) (halfTurn J a) y)
        rw [edgeChart,half_angle]
        rfl
      rw [h2]
      exact hwm.comp h1
    refine le_trans ?_ (hax r hr1 _ hgm)
    rw [pow_succ',mul_assoc]
    refine mul_le_mul' le_rfl ?_
    rw [← lintegral_const_mul' _ _ (ENNReal.pow_ne_top hκ)]
    refine setLIntegral_mono' measurableSet_ball fun a ha => ?_
    have hmem : G (y,a) ∈ U₁ := hsub ⟨hy.1,hball (ball_subset_ball hr3 ha)⟩
    have hle : ε ≤ ε₁ := min_le_left _ _
    have h5 : walk ε w h (G (y,a)) = walk ε w h (replaceDelta e y (NormedSpace.exp (J a : Op) (B 0 (deltaMap e y)))) := by
      change walk ε w h (edgeChart e (B 0) (halfTurn J a) y) = _
      rw [edgeChart,half_angle]
      rfl
    exact (h₁ _ hmem h hh r hr0 hr2).trans ((walk_anti hle w h _).trans h5.le)

end KacRelaxation.Shell
