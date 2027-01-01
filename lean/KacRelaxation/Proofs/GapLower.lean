-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.GapParam
public import KacRelaxation.Proofs.OpenLower
public import KacRelaxation.Proofs.GapChart

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ENNReal

namespace KacRelaxation.Shell

variable {n : ℕ}

set_option synthInstance.maxHeartbeats 140000
set_option maxHeartbeats 800000

/-- The end of a path depends on its small turns only through the rotations. -/
lemma endpoint_angle (w : List (Label n)) (B : Fin w.length → Frame) (A A' : Fin w.length → Op)
    (h : ∀ i, angleOp (A i) = angleOp (A' i)) (x : Gas n) : endpoint w B A x = endpoint w B A' x := by
  induction w generalizing x with
  | nil => rfl
  | cons e w ih =>
    simp only [endpoint]
    have h0 : edgeChart e (B 0) (A 0) x = edgeChart e (B 0) (A' 0) x := by
      unfold edgeChart; rw [h 0]
    rw [h0]
    exact ih _ _ _ (fun i => h i.succ) _

/-- The half skew map as a continuous linear map. -/
def halfLinear (J : V ≃ₗ[ℝ] LinearMap.range skewMap) : V →L[ℝ] Op :=
  LinearMap.toContinuousLinearMap ((1/2:ℝ) • ((LinearMap.range skewMap).subtype.comp J.toLinearMap))

lemma half_linear (J : V ≃ₗ[ℝ] LinearMap.range skewMap) (v : V) : halfLinear J v = halfTurn J v := rfl

/-- Each small turn has a rotation vector. -/
lemma turn_param (J : V ≃ₗ[ℝ] LinearMap.range skewMap) (A : Op) : ∃ v : V, ∀ t : ℝ,
    angleOp (halfTurn J (t • v)) = angleOp (t • A) := by
  refine ⟨J.symm ⟨skewMap A,LinearMap.mem_range_self _ _⟩,fun t => ?_⟩
  rw [half_angle,map_smul,LinearEquiv.apply_symm_apply]
  change NormedSpace.exp (t • (A-star A)) = NormedSpace.exp (t • A-star (t • A))
  rw [star_smul,star_trivial t,smul_sub]

/-- Parameters: rotation vectors, a change of the scale and a common shift. -/
abbrev Params (k : ℕ) := (Fin k → V) × ℝ × V

/-- The end of the path, scaled and shifted. -/
def spreadEnd (J : V ≃ₗ[ℝ] LinearMap.range skewMap) (w : List (Label n)) (B : Fin w.length → Frame)
    (q : Params w.length × Gas n) : Gas n :=
  (1+q.1.2.1) • endpoint w B (fun i => halfTurn J (q.1.1 i)) q.2+fun _ => q.1.2.2

def shiftAll (n : ℕ) : V →L[ℝ] Gas n := ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℝ V

lemma spread_analytic (J : V ≃ₗ[ℝ] LinearMap.range skewMap) (w : List (Label n)) (B : Fin w.length → Frame)
    (p : Params w.length × Gas n) : AnalyticAt ℝ (spreadEnd J w B) p := by
  have h1 : AnalyticAt ℝ (fun q : Params w.length × Gas n => endpoint w B (fun i => halfTurn J (q.1.1 i)) q.2) p := by
    refine analytic_path w B (fun (q : Params w.length × Gas n) i => halfTurn J (q.1.1 i)) Prod.snd (fun i => ?_) analyticAt_snd
    let T : Params w.length × Gas n →L[ℝ] V := (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin w.length => V) i).comp
      ((ContinuousLinearMap.fst ℝ (Fin w.length → V) (ℝ × V)).comp (ContinuousLinearMap.fst ℝ (Params w.length) (Gas n)))
    exact ((halfLinear J).comp T).analyticAt p
  have h2 : AnalyticAt ℝ (fun q : Params w.length × Gas n => 1+q.1.2.1) p := by
    let T : Params w.length × Gas n →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ V).comp
      ((ContinuousLinearMap.snd ℝ (Fin w.length → V) (ℝ × V)).comp (ContinuousLinearMap.fst ℝ (Params w.length) (Gas n)))
    exact analyticAt_const.add (T.analyticAt p)
  have h3 : AnalyticAt ℝ (fun q : Params w.length × Gas n => (fun _ => q.1.2.2 : Gas n)) p := by
    let T : Params w.length × Gas n →L[ℝ] V := (ContinuousLinearMap.snd ℝ ℝ V).comp
      ((ContinuousLinearMap.snd ℝ (Fin w.length → V) (ℝ × V)).comp (ContinuousLinearMap.fst ℝ (Params w.length) (Gas n)))
    exact ((shiftAll n).comp T).analyticAt p
  exact (h2.smul h1).add h3

lemma spread_zero (J : V ≃ₗ[ℝ] LinearMap.range skewMap) (w : List (Label n)) (B : Fin w.length → Frame) (x : Gas n) :
    spreadEnd J w B (0,x) = endpoint w B 0 x := by
  have h : (fun i : Fin w.length => halfTurn J ((0 : Fin w.length → V) i)) = 0 := funext fun i => half_zero J
  change (1+(0:ℝ)) • endpoint w B (fun i => halfTurn J ((0 : Fin w.length → V) i)) x+(fun _ => (0:V)) = _
  rw [h,add_zero,one_smul]
  exact add_zero _

/-- With scale and shift the derivative in the parameters is onto. -/
lemma spread_onto (J : V ≃ₗ[ℝ] LinearMap.range skewMap) {w : List (Label n)} {B : Fin w.length → Frame} {x : Gas n}
    (hx : x ∈ shellSet n) (hr : ∀ z, centeredTangent (endpoint w B 0 x) z →
      ∃ A, HasDerivAt (fun t : ℝ => endpoint w B (t • A) x) z 0) (z : Gas n) :
    ∃ p : Params w.length, fderiv ℝ (spreadEnd J w B) (0,x) (p,0) = z := by
  have hN : 0 < Count n := by unfold Count; positivity
  set y := endpoint w B 0 x with hy
  have hys : y ∈ shellSet n := endpoint_on_shell hx w B 0
  let m : V := (Count n)⁻¹ • ∑ i, z i
  let z₁ : Gas n := fun i => z i-m
  have hz₁ : ∑ i, z₁ i = 0 := by
    unfold z₁
    rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,← Nat.cast_smul_eq_nsmul ℝ]
    unfold m
    rw [smul_inv_smul₀ (by positivity),sub_self]
  let s : ℝ := (∑ i, inner ℝ (y i) (z₁ i))/(3*Count n)
  let z₂ : Gas n := fun i => z₁ i-s • y i
  have hz₂ : centeredTangent y z₂ := by
    constructor
    · unfold z₂
      rw [Finset.sum_sub_distrib,hz₁,← Finset.smul_sum,hys.2,smul_zero,sub_zero]
    · unfold z₂
      simp only [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq]
      rw [Finset.sum_sub_distrib,← Finset.mul_sum]
      have h1 : ∑ i, ‖y i‖^2 = 3*Count n := hys.1
      rw [h1]
      unfold s
      field_simp
      ring
  obtain ⟨A,hA⟩ := hr z₂ hz₂
  choose C hC using fun i => turn_param J (A i)
  refine ⟨(C,s,m),?_⟩
  have h1 : HasDerivAt (fun t : ℝ => endpoint w B (fun i => halfTurn J ((t • C) i)) x) z₂ 0 := by
    refine hA.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    exact endpoint_angle w B _ _ (fun i => hC i t) x
  have h2 : HasDerivAt (fun t : ℝ => 1+t*s) s 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).mul_const s).const_add 1
  have h3 : HasDerivAt (fun t : ℝ => (fun _ => t • m : Gas n)) (fun _ => m) 0 :=
    hasDerivAt_pi.mpr fun _ => by simpa using (hasDerivAt_id (0:ℝ)).smul_const m
  have h4 := (h2.smul h1).add h3
  have hv : (1+(0:ℝ)*s) • z₂+s • endpoint w B (fun i => halfTurn J (((0:ℝ) • C) i)) x+(fun _ => m) = z := by
    have e1 : (fun i => halfTurn J (((0:ℝ) • C) i)) = 0 := funext fun i => by
      rw [Pi.smul_apply,zero_smul]; exact half_zero J
    rw [e1,← hy]
    funext i
    simp only [zero_mul,add_zero,one_smul,Pi.add_apply,Pi.smul_apply]
    unfold z₂ z₁
    abel
  rw [hv] at h4
  have h5 : HasDerivAt (fun t : ℝ => ((t • ((C,s,m) : Params w.length),x) : Params w.length × Gas n)) ((C,s,m),0) 0 := by
    have h6 : HasDerivAt (fun t : ℝ => t • ((C,s,m) : Params w.length)) (C,s,m) 0 := by
      simpa using (hasDerivAt_id (0:ℝ)).smul_const ((C,s,m) : Params w.length)
    exact h6.prodMk (hasDerivAt_const _ _)
  have h7 : HasFDerivAt (spreadEnd J w B) (fderiv ℝ (spreadEnd J w B) (0,x))
      ((fun t : ℝ => ((t • ((C,s,m) : Params w.length),x) : Params w.length × Gas n)) 0) := by
    simp only [zero_smul]
    exact (spread_analytic J w B (0,x)).differentiableAt.hasFDerivAt
  have h8 := h7.comp_hasDerivAt 0 h5
  refine h8.unique (h4.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_))
  rfl

/-- The end of a path with small random turns has a lower density near the end of the path. -/
theorem end_lower (J : V ≃ₗ[ℝ] LinearMap.range skewMap) {w : List (Label n)} {B : Fin w.length → Frame} {x : Gas n}
    (hx : x ∈ shellSet n) (hr : ∀ z, centeredTangent (endpoint w B 0 x) z →
      ∃ A, HasDerivAt (fun t : ℝ => endpoint w B (t • A) x) z 0) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ ∃ U ∈ 𝓝 x, ∃ W ∈ 𝓝 (endpoint w B 0 x), ∀ y ∈ U, y ∈ shellSet n →
      ∀ S : Set (Gas n), MeasurableSet S → c*volume (gasRadial ⁻¹' S ∩ W) ≤
        volume (ball (0 : Fin w.length → V) ρ ∩ {C | endpoint w B (fun i => halfTurn J (C i)) y ∈ S}) := by
  let r := min ρ (1/2)
  have hr0 : 0 < r := lt_min hρ (by norm_num)
  have hm (y : Gas n) : Measurable fun p : Params w.length => spreadEnd J w B (p,y) := by
    have h : Continuous (spreadEnd J w B) :=
      continuous_iff_continuousAt.mpr fun p => (spread_analytic J w B p).continuousAt
    exact (h.comp (continuous_id.prodMk continuous_const)).measurable
  have i1 : (volume : Measure (Gas n)).IsAddHaarMeasure :=
    inferInstanceAs (Measure.pi fun _ : Idx n => (volume : Measure V)).IsAddHaarMeasure
  have i2 : (volume : Measure (Fin w.length → V)).IsAddHaarMeasure :=
    inferInstanceAs (Measure.pi fun _ : Fin w.length => (volume : Measure V)).IsAddHaarMeasure
  have i3 : (volume : Measure (ℝ × V)).IsAddHaarMeasure :=
    inferInstanceAs ((volume : Measure ℝ).prod (volume : Measure V)).IsAddHaarMeasure
  have i4 : (volume : Measure (Params w.length)).IsAddHaarMeasure :=
    inferInstanceAs ((volume : Measure (Fin w.length → V)).prod (volume : Measure (ℝ × V))).IsAddHaarMeasure
  obtain ⟨c,hc,U,hU,W,hW,h⟩ := open_lower (volume : Measure (Params w.length)) (volume : Measure (Gas n))
    (spreadEnd J w B) x (spread_analytic J w B (0,x)).hasStrictFDerivAt hm (spread_onto J hx hr) r hr0
  rw [spread_zero] at hW
  obtain ⟨W₀,hW₀,hWo,hyW⟩ := _root_.mem_nhds_iff.mp hW
  let β : ℝ≥0∞ := volume (ball (0 : ℝ × V) r)
  have hβ0 : β ≠ 0 := (measure_ball_pos volume _ hr0).ne'
  have hβ1 : β ≠ ∞ := measure_ball_lt_top.ne
  refine ⟨ENNReal.ofReal c/β,ENNReal.div_ne_zero.mpr ⟨(ENNReal.ofReal_pos.mpr hc).ne',hβ1⟩,U,hU,W₀,
    hWo.mem_nhds hyW,fun y hy hys S hS => ?_⟩
  have hT : MeasurableSet (gasRadial ⁻¹' S ∩ W₀) := ((Fast.radial_meas n) hS).inter hWo.measurableSet
  have h1 := h y hy _ hT (inter_subset_right.trans hW₀)
  have hsub : ball (0 : Params w.length) r ∩ {p | spreadEnd J w B (p,y) ∈ gasRadial ⁻¹' S ∩ W₀} ⊆
      (ball (0 : Fin w.length → V) ρ ∩ {C | endpoint w B (fun i => halfTurn J (C i)) y ∈ S}) ×ˢ ball (0 : ℝ × V) r := by
    rintro ⟨C,s,p⟩ ⟨hb,hS',_⟩
    rw [mem_ball_zero_iff,Prod.norm_def,max_lt_iff] at hb
    have hs : |s| < 1/2 := by
      have h2 : ‖((s,p) : ℝ × V)‖ < r := hb.2
      rw [Prod.norm_def,max_lt_iff] at h2
      exact h2.1.trans_le (min_le_right _ _)
    refine ⟨⟨?_,?_⟩,?_⟩
    · rw [mem_ball_zero_iff]
      exact hb.1.trans_le (min_le_left _ _)
    · change gasRadial (spreadEnd J w B ((C,s,p),y)) ∈ S at hS'
      have h3 := radial_shift (endpoint_on_shell hys w B (fun i => halfTurn J (C i)))
        (a:=1+s) (by linarith [(abs_lt.mp hs).1]) p
      change gasRadial ((1+s) • endpoint w B (fun i => halfTurn J (C i)) y+fun _ => p) ∈ S at hS'
      rw [h3] at hS'
      exact hS'
    · rw [mem_ball_zero_iff]
      exact hb.2
  have h2 := h1.trans (measure_mono hsub)
  rw [Measure.volume_eq_prod,Measure.prod_prod] at h2
  rw [ENNReal.mul_comm_div,← mul_div_assoc]
  exact (ENNReal.div_le_iff_le_mul (Or.inl hβ0) (Or.inl hβ1)).mpr h2

/-- From each state of the shell the walk reaches some open part of the shell with a positive density,
uniformly near that state. -/
theorem walk_lower (dir : Fast.Direction) (angle : AxisAngleFormula) {x : Gas n} (hx : x ∈ shellSet n) :
    ∃ ε > 0, ∃ w : List (Label n), ∃ y ∈ shellSet n, ∃ c : ℝ≥0∞, c ≠ 0 ∧ ∃ U ∈ 𝓝 x, ∃ W ∈ 𝓝 y,
      ∀ z ∈ U, z ∈ shellSet n → ∀ h : Gas n → ℝ≥0∞, Measurable h → c*∫⁻ v in W, h v ∂πN n ≤ walk ε w h z := by
  obtain ⟨J,hJ⟩ := angle
  obtain ⟨κ,hκ0,hκ1,hax⟩ := axis_lower
  obtain ⟨w,B,hw,hr⟩ := fast_path hx
  obtain ⟨ε,hε,ρ,hρ,U₁,hU₁,h₁⟩ := walk_param hJ hκ1 hax w B x hw
  obtain ⟨c,hc,U₂,hU₂,W₂,hW₂,h₂⟩ := end_lower J hx hr hρ
  obtain ⟨K,hK,W,hW,_,h₃⟩ := shell_chart dir hW₂
  refine ⟨ε,hε,w,_,endpoint_on_shell hx w B 0,κ^w.length*(c/K),?_,U₁ ∩ U₂,inter_mem hU₁ hU₂,W,hW,
    fun z hz hzs h hh => ?_⟩
  · exact mul_ne_zero (pow_ne_zero _ hκ0) (ENNReal.div_ne_zero.mpr ⟨hc,hK⟩)
  · refine le_trans ?_ (h₁ z hz.1 h hh ρ hρ le_rfl)
    rw [mul_assoc]
    refine mul_le_mul' le_rfl ?_
    let F : (Fin w.length → V) → Gas n := fun C => endpoint w B (fun i => halfTurn J (C i)) z
    have hF : Measurable F := (end_param_cont J w B).measurable.comp (measurable_const.prodMk measurable_id)
    have hle : (c/K) • (πN n).restrict W ≤ (volume.restrict (ball 0 ρ)).map F := by
      refine Measure.le_iff.mpr fun S hS => ?_
      rw [Measure.map_apply hF hS,Measure.restrict_apply (hF hS),smul_apply,smul_eq_mul,
        Measure.restrict_apply hS]
      have h4 := h₂ z hz.2 hzs S hS
      rw [inter_comm (F ⁻¹' S)]
      refine le_trans ?_ h4
      refine (mul_le_mul' le_rfl (h₃ S hS)).trans ?_
      rw [← mul_assoc]
      refine mul_le_mul' ?_ le_rfl
      rw [div_eq_mul_inv,mul_assoc]
      refine mul_le_of_le_one_right zero_le ?_
      by_cases h0 : K = 0
      · rw [h0,mul_zero]; exact zero_le
      · exact (ENNReal.inv_mul_cancel h0 hK).le
    have h5 := lintegral_mono' hle (le_refl h)
    rw [lintegral_smul_measure,lintegral_map hh hF] at h5
    exact h5

end KacRelaxation.Shell
