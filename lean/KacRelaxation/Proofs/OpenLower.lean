-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal

namespace KacRelaxation.Shell

variable {P X E : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The identity as its own right inverse. -/
def plainInverse (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (ContinuousLinearMap.id ℝ E).NonlinearRightInverse where
  toFun t := t
  nnNorm := 1
  bound' t := by simp
  right_inv' t := rfl

/-- One slice: the image of a small ball covers a fixed neighbourhood with at most twice its volume. -/
lemma slice_lower (ν : Measure E) [ν.IsAddHaarMeasure] (Φ : P × X → E) (x : X) {D : P × X →L[ℝ] E}
    (hs : HasStrictFDerivAt Φ D (0,x)) (L : E →L[ℝ] P) (hL : ∀ t, D (L t,0) = t) (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ r > 0, ∃ s > 0, s+‖L‖*r < ρ ∧ ∀ a ∈ ball (0:P) s, ∀ y ∈ ball x s, ∀ T : Set E, T ⊆ ball (Φ (0,x)) (r/4) →
      ν T ≤ 2*ν (closedBall 0 r ∩ {t | Φ (a+L t,y) ∈ T}) := by
  have hdet : ENNReal.ofReal |(ContinuousLinearMap.id ℝ E).det| < ((2:ℝ≥0):ℝ≥0∞) := by
    have : (ContinuousLinearMap.id ℝ E).det = 1 := by simp [ContinuousLinearMap.det]
    rw [this]; norm_num
  obtain ⟨δ,⟨hvol,hδ1⟩,hδ0⟩ := (((addHaar_image_le_mul_of_det_lt ν (ContinuousLinearMap.id ℝ E) hdet).and
    (nhdsWithin_le_nhds (Iio_mem_nhds (show (0:ℝ≥0) < 1/2 by norm_num)))).and self_mem_nhdsWithin).exists
  have hδ0 : (0:ℝ) < δ := hδ0
  have hδ1 : (δ:ℝ) < 1/2 := by exact_mod_cast hδ1
  set K := ‖L‖+1 with hK
  have hK0 : 0 < K := by positivity
  have hlo := (hasStrictFDerivAt_iff_isLittleO.mp hs).def (c:=δ/K) (by positivity)
  obtain ⟨r₀,hr₀,h⟩ := Metric.eventually_nhds_iff.mp hlo
  let r := min r₀ ρ/(4*K)
  have hr : 0 < r := div_pos (lt_min hr₀ hρ) (by positivity)
  have hKr : K*r = min r₀ ρ/4 := by unfold r; field_simp
  obtain ⟨r₁,hr₁,hc⟩ := Metric.continuousAt_iff.mp hs.continuousAt (r/8) (by positivity)
  let s := min (min r₀ ρ/4) r₁
  have hs0 : 0 < s := lt_min (div_pos (lt_min hr₀ hρ) (by norm_num)) hr₁
  have hs1 : s ≤ min r₀ ρ/4 := min_le_left _ _
  have hLr : ‖L‖*r ≤ min r₀ ρ/4 := by rw [← hKr]; exact mul_le_mul_of_nonneg_right (by linarith) hr.le
  have hm0 := min_le_left r₀ ρ
  have hm1 := min_le_right r₀ ρ
  have hm2 : 0 < min r₀ ρ := lt_min hr₀ hρ
  refine ⟨r,hr,s,hs0,by linarith,fun a ha y hy T hT => ?_⟩
  rw [mem_ball_zero_iff] at ha
  have hy' := mem_ball.mp hy
  let f := fun t : E => Φ (a+L t,y)
  have hnear (t : E) (ht : t ∈ closedBall (0:E) r) : dist ((a+L t,y) : P × X) (0,x) < r₀ := by
    rw [mem_closedBall_zero_iff] at ht
    have h1 : ‖L t‖ ≤ ‖L‖*r := (L.le_opNorm t).trans (mul_le_mul_of_nonneg_left ht (norm_nonneg _))
    rw [Prod.dist_eq]
    refine max_lt ?_ (hy'.trans_le (by linarith))
    rw [dist_zero_right]
    linarith [norm_add_le a (L t)]
  have happ : ApproximatesLinearOn f (ContinuousLinearMap.id ℝ E) (closedBall 0 r) δ := by
    intro t ht t' ht'
    have h1 := h (y:=((a+L t,y),(a+L t',y))) (by
      rw [Prod.dist_eq]; exact max_lt (hnear t ht) (hnear t' ht'))
    have e1 : ((a+L t,y) : P × X)-(a+L t',y) = (L (t-t'),0) := by
      rw [Prod.mk_sub_mk,map_sub]; simp
    simp only at h1
    rw [e1,hL] at h1
    refine h1.trans ?_
    have h2 : ‖((L (t-t'),0) : P × X)‖ ≤ K*‖t-t'‖ := by
      rw [Prod.norm_def]
      simp only [norm_zero]
      refine max_le ((L.le_opNorm _).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))) (by positivity)
    calc δ/K*‖((L (t-t'),0) : P × X)‖ ≤ δ/K*(K*‖t-t'‖) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = δ*‖t-t'‖ := by field_simp
  have hsurj := happ.surjOn_closedBall_of_nonlinearRightInverse (plainInverse E) hr.le le_rfl
  have hf0 : dist (f 0) (Φ (0,x)) < r/8 := by
    refine hc ?_
    rw [Prod.dist_eq]
    refine max_lt ?_ (hy'.trans_le (min_le_right _ _))
    rw [map_zero,add_zero,dist_zero_right]
    exact ha.trans_le (min_le_right _ _)
  have hsub : T ⊆ f '' (closedBall 0 r ∩ {t | Φ (a+L t,y) ∈ T}) := by
    intro z hz
    have h1 : dist z (Φ (0,x)) < r/4 := hT hz
    have h2 : z ∈ closedBall (f 0) ((((plainInverse E).nnNorm:ℝ)⁻¹-δ)*r) := by
      rw [mem_closedBall]
      have h3 := dist_triangle_right z (f 0) (Φ (0,x))
      have h4 : (((plainInverse E).nnNorm:ℝ)⁻¹-δ)*r = (1-δ)*r := by
        change (((1:ℝ≥0):ℝ)⁻¹-δ)*r = _
        norm_num
      rw [h4]
      nlinarith
    obtain ⟨t,ht,rfl⟩ := hsurj h2
    exact ⟨t,⟨ht,hz⟩,rfl⟩
  exact (measure_mono hsub).trans (hvol _ f (happ.mono_set inter_subset_left))

variable [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P]

/-- A family of maps with a surjective derivative in the parameters has image laws that are bounded below
near the image point, uniformly in the initial point. -/
theorem open_lower (μ : Measure P) [μ.IsAddHaarMeasure] (ν : Measure E) [ν.IsAddHaarMeasure]
    (Φ : P × X → E) (x : X) {D : P × X →L[ℝ] E} (hs : HasStrictFDerivAt Φ D (0,x))
    (hm : ∀ y, Measurable fun w => Φ (w,y))
    (hd : ∀ z : E, ∃ w : P, D (w,0) = z) (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ c : ℝ, 0 < c ∧ ∃ U ∈ 𝓝 x, ∃ W ∈ 𝓝 (Φ (0,x)), ∀ y ∈ U, ∀ T : Set E, MeasurableSet T → T ⊆ W →
      ENNReal.ofReal c*ν T ≤ μ (ball 0 ρ ∩ {w | Φ (w,y) ∈ T}) := by
  obtain ⟨L₀,hL₀⟩ := LinearMap.exists_rightInverse_of_surjective
    (D.toLinearMap.comp (LinearMap.inl ℝ P X)) (LinearMap.range_eq_top.mpr hd)
  let L : E →L[ℝ] P := LinearMap.toContinuousLinearMap L₀
  have hL (t : E) : D (L t,0) = t := LinearMap.congr_fun hL₀ t
  obtain ⟨r,hr,s,hs0,hsum,h⟩ := slice_lower ν Φ x hs L hL ρ hρ
  have hB0 : μ (ball 0 s) ≠ 0 := (measure_ball_pos μ _ hs0).ne'
  have hB1 : μ (ball 0 s) ≠ ∞ := measure_ball_lt_top.ne
  have hQ0 : ν (closedBall 0 r) ≠ 0 := (measure_closedBall_pos ν _ hr).ne'
  have hQ1 : ν (closedBall 0 r) ≠ ∞ := measure_closedBall_lt_top.ne
  have hc1 : μ (ball 0 s)/(2*ν (closedBall 0 r)) ≠ ∞ :=
    ENNReal.div_ne_top hB1 (mul_ne_zero (by norm_num) hQ0)
  have hc0 : μ (ball 0 s)/(2*ν (closedBall 0 r)) ≠ 0 :=
    ENNReal.div_ne_zero.mpr ⟨hB0,ENNReal.mul_ne_top (by norm_num) hQ1⟩
  refine ⟨(μ (ball 0 s)/(2*ν (closedBall 0 r))).toReal,ENNReal.toReal_pos hc0 hc1,ball x s,ball_mem_nhds x hs0,
    ball (Φ (0,x)) (r/4),ball_mem_nhds _ (by positivity),fun y hy T hT hTW => ?_⟩
  rw [ENNReal.ofReal_toReal hc1]
  let R := ball (0:P) ρ ∩ {w | Φ (w,y) ∈ T}
  change _ ≤ μ R
  let S : Set (P × E) := {q | Φ (q.1+L q.2,y) ∈ T}
  have hS : MeasurableSet S := by
    have h1 : Measurable fun q : P × E => q.1+L q.2 := by fun_prop
    exact ((hm y).comp h1) hT
  have key : μ (ball 0 s)*ν T ≤ 2*ν (closedBall 0 r)*μ R := by
    calc μ (ball 0 s)*ν T = ∫⁻ _a in ball (0:P) s, ν T ∂μ := by rw [setLIntegral_const,mul_comm]
      _ ≤ ∫⁻ a in ball (0:P) s, 2*∫⁻ t in closedBall (0:E) r, S.indicator 1 (a,t) ∂ν ∂μ := by
        refine setLIntegral_mono' measurableSet_ball fun a ha => ?_
        refine (h a ha y hy T hTW).trans (mul_le_mul' le_rfl (le_of_eq ?_))
        have e1 : (fun t => S.indicator (1 : P × E → ℝ≥0∞) (a,t)) = {t | Φ (a+L t,y) ∈ T}.indicator 1 := rfl
        have hSa : MeasurableSet {t | Φ (a+L t,y) ∈ T} := measurable_prodMk_left hS
        rw [e1,lintegral_indicator_one hSa,Measure.restrict_apply hSa,inter_comm]
      _ = 2*∫⁻ t in closedBall (0:E) r, ∫⁻ a in ball (0:P) s, S.indicator 1 (a,t) ∂μ ∂ν := by
        rw [lintegral_const_mul' _ _ (by norm_num),lintegral_lintegral_swap]
        exact (measurable_one.indicator hS).aemeasurable
      _ ≤ 2*∫⁻ _t in closedBall (0:E) r, μ R ∂ν := by
        refine mul_le_mul' le_rfl (setLIntegral_mono' measurableSet_closedBall fun t ht => ?_)
        have hSt : MeasurableSet {a | Φ (a+L t,y) ∈ T} := measurable_prodMk_right hS
        have e1 : (fun a => S.indicator (1 : P × E → ℝ≥0∞) (a,t)) = {a | Φ (a+L t,y) ∈ T}.indicator 1 := rfl
        rw [e1,lintegral_indicator_one hSt,Measure.restrict_apply hSt]
        have hsub : {a | Φ (a+L t,y) ∈ T} ∩ ball 0 s ⊆ (fun a => a+L t) ⁻¹' R := by
          rintro a ⟨ha,hb⟩
          refine ⟨?_,ha⟩
          rw [mem_ball_zero_iff] at hb ⊢
          rw [mem_closedBall_zero_iff] at ht
          have h1 : ‖L t‖ ≤ ‖L‖*r := (L.le_opNorm t).trans (mul_le_mul_of_nonneg_left ht (norm_nonneg _))
          linarith [norm_add_le a (L t)]
        exact (measure_mono hsub).trans_eq (measure_preimage_add_right μ (L t) R)
      _ = _ := by rw [setLIntegral_const]; ring
  rw [ENNReal.mul_comm_div,← mul_div_assoc]
  refine ENNReal.div_le_of_le_mul ?_
  rw [mul_comm (μ R)]
  exact key

end KacRelaxation.Shell
