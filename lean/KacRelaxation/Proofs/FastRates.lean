-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.FastFlux
public import KacRelaxation.Proofs.GramEnergy
public import KacRelaxation.Proofs.MirrorMean

@[expose] public section
noncomputable section
open Real Set MeasureTheory ProbabilityTheory InnerProductGeometry
open scoped ENNReal

namespace KacRelaxation.Fast

variable {n : ℕ} {l L γ a m A : ℝ} {b : Kernel} {i j : Idx n}

lemma post_split {v w u : V} (h : v-w ≠ 0) (hu : ‖u‖ = 1) :
    let c := cos (angle (v-w) u)
    ∃ ζ : ℝ, ζ^2 ≤ (1-c^2)*(‖v‖^2*‖w‖^2) ∧
      ‖post v w u‖^2 = (‖v‖^2+‖w‖^2+(‖v‖^2-‖w‖^2)*c)/2 + ζ ∧
      ‖post v w (-u)‖^2 = (‖v‖^2+‖w‖^2-(‖v‖^2-‖w‖^2)*c)/2 - ζ := by
  intro c
  let x := ‖v‖^2
  let y := ‖w‖^2
  let m := ‖v-w‖ * inner ℝ (v+w) u
  have p₁ : ‖post v w u‖^2 = (x+y+m)/2 := post_sq v w u hu
  have p₂ : ‖post v w (-u)‖^2 = (x+y-m)/2 := by
    have := post_energy v w u hu
    change _ = x+y at this
    linarith
  refine ⟨(m-(x-y)*c)/2,?_,?_,?_⟩
  · have hg := transverse_variance v w u hu
    have hr := norm_pos_iff.mpr h
    have he : inner ℝ (v-w) u = ‖v-w‖ * c := by
      unfold c
      rw [cos_angle,hu,mul_one]
      field_simp
    have hd : inner ℝ (v+w) (v-w) = x-y := by
      rw [inner_sub_right,inner_add_left,inner_add_left,real_inner_comm w v,
        real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
      ring
    rw [hd,he] at hg
    apply le_of_mul_le_mul_left _ (show 0 < 4 * ‖v-w‖ ^ 2 by positivity)
    unfold m
    change _ ≤ 4*x*y*_ at hg
    change _ ≤ 4*‖v-w‖^2*((1-c^2)*(x*y))
    linarith only [hg]
  · rw [p₁]; ring
  · rw [p₂]; ring

/-- Probability that the angle lies in a window. -/
def window (s t : ℝ) : ℝ≥0∞ := angularMass ((Ioc s t).indicator 1) / 2

lemma window_law (h : CollisionGeometry) (s t : ℝ) {z : V} (hz : z ≠ 0) :
    angular {u | angle z u ∈ Ioc s t} = window s t := by
  have hA : Angular ((Ioc s t).indicator (1 : ℝ → ℝ)) :=
    ⟨measurable_one.indicator measurableSet_Ioc,fun θ _ => indicator_nonneg (fun _ _ => zero_le_one) _⟩
  have hS : MeasurableSet {u | angle z u ∈ Ioc s t} := angle_fixed_measurable z measurableSet_Ioc
  rw [window,← h.polar z hz _ hA,← lintegral_indicator_one hS]
  refine lintegral_congr fun u => ?_
  by_cases hu : angle z u ∈ Ioc s t
  · rw [indicator_of_mem hu,indicator_of_mem (show u ∈ {u | angle z u ∈ Ioc s t} from hu)]; simp
  · rw [indicator_of_notMem hu,indicator_of_notMem (show u ∉ {u | angle z u ∈ Ioc s t} from hu)]
    simp

lemma window_pos {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t < π) : window s t ≠ 0 := by
  unfold window
  refine ENNReal.div_ne_zero.mpr ⟨?_,by norm_num⟩
  unfold angularMass
  intro h0
  have hm : Measurable (fun θ => ENNReal.ofReal ((Ioc s t).indicator (1:ℝ → ℝ) θ * sin θ)) :=
    ((measurable_one.indicator measurableSet_Ioc).mul measurable_sin).ennreal_ofReal
  rw [lintegral_eq_zero_iff hm] at h0
  have h1 : volume (Ioc s t) = 0 := by
    have h2 := ae_iff.mp h0
    refine measure_mono_null (fun θ hθ => ?_) ((Measure.restrict_apply' measurableSet_Ioc).symm.trans h2)
    refine ⟨?_,⟨hs.trans_lt hθ.1,(hθ.2.trans ht.le)⟩⟩
    change ¬ ENNReal.ofReal _ = 0
    rw [indicator_of_mem hθ,Pi.one_apply,one_mul,ENNReal.ofReal_eq_zero,not_le]
    exact sin_pos_of_pos_of_lt_pi (hs.trans_lt hθ.1) (hθ.2.trans_lt ht)
  rw [Real.volume_Ioc,ENNReal.ofReal_eq_zero] at h1
  linarith

/-- The upper bound for the rate of a pair. -/
lemma outflow_le {Ψ : Gas n → Gas n → ℝ≥0∞} (hA : ∀ θ ∈ Icc (0:ℝ) π, b θ ≤ A)
    (hΨ : ∀ x y, Ψ x y ≤ 1) (x : Gas n) :
    outflow γ b i j Ψ x ≤ ENNReal.ofReal (‖x i - x j‖^γ*A) := by
  let _ := angle_probability
  have hq : 0 ≤ ‖x i - x j‖^γ := rpow_nonneg (norm_nonneg _) _
  refine (lintegral_mono (g:=fun _ => ENNReal.ofReal (‖x i - x j‖^γ*A)) fun u => ?_).trans_eq
    (by simp)
  refine (mul_le_mul' le_rfl (hΨ _ _)).trans ?_
  rw [mul_one]
  exact ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (hA _ ⟨angle_nonneg ..,angle_le_pi ..⟩) hq)

/-- A fast particle becomes slow at a rate that grows like the power γ/2 of the level. -/
theorem rate_low (h : CollisionGeometry) (hγ : 0 < γ) (ha : 0 < a) (hm : 0 < m) :
    ∃ r c l₀ : ℝ, 1 < r ∧ r ≤ 2 ∧ 0 < c ∧ 48 ≤ l₀ ∧ ∀ b : Kernel, Angular b → Lower b a m →
      ∀ l, l₀ ≤ l → ∀ (n : ℕ) (i j : Idx n), i ≠ j → ∀ x : Gas n,
      l < ‖x i‖^2 → ‖x i‖^2 ≤ r*l → ‖x j‖^2 ≤ 8 →
      ENNReal.ofReal (c*l^(γ/2)) ≤ outflow γ b i j (fall l (r*l) i j) x := by
  let a' := min a 1
  have ha' : 0 < a' := lt_min ha one_pos
  have ha1 : a' ≤ 1 := min_le_right _ _
  have hpi : 3 < π := pi_gt_three
  let c₀ := cos (a'/2)
  have hc₀ : c₀ < 1 := by
    have := cos_lt_cos_of_nonneg_of_le_pi (le_refl (0:ℝ)) (by linarith : a'/2 ≤ π) (by linarith)
    rwa [cos_zero] at this
  have hc₁ : 1/2 ≤ c₀ := by
    have := one_sub_sq_div_two_le_cos (x:=a'/2)
    change _ ≤ c₀ at this
    nlinarith
  let κ := window (a'/2) a'
  have hκ : κ ≠ 0 := window_pos (by linarith) (by linarith) (by linarith)
  have hκt : κ ≠ ∞ := by
    let _ := angle_probability
    obtain ⟨z,hz⟩ := exists_ne (0:V)
    change window _ _ ≠ ∞
    rw [← window_law h _ _ hz]
    exact measure_ne_top _ _
  let e := (1-c₀)/4
  have he : 0 < e := by unfold e; linarith
  let r := (3+c₀)/(2*(1+c₀))
  have hr1 : 1 < r := by unfold r; rw [lt_div_iff₀ (by linarith)]; linarith
  have hr2 : r ≤ 2 := by unfold r; rw [div_le_iff₀ (by linarith)]; linarith
  have hrc : r*(1+c₀)/2 = 1-e := by unfold r e; field_simp; ring
  let c := (1/2)^γ*m*κ.toReal
  have hκ0 : 0 < κ.toReal := ENNReal.toReal_pos hκ hκt
  have hc : 0 < c := by unfold c; positivity
  refine ⟨r,c,max 48 ((12/e)^2),hr1,hr2,hc,le_max_left _ _,?_⟩
  intro b hb hlow l hl n i j hij x hx1 hx2 hx3
  have hl48 : 48 ≤ l := (le_max_left _ _).trans hl
  have hl0 : 0 < l := by linarith
  let s := √l
  have hs : s^2 = l := sq_sqrt hl0.le
  have hs0 : 0 ≤ s := sqrt_nonneg _
  have hs1 : 12/e ≤ s := le_sqrt_of_sq_le ((le_max_right _ _).trans hl)
  have hs6 : 6 ≤ s := le_sqrt_of_sq_le (by linarith)
  have hes : 8+4*s ≤ e*l := by
    rw [div_le_iff₀ he] at hs1
    have := mul_le_mul_of_nonneg_right hs1 hs0
    nlinarith
  let z := x i - x j
  have hzn : s/2 ≤ ‖z‖ := by
    have h1 : s ≤ ‖x i‖ := by
      rw [← sqrt_sq (norm_nonneg (x i))]
      exact sqrt_le_sqrt hx1.le
    have h2 : ‖x j‖ ≤ 3 := by
      refine abs_le_of_sq_le_sq' ?_ (by norm_num) |>.2
      linarith
    have := norm_sub_norm_le (x i) (x j)
    change _ ≤ ‖z‖ at this
    linarith
  have hz : z ≠ 0 := norm_pos_iff.mp (by linarith)
  let U := {u | angle z u ∈ Ioc (a'/2) a'}
  have hU : MeasurableSet U := angle_fixed_measurable z measurableSet_Ioc
  have hrate : (1/2)^γ*l^(γ/2) ≤ ‖z‖^γ := by
    have h1 := rpow_le_rpow (by positivity) hzn hγ.le
    have h2 : (s/2)^γ = (1/2)^γ*l^(γ/2) := by
      rw [div_eq_mul_one_div,mul_rpow hs0 (by norm_num),mul_comm]
      congr 1
      unfold s
      rw [sqrt_eq_rpow,← rpow_mul hl0.le]
      congr 1; ring
    rwa [h2] at h1
  have hpoint : ∀ᵐ u ∂angular, U.indicator (fun _ => ENNReal.ofReal ((1/2)^γ*l^(γ/2)*m)) u ≤
      hit γ b i j x u * fall l (r*l) i j x (changePair i j x u) := by
    filter_upwards [angular_unit] with u hu
    by_cases hmem : u ∈ U
    swap
    · rw [indicator_of_notMem hmem]; exact zero_le
    rw [indicator_of_mem hmem]
    have hθ : angle z u ∈ Ioc (a'/2) a' := hmem
    let k := cos (angle z u)
    have hk1 : k ≤ c₀ := cos_le_cos_of_nonneg_of_le_pi (by linarith) (angle_le_pi _ _) hθ.1.le
    have hk2 : 1/2 ≤ k := by
      have := one_sub_sq_div_two_le_cos (x:=angle z u)
      have h0 := angle_nonneg z u
      have := hθ.2
      nlinarith
    obtain ⟨ζ,h1,h2,h3⟩ := post_split hz hu
    change ζ^2 ≤ (1-k^2)*(‖x i‖^2*‖x j‖^2) at h1
    change _ = (‖x i‖^2+‖x j‖^2+(‖x i‖^2-‖x j‖^2)*k)/2 + ζ at h2
    change _ = (‖x i‖^2+‖x j‖^2-(‖x i‖^2-‖x j‖^2)*k)/2 - ζ at h3
    have hX := sq_nonneg ‖x i‖
    have hY := sq_nonneg ‖x j‖
    have hζ : |ζ| ≤ 4*s := by
      refine abs_le_of_sq_le_sq ?_ (by positivity)
      have a1 : ‖x i‖^2*‖x j‖^2 ≤ (2*l)*8 :=
        mul_le_mul (hx2.trans (mul_le_mul_of_nonneg_right hr2 hl0.le)) hx3 hY (by positivity)
      have a2 : (1-k^2)*(‖x i‖^2*‖x j‖^2) ≤ ‖x i‖^2*‖x j‖^2 :=
        mul_le_of_le_one_left (mul_nonneg hX hY) (by linarith [sq_nonneg k])
      calc ζ^2 ≤ (2*l)*8 := h1.trans (a2.trans a1)
        _ = (4*s)^2 := by rw [mul_pow,hs]; ring
    obtain ⟨z1,z2⟩ := abs_le.mp hζ
    have y1 : ‖post (x i) (x j) u‖^2 ≤ l := by
      rw [h2]
      have a1 : ‖x i‖^2*(1+k) ≤ (r*l)*(1+c₀) :=
        mul_le_mul hx2 (by linarith) (by linarith) (by positivity)
      have a2 : ‖x j‖^2*(1-k) ≤ 8*1 := mul_le_mul hx3 (by linarith) (by linarith) (by norm_num)
      have a3 : (r*l)*(1+c₀)/2 = (1-e)*l := by rw [← hrc]; ring
      linarith
    have y2 : ‖post (x i) (x j) (-u)‖^2 ≤ l := by
      rw [h3]
      have a1 : ‖x i‖^2*(1-k) ≤ (2*l)*(1/2) :=
        mul_le_mul (hx2.trans (mul_le_mul_of_nonneg_right hr2 hl0.le)) (by linarith)
          (by linarith) (by positivity)
      have a2 : ‖x j‖^2*(1+k) ≤ 8*2 := mul_le_mul hx3 (by linarith [cos_le_one (angle z u)])
        (by linarith) (by norm_num)
      have a3 : e*l ≤ l/4 := by unfold e; nlinarith
      linarith
    have hfall : falls l (r*l) i j x (changePair i j x u) := by
      refine ⟨⟨hx1,hx2⟩,by linarith,?_,?_⟩
      · simp only [changePair,Function.update_of_ne hij,Function.update_self]
        exact y1
      · simp only [changePair,Function.update_self]
        exact y2
    rw [fall_one hfall,mul_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have hbm : m ≤ b (angle z u) := hlow.2.2.2 _ ⟨by linarith [hθ.1],hθ.2.trans (min_le_left _ _)⟩
    exact mul_le_mul hrate hbm hm.le (rpow_nonneg (norm_nonneg _) _)
  refine le_trans (le_of_eq ?_) (lintegral_mono_ae hpoint)
  rw [lintegral_indicator_const hU,window_law h _ _ hz]
  change _ = _ * κ
  rw [← ENNReal.ofReal_toReal hκt,← ENNReal.ofReal_mul (by positivity)]
  congr 1
  unfold c
  ring

/-- Directions in a cone. -/
lemma cone_law (h : CollisionGeometry) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {z : V} (hz : z ≠ 0) :
    angular {u | t < cos (angle z u)} ≤ ENNReal.ofReal ((1-t)/2) := by
  let S : Set ℝ := {θ | t < cos θ}
  have hSm : MeasurableSet S := measurableSet_lt measurable_const measurable_cos
  have hA : Angular (S.indicator (1 : ℝ → ℝ)) :=
    ⟨measurable_one.indicator hSm,fun θ _ => indicator_nonneg (fun _ _ => zero_le_one) _⟩
  have hU : MeasurableSet {u | t < cos (angle z u)} := angle_fixed_measurable z hSm
  have h1 : angular {u | t < cos (angle z u)} = angularMass (S.indicator 1) / 2 := by
    rw [← h.polar z hz _ hA,← lintegral_indicator_one hU]
    refine lintegral_congr fun u => ?_
    by_cases hu : t < cos (angle z u)
    · rw [indicator_of_mem (show u ∈ {u | t < cos (angle z u)} from hu),
        indicator_of_mem (show angle z u ∈ S from hu)]; simp
    · rw [indicator_of_notMem (show u ∉ {u | t < cos (angle z u)} from hu),
        indicator_of_notMem (show angle z u ∉ S from hu)]; simp
  have hpi := pi_pos
  have ha0 := arccos_nonneg t
  have hap := arccos_le_pi t
  have h2 : angularMass (S.indicator 1) ≤ ENNReal.ofReal (1-t) := by
    calc angularMass (S.indicator 1) ≤ ∫⁻ θ in Ioc 0 (arccos t), ENNReal.ofReal (sin θ) := by
          unfold angularMass
          rw [← lintegral_indicator measurableSet_Ioc,← lintegral_indicator measurableSet_Ioc]
          refine lintegral_mono fun θ => ?_
          by_cases hθ : θ ∈ Ioc 0 π
          swap
          · rw [indicator_of_notMem hθ]; exact zero_le
          rw [indicator_of_mem hθ]
          by_cases hs : θ ∈ S
          · have : θ ≤ arccos t := by
              rw [← arccos_cos hθ.1.le hθ.2]
              exact arccos_le_arccos (le_of_lt hs)
            rw [indicator_of_mem hs,indicator_of_mem (show θ ∈ Ioc 0 (arccos t) from ⟨hθ.1,this⟩)]
            simp
          · rw [indicator_of_notMem hs,zero_mul,ENNReal.ofReal_zero]; exact zero_le
      _ = ENNReal.ofReal (∫ θ in Ioc 0 (arccos t), sin θ) := by
          rw [ofReal_integral_eq_lintegral_ofReal]
          · exact (continuous_sin.integrableOn_Icc (a:=0) (b:=arccos t)).mono_set Ioc_subset_Icc_self
          · filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
            exact sin_nonneg_of_nonneg_of_le_pi hθ.1.le (hθ.2.trans hap)
      _ = _ := by
          rw [← intervalIntegral.integral_of_le ha0,integral_sin,cos_zero,
            cos_arccos (by linarith) ht1]
  rw [h1]
  refine (ENNReal.div_le_div_right h2 2).trans_eq ?_
  rw [ENNReal.ofReal_div_of_pos two_pos]
  simp

/-- Two slow particles rarely produce a fast one. -/
theorem lift_rate (h : CollisionGeometry) (hγ : 0 < γ) (hg : γ ≤ 1) (hA0 : 0 ≤ A)
    (hA : ∀ θ ∈ Icc (0:ℝ) π, b θ ≤ A) (hl : 0 < l) (hij : i ≠ j) (x : Gas n)
    (hi : ‖x i‖^2 ≤ l) (hji : ‖x j‖^2 ≤ ‖x i‖^2) :
    outflow γ b i j (move l i j) x ≤
      band (l/2) l i x * ENNReal.ofReal (4*A*l^(γ/2-1)*‖x j‖^2) := by
  let v := x i
  let w := x j
  let S := ‖v‖^2+‖w‖^2
  have hX := sq_nonneg ‖v‖
  have hY := sq_nonneg ‖w‖
  have hci (u : V) : changePair i j x u i = post v w u := by
    simp only [changePair,Function.update_of_ne hij,Function.update_self]; rfl
  have hcj (u : V) : changePair i j x u j = post v w (-u) := by
    simp only [changePair,Function.update_self]; rfl
  -- a fast result needs a direction in one of two cones
  have hstill (u : V) (h1 : ‖post v w u‖^2 ≤ l) (h2 : ‖post v w (-u)‖^2 ≤ l) :
      move l i j x (changePair i j x u) = 0 := by
    refine indicator_of_notMem (s:={z : Gas n × Gas n | moves l i j z.1 z.2}) ?_ _
    intro hm
    change moves l i j x (changePair i j x u) at hm
    unfold moves at hm
    rw [hci,hcj] at hm
    rcases hm with hm | hm | hm | hm
    · exact not_lt.mpr hi hm
    · exact not_lt.mpr (hji.trans hi) hm
    · exact not_lt.mpr h1 hm
    · exact not_lt.mpr h2 hm
  have hzero (hz : ∀ u : V, ‖u‖ = 1 → ‖post v w u‖^2 ≤ l ∧ ‖post v w (-u)‖^2 ≤ l) :
      outflow γ b i j (move l i j) x = 0 := by
    unfold outflow
    rw [lintegral_congr_ae (g:=fun _ => 0) (angular_unit.mono fun u hu => ?_),lintegral_zero]
    change _ * _ = (0:ℝ≥0∞)
    rw [hstill u (hz u hu).1 (hz u hu).2,mul_zero]
  rcases le_or_gt S l with hS | hS
  · rw [hzero fun u hu => ?_]
    · exact zero_le
    have := post_energy v w u hu
    constructor <;> linarith [sq_nonneg ‖post v w u‖,sq_nonneg ‖post v w (-u)‖]
  have hS2 : S ≤ 2*l := by
    change ‖v‖^2 ≤ l at hi
    change ‖w‖^2 ≤ ‖v‖^2 at hji
    linarith
  have hS0 : 0 < S := hl.trans hS
  by_cases he : v+w = 0
  · rw [hzero fun u hu => ?_]
    · exact zero_le
    have hu' : ‖-u‖ = 1 := by rwa [norm_neg]
    rw [post_sq v w u hu,post_sq v w (-u) hu',he]
    simp only [inner_zero_left,mul_zero,add_zero]
    constructor <;> linarith
  have hband : band (l/2) l i x = 1 := by
    refine ite_eq_left ⟨?_,hi⟩
    change ‖w‖^2 ≤ ‖v‖^2 at hji
    change l/2 < ‖v‖^2
    linarith
  rw [hband,one_mul]
  let t := (2*l-S)/S
  have ht0 : 0 ≤ t := div_nonneg (by linarith) hS0.le
  have ht1 : t ≤ 1 := by unfold t; rw [div_le_one hS0]; linarith
  have htS : t*S = 2*l-S := by unfold t; field_simp
  let e := v+w
  let U := {u : V | t < cos (angle e u)}
  let U' := {u : V | t < cos (angle (-e) u)}
  have hUm (z : V) : MeasurableSet {u : V | t < cos (angle z u)} :=
    measurableSet_lt measurable_const (measurable_cos.comp (angle_fixed_measurable z))
  have hprod : ‖v-w‖*‖v+w‖ ≤ S := by
    have := parallelogram_law_with_norm ℝ v w
    change _ ≤ ‖v‖^2+‖w‖^2
    nlinarith only [this,sq_nonneg (‖v-w‖-‖v+w‖)]
  have hcone (u : V) (hu : ‖u‖ = 1) (z : ℝ) (hz : z = cos (angle e u) ∨ z = -cos (angle e u))
      (hlt : 2*l-S < ‖v-w‖*‖v+w‖*z) : t < z := by
    have hp : 0 ≤ ‖v-w‖*‖v+w‖ := by positivity
    have hz0 : 0 < z := by
      by_contra hn
      have := mul_nonpos_of_nonneg_of_nonpos hp (not_lt.mp hn)
      linarith
    have := mul_le_mul_of_nonneg_right hprod hz0.le
    have h3 : t*S < z*S := by rw [htS]; linarith
    exact lt_of_mul_lt_mul_right h3 hS0.le
  have hq : 0 ≤ ‖v-w‖^γ := rpow_nonneg (norm_nonneg _) _
  let R := ENNReal.ofReal (‖v-w‖^γ*A)
  have hpoint : ∀ᵐ u ∂angular, hit γ b i j x u * move l i j x (changePair i j x u) ≤
      R * (U.indicator 1 u + U'.indicator 1 u) := by
    filter_upwards [angular_unit] with u hu
    have hhit : hit γ b i j x u ≤ R := ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (hA _ ⟨angle_nonneg ..,angle_le_pi ..⟩) hq)
    have hin : inner ℝ (v+w) u = ‖v+w‖*cos (angle e u) := by
      have := cos_angle_mul_norm_mul_norm (v+w) u
      rw [hu,mul_one] at this
      rw [← this,mul_comm]
    have p1 := post_sq v w u hu
    have p2 := post_energy v w u hu
    rw [hin] at p1
    by_cases h1 : ‖post v w u‖^2 ≤ l
    swap
    · have : u ∈ U := hcone u hu _ (Or.inl rfl) (by
        have := not_le.mp h1
        rw [p1] at this
        change l < (S+_)/2 at this
        linarith)
      rw [indicator_of_mem this]
      refine mul_le_mul' hhit (le_trans ?_ le_self_add)
      exact indicator_le_self' (fun _ _ => zero_le) _
    by_cases h2 : ‖post v w (-u)‖^2 ≤ l
    swap
    · have hc : cos (angle (-e) u) = -cos (angle e u) := by rw [angle_neg_left,cos_pi_sub]
      have : u ∈ U' := by
        change t < cos (angle (-e) u)
        rw [hc]
        refine hcone u hu _ (Or.inr rfl) ?_
        have := not_le.mp h2
        change _ = S at p2
        change _ = (S+_)/2 at p1
        linarith
      rw [indicator_of_mem this]
      refine mul_le_mul' hhit (le_trans ?_ le_add_self)
      exact indicator_le_self' (fun _ _ => zero_le) _
    rw [hstill u h1 h2,mul_zero]
    exact zero_le
  have hflow : outflow γ b i j (move l i j) x ≤ R * (angular U + angular U') := by
    refine (lintegral_mono_ae hpoint).trans_eq ?_
    have m1 : Measurable (fun u => U.indicator (1 : V → ℝ≥0∞) u) :=
      measurable_one.indicator (hUm _)
    have m2 : Measurable (fun u => U'.indicator (1 : V → ℝ≥0∞) u) :=
      measurable_one.indicator (hUm _)
    have m3 : Measurable (fun u => U.indicator (1 : V → ℝ≥0∞) u + U'.indicator 1 u) := m1.add m2
    rw [lintegral_const_mul _ m3,lintegral_add_left m1,lintegral_indicator_one (hUm _),
      lintegral_indicator_one (hUm _)]
  refine hflow.trans ?_
  have c1 := cone_law h ht0 ht1 he
  have c2 := cone_law h ht0 ht1 (neg_ne_zero.mpr he)
  refine (mul_le_mul' le_rfl (add_le_add c1 c2)).trans ?_
  rw [← ENNReal.ofReal_add (by linarith) (by linarith),← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have r1 : ‖v-w‖^γ ≤ 2*l^(γ/2) := by
    have h1 := parallelogram_law_with_norm ℝ v w
    have h2 : ‖v-w‖^2 ≤ 4*l := by nlinarith [sq_nonneg ‖v+w‖]
    have h3 : ‖v-w‖^γ = (‖v-w‖^2)^(γ/2) := by
      rw [← Real.rpow_two,← Real.rpow_mul (norm_nonneg _)]; congr 1; ring
    rw [h3]
    refine (rpow_le_rpow (sq_nonneg _) h2 (by linarith)).trans ?_
    rw [mul_rpow (by norm_num) hl.le]
    refine mul_le_mul_of_nonneg_right ?_ (rpow_nonneg hl.le _)
    have h4 : (4:ℝ)^(γ/2) = 2^γ := by
      rw [show (4:ℝ) = 2^(2:ℝ) by norm_num,← rpow_mul zero_le_two]; congr 1; ring
    rw [h4]
    simpa using rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ 2 by norm_num) hg
  have r2 : (1-t)/2+(1-t)/2 ≤ 2*‖w‖^2/l := by
    have h1 : 1-t = 2*(S-l)/S := by unfold t; field_simp; ring
    have h2 : 2*(S-l)/S ≤ 2*(S-l)/l :=
      div_le_div_of_nonneg_left (by linarith) hl hS.le
    have h3 : 2*(S-l)/l ≤ 2*‖w‖^2/l := div_le_div_of_nonneg_right (by
      change ‖v‖^2 ≤ l at hi
      change 2*(‖v‖^2+‖w‖^2-l) ≤ _
      linarith) hl.le
    linarith
  have r3 : l^(γ/2-1) = l^(γ/2)/l := by rw [rpow_sub_one hl.ne']
  calc ‖v-w‖^γ*A*((1-t)/2+(1-t)/2) ≤ (2*l^(γ/2)*A)*(2*‖w‖^2/l) :=
        mul_le_mul (mul_le_mul_of_nonneg_right r1 hA0) r2 (by linarith) (by positivity)
    _ = 4*A*(l^(γ/2)/l)*‖w‖^2 := by ring
    _ = _ := by rw [r3]

end KacRelaxation.Fast
