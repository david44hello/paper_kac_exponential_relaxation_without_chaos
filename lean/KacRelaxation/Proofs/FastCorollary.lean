-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.FastInequality
public import KacRelaxation.Proofs.FastTop
public import KacRelaxation.Proofs.FastBounded
public import KacRelaxation.Proofs.FastReference
public import KacRelaxation.Proofs.FastFatou
public import KacRelaxation.Proofs.Telescoping
public import KacRelaxation.Proofs.LimitLower
public import KacRelaxation.Proofs.FreeLaw

@[expose] public section
noncomputable section
open Real Set MeasureTheory ProbabilityTheory Filter Topology InnerProductGeometry
open scoped ENNReal

namespace KacRelaxation.Fast

variable {n : ℕ} {γ : ℝ} {b : Kernel}

/-- The angle zero has probability zero. -/
lemma zero_angle (h : CollisionGeometry) {z : V} (hz : z ≠ 0) : ∀ᵐ u ∂angular, angle z u ≠ 0 := by
  let g : Kernel := ({0} : Set ℝ).indicator 1
  have hg : Angular g := ⟨measurable_one.indicator (measurableSet_singleton 0),fun θ _ =>
    indicator_nonneg (fun _ _ => zero_le_one) θ⟩
  have h1 := h.polar z hz g hg
  have h2 : angularMass g = 0 := by
    unfold angularMass
    rw [setLIntegral_congr_fun (g:=fun _ => 0) measurableSet_Ioc fun θ hθ => ?_,lintegral_zero]
    have : θ ∉ ({0} : Set ℝ) := hθ.1.ne'
    change ENNReal.ofReal (({0} : Set ℝ).indicator 1 θ*sin θ) = 0
    rw [indicator_of_notMem this]; simp
  rw [h2,ENNReal.zero_div] at h1
  have hm : Measurable (fun u : V => angle z u) := fun s hs => angle_fixed_measurable z hs
  have hmm : Measurable (fun u : V => ENNReal.ofReal (g (angle z u))) := (hg.1.comp hm).ennreal_ofReal
  have h3 := (lintegral_eq_zero_iff hmm).mp h1
  filter_upwards [h3] with u hu h0
  change ENNReal.ofReal (({0} : Set ℝ).indicator 1 (angle z u)) = 0 at hu
  rw [h0,indicator_of_mem (mem_singleton 0)] at hu
  simp at hu

/-- The kernel with the value 0 at the angle 0. -/
def atZero (b : Kernel) : Kernel := fun θ => if θ = 0 then 0 else b θ

lemma atZero_generator (h : CollisionGeometry) (hγ : 0 < γ) (b : Kernel) (n : ℕ) :
    gasGenerator (n:=n) γ (atZero b) = gasGenerator γ b := by
  funext φ v
  unfold gasGenerator
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases hv : v i - v j = 0
  · refine integral_congr_ae (ae_of_all _ fun u => ?_)
    dsimp only
    unfold rate
    rw [hv,norm_zero,zero_rpow hγ.ne']
    simp
  · refine integral_congr_ae ((zero_angle h hv).mono fun u hu => ?_)
    dsimp only
    unfold rate atZero
    rw [ite_eq_right hu]

/-- Steps in time from a starting time. -/
lemma time_sum_from {I J : ℝ → ℝ} {a E K t : ℝ} (ha : 0 ≤ a)
    (hI : ∀ s u, t ≤ s → t ≤ u → |I u - I s| ≤ K*|u-s|)
    (hJ : ∀ s u, t ≤ s → t ≤ u → |J u - J s| ≤ K*|u-s|)
    (h : ∀ s u, t ≤ s → s ≤ u → I u - I s ≤ (u-s)*(E-a*(I u-J u)) + K*(u-s)^2) :
    I (t+1) + a*(∫ x in t..(t+1), (I x-J x)) ≤ I t + E := by
  have e (s u : ℝ) : t+u-(t+s) = u-s := by ring
  have := time_sum (I:=fun x => I (t+x)) (J:=fun x => J (t+x)) (a:=a) (E:=E) (K:=K) ha
    (fun s u hs hu => by have := hI (t+s) (t+u) (by linarith) (by linarith); rwa [e] at this)
    (fun s u hs hu => by have := hJ (t+s) (t+u) (by linarith) (by linarith); rwa [e] at this)
    (fun s u hs hu => by have := h (t+s) (t+u) (by linarith) (by linarith); rwa [e] at this)
    le_rfl
  rw [zero_add,add_zero] at this
  rwa [intervalIntegral.integral_comp_add_left (fun x => I x - J x) t,add_zero] at this

lemma lipschitz_cont {I : ℝ → ℝ} {K t : ℝ} (hK : 0 ≤ K)
    (hI : ∀ s u, t ≤ s → t ≤ u → |I u - I s| ≤ K*|u-s|) : ContinuousOn I (Ici t) := by
  refine (LipschitzOnWith.of_dist_le_mul (K:=⟨K,hK⟩) fun u hu s hs => ?_).continuousOn
  rw [Real.dist_eq,Real.dist_eq]
  exact hI s u hs hu

/-- Constants of the kernel, fixed before the number of particles, the level and the shell. -/
structure Rates (γ A r c l₀ S₀ κ K K₂ C₀ : ℝ) (b : Kernel) : Prop where
  hγ : 0 < γ
  hg : γ ≤ 1
  hA0 : 0 ≤ A
  hA : ∀ θ ∈ Icc (0:ℝ) π, b θ ≤ A
  hb : Angular b
  hr : 1 < r
  hr2 : r ≤ 2
  hc : 0 < c
  hl₀ : 48 ≤ l₀
  hrate : ∀ l, l₀ ≤ l → Escapes γ b l (r*l) (c*l^(γ/2))
  h5 : 5 ≤ S₀
  hS : 8*A*exp (-S₀/2) ≤ c/8
  hκ0 : 0 < κ
  hκ1 : κ ≤ 1/8
  hκ2 : κ ≤ exp (-S₀)/8*(normal (slow 8)).toReal
  hK0 : 0 < K
  hK : ∀ l : ℝ, 1 ≤ l → (∫⁻ z, ENNReal.ofReal (‖z‖^2) ∂slowLaw l) ≤ ENNReal.ofReal K
  hK₂ : 0 < K₂
  hK₂' : (∫⁻ z, ENNReal.ofReal (‖z‖^2) ∂normal) ≤ ENNReal.ofReal K₂
  hC : 1 ≤ C₀

/-- Total budget and final constant. -/
def budgetOf (C₀ K₂ : ℝ) : ℝ := 8*(log C₀+1)+2*K₂+8
def stepConst (A K K₂ C₀ : ℝ) : ℝ := budgetOf C₀ K₂+1+4*((376+72*K)*A*budgetOf C₀ K₂)

/-- The mean information over one unit of time on a thin shell. -/
theorem shell_average {A r c l₀ S₀ κ K K₂ C₀ d B R h δ t : ℝ} {f : ℝ → Gas n → ℝ}
    (inp : CollisionGeometry) (k : Rates γ A r c l₀ S₀ κ K K₂ C₀ b)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hpos : free n (shell n δ) ≠ 0)
    (hR : ∀ l : ℝ, 48 ≤ l → ∀ J : Finset (Idx n), 2*J.card ≤ n+8 → ∀ x,
      hide l J (ref n δ) x ≤ ENNReal.ofReal C₀)
    (hsmall : δ*(2*(Count n)^2*fluxBound n γ d A B C₀) ≤ 1)
    (hd : 0 < d) (hfm : ∀ s, Measurable (f s)) (hfb : ∀ s v, d ≤ f s v ∧ f s v ≤ B)
    (ht : 0 ≤ t) (hh : 0 ≤ h) (hR0 : 0 ≤ R)
    (hmass : ∀ s, t ≤ s → (∫⁻ v, ENNReal.ofReal (f s v) ∂πN n) = 1)
    (hent : ∀ s, t ≤ s → (∫⁻ v, rel (ENNReal.ofReal (f s v)) 1 ∂πN n) ≤ ENNReal.ofReal h)
    (hstep : ∀ s u, 0 ≤ s → s ≤ u → (∀ᵐ v ∂πN n, |f u v - f s v| ≤ R*(u-s)) ∧
        ∀ᵐ v ∂πN n, |f u v - f s v - (u-s)*gasGenerator γ b (f u) v| ≤ R*(u-s)^2)
    {l : ℝ} (hl : l₀ ≤ l) :
    (∀ x : ℝ, l₀ ≤ x → ContinuousOn (fun s => level x δ (f s)) (Ici t)) ∧
    (∫ s in t..(t+1), level l δ (f s)) ≤ stepConst A K K₂ C₀/(κ*c) *
      ((1-r^(-(γ/2)))⁻¹ + (1-r^(-(1:ℝ)))⁻¹) * (l^(-(γ/2))+l^(-(1:ℝ))) * (h+1) := by
  let _ := gas_probability n
  have hlog : 0 ≤ log C₀ := log_nonneg k.hC
  have hN : 2 ≤ Count n := by unfold Count; push_cast; linarith [n.cast_nonneg (α:=ℝ)]
  have hN1 : 0 < Count n-1 := by linarith
  have hB : 0 < B := hd.trans_le ((hfb 0 0).1.trans (hfb 0 0).2)
  let D := 8*(h+log C₀+1)+2*K₂
  have hK₂ := k.hK₂
  have hD0 : 0 ≤ D := by unfold D; positivity
  have hD1 : D ≤ budgetOf C₀ K₂*(h+1) := by
    unfold D budgetOf
    have : 0 ≤ (8*log C₀+8+2*K₂)*h := by positivity
    nlinarith
  have st (x : ℝ) (hx : l₀ ≤ x) (s : ℝ) : Setting n x δ γ d A B C₀ b (f s) :=
    { hc := free_collision inp, hb := k.hb, hA0 := k.hA0, hA := k.hA, hγ := k.hγ.le, hg := k.hg, hδ := hδ,
      hδ1 := hδ1, hpos := hpos, hl := by linarith [k.hl₀], hf := hfm s, hd := hd,
      h1 := fun v => (hfb s v).1, h2 := fun v => (hfb s v).2, hC := k.hC,
      hR := hR x (k.hl₀.trans hx) ∅ (by simp) }
  have hLB : 0 ≤ logBound d B C₀ := logBound_nonneg k.hC
  -- Lipschitz in time
  have lip (x : ℝ) (hx : l₀ ≤ x) (s u : ℝ) (hs : t ≤ s) (hu : t ≤ u) :
      |level x δ (f u) - level x δ (f s)| ≤ R*logBound d B C₀*|u-s| := by
    have key (s u : ℝ) (hs : t ≤ s) (hsu : s ≤ u) :
        |level x δ (f u) - level x δ (f s)| ≤ R*logBound d B C₀*|u-s| := by
      have a1 := (hstep s u (ht.trans hs) hsu).1
      have a2 := (st x hx u).level_close (hfm s) (fun v => (hfb s v).1) (fun v => (hfb s v).2) a1
      have a3 := (st x hx s).level_close (hfm u) (fun v => (hfb u v).1) (fun v => (hfb u v).2)
        (a1.mono fun v hv => by rwa [abs_sub_comm])
      rw [abs_of_nonneg (sub_nonneg.mpr hsu),abs_le]
      constructor <;> linarith
    rcases le_total s u with h | h
    · exact key s u hs h
    · rw [abs_sub_comm (level x δ (f u)),abs_sub_comm u]
      exact key u s hu h
  have hRL : 0 ≤ R*logBound d B C₀ := mul_nonneg hR0 hLB
  have cont (x : ℝ) (hx : l₀ ≤ x) : ContinuousOn (fun s => level x δ (f s)) (Ici t) :=
    lipschitz_cont hRL (lip x hx)
  refine ⟨cont,?_⟩
  have hGm (s : ℝ) : Measurable (lift (n:=n) δ (f s)) := lift_meas δ (hfm s)
  have hGmass (s : ℝ) (hs : t ≤ s) : (∫⁻ x, lift δ (f s) x ∂free n) = 1 :=
    (lift_mean direction_law hpos (hfm s).ennreal_ofReal).trans (hmass s hs)
  -- the budget at each time
  have bud (x : ℝ) (hx : l₀ ≤ x) (s : ℝ) (hs : t ≤ s) : Budget x (lift (n:=n) δ (f s)) D := by
    obtain ⟨hBf,hGB⟩ := lift_finite (n:=n) hpos fun v => (hfb s v).2
    let B' := ENNReal.ofReal B * (free n (shell n δ))⁻¹ + (free n (shell n δ))⁻¹
    have hB' : B' ≠ ∞ := ENNReal.add_ne_top.mpr ⟨hBf,ENNReal.inv_ne_top.mpr hpos⟩
    refine budget_of_reference k.hK₂ k.hK₂' (by linarith [k.hl₀]) (hGm s) (ref_meas n δ) hB'
      (fun y => (hGB y).trans le_self_add) (fun y => (ref_le y).trans le_add_self) k.hC hh
      (hR x (k.hl₀.trans hx)) (hGmass s hs).le (lift_contained hδ1) (fun y hy => ?_) ?_
    · by_contra hn
      have h0 : ref n δ y = 0 := by
        by_contra h0; exact hn (shell_energy hδ1 (ref_ne h0))
      apply hy
      unfold lift
      rw [h0,mul_zero,rel_self]
    · rw [lift_entropy direction_law hpos (hfm s)]
      exact hent s hs
  have lev0 (x s : ℝ) : 0 ≤ level x δ (f s) := ENNReal.toReal_nonneg
  have levD (x : ℝ) (hx : l₀ ≤ x) (s : ℝ) (hs : t ≤ s) : level x δ (f s) ≤ D :=
    ENNReal.toReal_le_of_le_ofReal hD0 ((bud x hx s hs).total ∅ (by simp))
  let u := fun x => ∫ s in t..(t+1), level x δ (f s)
  have hii (x : ℝ) (hx : l₀ ≤ x) : IntervalIntegrable (fun s => level x δ (f s)) volume t (t+1) :=
    ((cont x hx).mono fun y (hy : y ∈ uIcc t (t+1)) => by
      rw [uIcc_of_le (by linarith)] at hy; exact hy.1).intervalIntegrable
  let cn := (Count n-1)⁻¹*(κ*c*Count n)
  have hκ0 := k.hκ0
  have hc := k.hc
  have hcn : κ*c ≤ cn := by
    unfold cn
    rw [inv_mul_eq_div,le_div_iff₀ hN1]
    have : 0 ≤ κ*c := by positivity
    linarith
  have hcn0 : 0 < cn := lt_of_lt_of_le (by positivity) hcn
  have hbO : 0 ≤ budgetOf C₀ K₂ := by unfold budgetOf; positivity
  have hq0 : 0 ≤ (376+72*K)*A := by
    have := k.hK0; have := k.hA0; positivity
  have hSC : 0 ≤ stepConst A K K₂ C₀ := by unfold stepConst; positivity
  have hstepx (x : ℝ) (hx : l₀ ≤ x) : cn*x^(γ/2)*(u x - u (r*x)) ≤
      stepConst A K K₂ C₀*(h+1) + stepConst A K K₂ C₀*x^(γ/2-1)*(h+1) := by
    have hx48 : 48 ≤ x := k.hl₀.trans hx
    have hx0 : 0 < x := by linarith
    have hxr : l₀ ≤ r*x := by nlinarith [k.hr]
    have hxp : 0 < x^(γ/2) := rpow_pos_of_pos hx0 _
    have hxq : 0 < x^(γ/2-1) := rpow_pos_of_pos hx0 _
    have main := time_sum_from (I:=fun s => level x δ (f s)) (J:=fun s => level (r*x) δ (f s))
      (a:=(Count n-1)⁻¹*(κ*(c*x^(γ/2))*Count n)) (E:=drift n x δ γ d A B C₀ K D)
      (K:=R*logBound d B C₀) (t:=t) (by positivity) (lip x hx) (lip (r*x) hxr) (fun s v hs hsv => by
        have := (st x hx v).decay (L:=r*x) (S₀:=S₀) (κ:=κ) (c:=c*x^(γ/2)) (K:=K) (D:=D)
          (τ:=v-s) inp k.hγ (k.hrate x hx) (by positivity) hx48
          (by nlinarith [k.hr]) (by nlinarith [k.hr2]) k.h5 (by
            have := mul_le_mul_of_nonneg_right k.hS hxp.le
            linarith) k.hκ0 k.hκ1 k.hκ2 k.hK0 (k.hK x (by linarith)) hD0
          (bud x hx v (hs.trans hsv)) (hfm s) (fun w => (hfb s w).1) (fun w => (hfb s w).2)
          (sub_nonneg.mpr hsv) (hstep s v (ht.trans hs) hsv).2
        linarith)
    rw [intervalIntegral.integral_sub (hii x hx) (hii (r*x) hxr)] at main
    have e1 : (Count n-1)⁻¹*(κ*(c*x^(γ/2))*Count n) = cn*x^(γ/2) := by unfold cn; ring
    rw [e1] at main
    have hdr : drift n x δ γ d A B C₀ K D ≤ 4*((376+72*K)*A*x^(γ/2-1)*D) + 1 := by
      unfold drift
      rw [inv_mul_eq_div,div_le_iff₀ hN1]
      have a1 : 0 ≤ (376+72*K)*A*x^(γ/2-1)*D := by positivity
      have a2 := mul_le_mul_of_nonneg_left (show Count n ≤ 2*(Count n-1) by linarith) a1
      linarith
    have b1 := levD x hx t le_rfl
    have b2 := lev0 x (t+1)
    have b3 : 4*((376+72*K)*A*x^(γ/2-1)*D) ≤
        4*((376+72*K)*A*budgetOf C₀ K₂)*x^(γ/2-1)*(h+1) := by
      have := mul_le_mul_of_nonneg_left hD1 (show 0 ≤ 4*((376+72*K)*A*x^(γ/2-1)) by positivity)
      linarith
    have b4 : (budgetOf C₀ K₂+1)*(h+1) ≤ stepConst A K K₂ C₀*(h+1) := by
      refine mul_le_mul_of_nonneg_right ?_ (by linarith)
      unfold stepConst
      have : 0 ≤ 4*((376+72*K)*A*budgetOf C₀ K₂) := by positivity
      linarith
    have b5 : 4*((376+72*K)*A*budgetOf C₀ K₂)*x^(γ/2-1)*(h+1) ≤
        stepConst A K K₂ C₀*x^(γ/2-1)*(h+1) := by
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hxq.le) (by linarith)
      unfold stepConst
      linarith
    change cn*x^(γ/2)*((∫ s in t..(t+1), level x δ (f s)) - ∫ s in t..(t+1), level (r*x) δ (f s)) ≤ _
    linarith
  -- high levels
  have hlim : Tendsto u atTop (𝓝 0) := by
    obtain ⟨η,hη,hη'⟩ := top_small n
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hη ?_ ?_
    · exact Eventually.of_forall fun x =>
        intervalIntegral.integral_nonneg (by linarith) fun s _ => lev0 x s
    · filter_upwards [hη',eventually_ge_atTop l₀] with x hx hx0
      have := intervalIntegral.integral_mono_on (a:=t) (b:=t+1) (by linarith) (hii x hx0)
        intervalIntegrable_const (g:=fun _ => η x) fun s hs =>
          hx _ (hGm s) (lift_contained hδ1) (hGmass s hs.1)
      refine this.trans_eq ?_
      rw [intervalIntegral.integral_const,smul_eq_mul]
      ring
  have hl48 : 48 ≤ l := k.hl₀.trans hl
  have fin := level_average (p:=γ/2) (q:=1) k.hr (by linarith [k.hγ]) zero_lt_one hcn0 hSC
    (show 0 ≤ h+1 by linarith) u l (by linarith) (fun x hx => hstepx x (hl.trans hx)) hlim
  refine fin.trans ?_
  have g1 : 0 < 1-r^(-(γ/2)) := sub_pos.mpr (by
    simpa using rpow_lt_rpow_of_exponent_lt k.hr (show -(γ/2) < 0 by linarith [k.hγ]))
  have g2 : 0 < 1-r^(-(1:ℝ)) := sub_pos.mpr (by
    simpa using rpow_lt_rpow_of_exponent_lt k.hr (show -(1:ℝ) < 0 by norm_num))
  have hl0 : 0 < l := by linarith
  have g3 : 0 ≤ l^(-(γ/2))+l^(-(1:ℝ)) := by positivity
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_
    (by positivity)) g3) (by linarith)
  exact div_le_div_of_nonneg_left hSC (by positivity) hcn

end KacRelaxation.Fast
