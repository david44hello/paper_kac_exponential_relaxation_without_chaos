-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.CreatePair
public import KacRelaxation.Proofs.CreateDrift
public import KacRelaxation.Proofs.Effective

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology InnerProductGeometry
open scoped ENNReal

namespace KacRelaxation.Create

variable {s τ e γ : ℝ} {v w : V} {b : Kernel}

/-- The pair inequality used for creation, with constants common to all small τ. -/
def Povzner (γ : ℝ) (b : Kernel) (c : ℝ) (K τ₀ : ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ τ : ℝ, 0 ≤ τ → τ ≤ τ₀ ε → ∃ J : ℝ → ℝ → ℝ,
    (∀ x e, 0 ≤ J x e) ∧
    (∀ x e, 0 ≤ x → x ≤ e → x^(γ/2) * wt (γ/2) τ e ≤ J x e ∧
      J x e ≤ K ε * (1+e)^2 * wt (γ/2) τ e) ∧
    ∀ e, 0 ≤ e → ∀ v w : V, pairMean γ b (wt (γ/2) τ) e v w ≤
      share ε c (K ε) J (wt (γ/2) τ) e (‖v‖^2) (‖w‖^2) +
      share ε c (K ε) J (wt (γ/2) τ) e (‖w‖^2) (‖v‖^2)

lemma norm_half (hγ : 0 ≤ γ) (v : V) : ‖v‖^γ = (‖v‖^2)^(γ/2) := by
  rw [← Real.rpow_two,← Real.rpow_mul (norm_nonneg _)]
  congr 1
  ring

lemma power_linear {x : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) (hx : 0 ≤ x) : x^s ≤ 1+x := by
  calc x^s ≤ (1+x)^s := rpow_le_rpow hx (by linarith) hs
    _ ≤ (1+x)^(1:ℝ) := rpow_le_rpow_of_exponent_le (by linarith) hs1
    _ = _ := rpow_one _

lemma rate_upper (hγ : 0 ≤ γ) (hg : γ ≤ 1) (v w : V) :
    ‖v-w‖^γ ≤ 2*((‖v‖^2)^(γ/2) + (‖w‖^2)^(γ/2)) ∧ ‖v-w‖^γ ≤ 2*(1+(‖v‖^2+‖w‖^2)) := by
  have h := parallelogram_law_with_norm ℝ v w
  have hle : ‖v-w‖^2 ≤ 2*‖v‖^2+2*‖w‖^2 := by nlinarith only [h,sq_nonneg ‖v+w‖]
  have hp : ‖v-w‖^γ ≤ (2*‖v‖^2+2*‖w‖^2)^(γ/2) := by
    rw [norm_half hγ]
    exact rpow_le_rpow (sq_nonneg _) hle (by linarith)
  have h2 : (2:ℝ)^(γ/2) ≤ 2 := by
    simpa using rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ 2 by norm_num)
      (show γ/2 ≤ (1:ℝ) by linarith)
  constructor
  · refine hp.trans ((rpow_add_le_add_rpow (by positivity) (by positivity) (by linarith)
      (by linarith)).trans ?_)
    rw [mul_rpow (by norm_num) (sq_nonneg _),mul_rpow (by norm_num) (sq_nonneg _),← mul_add]
    exact mul_le_mul_of_nonneg_right h2 (by positivity)
  · refine hp.trans ((power_linear (by linarith) (by linarith) (by positivity)).trans ?_)
    linarith

lemma rate_lower (hγ : 0 ≤ γ) (hg : γ ≤ 1) (v w : V) :
    (‖v‖^2)^(γ/2) ≤ ‖v-w‖^γ + (1+‖w‖^2) := by
  have h : ‖v‖^γ ≤ ‖v-w‖^γ + ‖w‖^γ := by
    refine le_trans (rpow_le_rpow (norm_nonneg _) (?_ : ‖v‖ ≤ ‖v-w‖+‖w‖) hγ)
      (rpow_add_le_add_rpow (norm_nonneg _) (norm_nonneg _) hγ hg)
    simpa using norm_add_le (v-w) w
  rw [norm_half hγ v,norm_half hγ w] at h
  linarith only [h,power_linear (s:=γ/2) (by linarith) (by linarith) (sq_nonneg ‖w‖)]

/-- For a bounded kernel the inequality has no hot and cold cases. -/
theorem cut_povzner (h : CollisionGeometry) (hb : Cutoff b) (hγ : 0 < γ) (hg : γ ≤ 1) :
    ∃ (c : ℝ) (K : ℝ → ℝ), 0 < c ∧ (∀ ε, 0 < ε → 0 ≤ K ε) ∧
      Povzner γ b c K (fun _ => 1) := by
  let _ := angle_probability
  obtain ⟨A,hA,ha⟩ := hb.bound
  let c := effective b
  have hc : 0 < c := effective_pos hb
  let s := γ/2
  have hs : 0 < s := by unfold s; linarith
  have hs1 : s ≤ 1 := by unfold s; linarith
  let K := fun ε => 1 + 4*A*exp (8*A/ε/s) + c
  have hK (ε : ℝ) : 0 ≤ K ε := by unfold K; positivity
  refine ⟨c,K,hc,fun ε _ => hK ε,?_⟩
  intro ε hε τ hτ _
  let ψ := wt s τ
  have hψ (u : ℝ) : 0 < ψ u := wt_pos ..
  refine ⟨fun x e => |x|^s * ψ e,fun x e => mul_nonneg (rpow_nonneg (abs_nonneg _) _) (hψ e).le,
    ?_,?_⟩
  · intro x e hx hxe
    dsimp only
    rw [abs_of_nonneg hx]
    refine ⟨le_rfl,mul_le_mul_of_nonneg_right ?_ (hψ e).le⟩
    have h1 := power_linear hs.le hs1 hx
    have h2 : 1+x ≤ (1+e)^2 := by nlinarith
    have h3 : 1 ≤ K ε := by
      have : 0 ≤ 4*A*exp (8*A/ε/s) := by positivity
      unfold K
      linarith
    exact (h1.trans h2).trans (le_mul_of_one_le_left (sq_nonneg _) h3)
  intro e he v w
  let x := ‖v‖^2
  let y := ‖w‖^2
  have hx : 0 ≤ x := sq_nonneg _
  have hy : 0 ≤ y := sq_nonneg _
  let E := e+(x+y)
  let q := ‖v-w‖^γ
  have hq : 0 ≤ q := rpow_nonneg (norm_nonneg _) _
  -- split production and loss
  let P := fun u => ψ (e+‖post v w u‖^2) + ψ (e+‖post v w (-u)‖^2)
  have hPm : Measurable P := by unfold P ψ wt post; fun_prop
  have hP0 (u : V) : 0 ≤ P u := (add_pos (hψ _) (hψ _)).le
  have hPb : ∀ᵐ u ∂angular, P u ≤ 2*ψ E := by
    filter_upwards [angular_unit] with u hu
    have hp := post_energy v w u hu
    have h1 : ψ (e+‖post v w u‖^2) ≤ ψ E := wt_mono hs.le hτ (by positivity)
      (by unfold E x y; linarith [sq_nonneg ‖post v w (-u)‖])
    have h2 : ψ (e+‖post v w (-u)‖^2) ≤ ψ E := wt_mono hs.le hτ (by positivity)
      (by unfold E x y; linarith [sq_nonneg ‖post v w u‖])
    unfold P
    linarith
  have hPi : Integrable P angular := (integrable_const (2*ψ E)).mono' hPm.aestronglyMeasurable
    (hPb.mono fun u hu => by rwa [Real.norm_eq_abs,abs_of_nonneg (hP0 u)])
  have hrm : Measurable (fun u => rate γ b v w u) :=
    measurable_const.mul (hb.1.1.comp (angle_fixed_measurable _))
  have hd (u : V) : angle (v-w) u ∈ Icc (0:ℝ) π := ⟨angle_nonneg ..,angle_le_pi ..⟩
  have hr0 (u : V) : 0 ≤ rate γ b v w u := mul_nonneg hq (hb.1.2 _ (hd u))
  have hrA (u : V) : rate γ b v w u ≤ q*A := mul_le_mul_of_nonneg_left (ha _ (hd u)) hq
  have hri : Integrable (fun u => rate γ b v w u) angular :=
    (integrable_const (q*A)).mono' hrm.aestronglyMeasurable
      (ae_of_all _ fun u => by rw [Real.norm_eq_abs,abs_of_nonneg (hr0 u)]; exact hrA u)
  have hrp : Integrable (fun u => rate γ b v w u * P u) angular :=
    (hPi.const_mul (q*A)).mono' (hrm.mul hPm).aestronglyMeasurable
      (ae_of_all _ fun u => by
        rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hr0 u) (hP0 u))]
        exact mul_le_mul_of_nonneg_right (hrA u) (hP0 u))
  have hsplit : pairMean γ b ψ e v w =
      (∫ u, rate γ b v w u * P u ∂angular) - (∫ u, rate γ b v w u ∂angular) * (ψ (e+x) + ψ (e+y)) := by
    rw [← integral_mul_const,← integral_sub hrp (hri.mul_const _)]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    unfold P pairChange
    ring
  have hrate : c*q ≤ ∫ u, rate γ b v w u ∂angular := by
    by_cases hvw : v-w = 0
    · have hz : q = 0 := by unfold q; rw [hvw,norm_zero,zero_rpow hγ.ne']
      rw [hz,mul_zero]
      exact integral_nonneg hr0
    · have hh := effective_identity h hb hvw
      change _ = c at hh
      rw [← hh,mul_comm]
      unfold rate
      rw [integral_const_mul]
      refine mul_le_mul_of_nonneg_left (integral_mono (fraction_integrable hb _) ?_ fun u => ?_) hq
      · exact (integrable_const A).mono' (hb.1.1.comp (angle_fixed_measurable _)).aestronglyMeasurable
          (ae_of_all _ fun u => by
            rw [Real.norm_eq_abs,abs_of_nonneg (hb.1.2 _ (hd u))]
            exact ha _ (hd u))
      · exact mul_le_of_le_one_right (hb.1.2 _ (hd u)) ((fraction_bounds _).2.1.trans (by norm_num))
  have hgain₀ : (∫ u, rate γ b v w u * P u ∂angular) ≤ q*A*∫ u, P u ∂angular := by
    rw [← integral_const_mul]
    exact integral_mono hrp (hPi.const_mul _) fun u => mul_le_mul_of_nonneg_right (hrA u) (hP0 u)
  obtain ⟨hq₁,hq₂⟩ := rate_upper hγ.le hg v w
  change q ≤ 2*(x^s+y^s) at hq₁
  change q ≤ 2*(1+(x+y)) at hq₂
  have hxs : 0 ≤ x^s := rpow_nonneg hx _
  have hys : 0 ≤ y^s := rpow_nonneg hy _
  have hmean : (∫ u, P u ∂angular) ≤ 2*ψ E := by
    simpa using integral_mono_ae hPi (integrable_const (2*ψ E)) hPb
  let ρ := (x+y) * slope s τ E
  have hgain : (∫ u, rate γ b v w u * P u ∂angular) ≤
      ε*(x^s+y^s)*ψ E + 4*A*exp (8*A/ε/s)*(1+(x+y))*ψ e := by
    refine hgain₀.trans ?_
    have hle : 0 ≤ ε*(x^s+y^s)*ψ E := by have := (hψ E).le; positivity
    have hle' : 0 ≤ 4*A*exp (8*A/ε/s)*(1+(x+y))*ψ e := by have := (hψ e).le; positivity
    by_cases hvw : v = w
    · have hz : q = 0 := by unfold q; rw [hvw,sub_self,norm_zero,zero_rpow hγ.ne']
      rw [hz,zero_mul,zero_mul]
      exact add_nonneg hle hle'
    by_cases hρ : 8*A/ε ≤ ρ
    · have hρ0 : 0 < ρ := lt_of_lt_of_le (by positivity) hρ
      have hm : (∫ u, P u ∂angular) ≤ 4/ρ*ψ E := gain_mean h hs.le hs1 hτ he hvw hρ0
      have h4 : 4/ρ ≤ ε/(2*A) := by
        rw [div_le_iff₀ (by positivity)] at hρ
        rw [div_le_div_iff₀ hρ0 (by positivity)]
        linarith only [hρ]
      have h5 : (∫ u, P u ∂angular) ≤ ε/(2*A)*ψ E :=
        hm.trans (mul_le_mul_of_nonneg_right h4 (hψ E).le)
      calc
        _ ≤ (2*(x^s+y^s))*A*(ε/(2*A)*ψ E) := mul_le_mul (mul_le_mul_of_nonneg_right hq₁ hA.le) h5
          (integral_nonneg hP0) (by positivity)
        _ = ε*(x^s+y^s)*ψ E := by field_simp
        _ ≤ _ := le_add_of_nonneg_right hle'
    · have hh : ψ E ≤ exp (8*A/ε/s)*ψ e := by
        refine (wt_cold hs hs1 hτ he (by unfold E; linarith : e ≤ E)).trans
          (mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) (hψ e).le)
        rw [show E-e = x+y by unfold E; ring]
        exact div_le_div_of_nonneg_right (le_of_not_ge hρ) hs.le
      calc
        _ ≤ (2*(1+(x+y)))*A*(2*(exp (8*A/ε/s)*ψ e)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hq₂ hA.le)
            (hmean.trans (mul_le_mul_of_nonneg_left hh zero_le_two)) (integral_nonneg hP0)
            (by positivity)
        _ = 4*A*exp (8*A/ε/s)*(1+(x+y))*ψ e := by ring
        _ ≤ _ := le_add_of_nonneg_left hle
  have hl₁ := rate_lower hγ.le hg v w
  have hl₂ := rate_lower hγ.le hg w v
  rw [norm_sub_rev w v] at hl₂
  change x^s ≤ q+(1+y) at hl₁
  change y^s ≤ q+(1+x) at hl₂
  have hloss := mul_le_mul_of_nonneg_right hrate (add_pos (hψ (e+x)) (hψ (e+y))).le
  have hl₁' := mul_le_mul_of_nonneg_left hl₁ (mul_nonneg hc.le (hψ (e+x)).le)
  have hl₂' := mul_le_mul_of_nonneg_left hl₂ (mul_nonneg hc.le (hψ (e+y)).le)
  change pairMean γ b ψ e v w ≤ share ε c (K ε) (fun x e => |x|^s * ψ e) ψ e x y +
    share ε c (K ε) (fun x e => |x|^s * ψ e) ψ e y x
  rw [hsplit]
  simp only [share,abs_of_nonneg hx,abs_of_nonneg hy]
  rw [show e+x+y = E by unfold E; ring,show e+y+x = E by unfold E; ring]
  have hKe : K ε = 1 + 4*A*exp (8*A/ε/s) + c := rfl
  have z₁ : 0 ≤ ε*(1+y)*(x^s*ψ (e+x)) := by have := (hψ (e+x)).le; positivity
  have z₂ : 0 ≤ ε*(1+x)*(y^s*ψ (e+y)) := by have := (hψ (e+y)).le; positivity
  let D := 4*A*exp (8*A/ε/s)
  have hD : 0 ≤ D := by unfold D; positivity
  have z₃ : 0 ≤ (1+D)*(1+y)*ψ (e+x) := by have := (hψ (e+x)).le; positivity
  have z₄ : 0 ≤ (1+D)*(1+x)*ψ (e+y) := by have := (hψ (e+y)).le; positivity
  have z₅ : 0 ≤ (1+c)*((1+x)+(1+y))*ψ e := by have := (hψ e).le; positivity
  have z₆ : 0 ≤ D*ψ e := mul_nonneg hD (hψ e).le
  rw [hKe]
  change _ ≤ ε * (x^s*ψ E) + (1+D+c)*(1+x)*ψ e + ((-c+ε*(1+y))*(x^s*ψ (e+x)) + (1+D+c)*(1+y)*ψ (e+x)) +
    (ε * (y^s*ψ E) + (1+D+c)*(1+y)*ψ e + ((-c+ε*(1+x))*(y^s*ψ (e+y)) + (1+D+c)*(1+x)*ψ (e+y)))
  change _ ≤ ε*(x^s+y^s)*ψ E + D*(1+(x+y))*ψ e at hgain
  linarith only [hgain,hloss,hl₁',hl₂',z₁,z₂,z₃,z₄,z₅,z₆]

end KacRelaxation.Create
