-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.CreateHot

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology InnerProductGeometry

namespace KacRelaxation.Create

variable {b : Kernel} {M₁ g₀ r₀ γ s τ e ε A₀ B₀ Y₀ c K : ℝ}

/-- Production of the weight by a particle with the energy `x` in a group with the energy `e`. -/
def output (b : Kernel) (s τ x e : ℝ) := |x|^s*(1+gain b (x*slope s τ e))*wt s τ e

lemma output_nonneg (hb : Cutoff b) (s τ x e : ℝ) : 0 ≤ output b s τ x e := by
  have := gain_nonneg hb (x*slope s τ e)
  have := (wt_pos s τ e).le
  unfold output
  positivity

lemma output_bounds (hb : Tame b M₁ g₀ r₀) (hM : 0 ≤ M₁) (hs : 0 ≤ s) (hs1 : s ≤ 1) (hτ : 0 ≤ τ)
    (hτ1 : τ ≤ 1) {x : ℝ} (hx : 0 ≤ x) (hxe : x ≤ e) :
    x^s*wt s τ e ≤ output b s τ x e ∧ output b s τ x e ≤ (1+M₁)*(1+e)^2*wt s τ e := by
  have he := hx.trans hxe
  have hg := gain_nonneg hb.cut (x*slope s τ e)
  have hW := (wt_pos s τ e).le
  have hxs : 0 ≤ x^s := rpow_nonneg hx _
  have hl := slope_nonneg hs hτ he
  have hl1 := (slope_le hs hs1 hτ he).trans hτ1
  have h1 : gain b (x*slope s τ e) ≤ e*M₁ := by
    refine (gain_upper hb.cut _).trans ?_
    rw [abs_of_nonneg (by positivity)]
    refine mul_le_mul ?_ hb.upper (effective_pos hb.cut).le he
    calc x*slope s τ e ≤ e*1 := mul_le_mul hxe hl1 hl he
      _ = e := mul_one e
  have h2 : x^s ≤ 1+e := (power_linear hs hs1 hx).trans (by linarith)
  unfold output
  rw [abs_of_nonneg hx]
  refine ⟨mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hxs (by linarith)) hW,
    mul_le_mul_of_nonneg_right ?_ hW⟩
  calc x^s*(1+gain b (x*slope s τ e)) ≤ (1+e)*(1+e*M₁) :=
        mul_le_mul h2 (by linarith) (by linarith) (by linarith)
    _ ≤ (1+M₁)*(1+e)^2 := by
      have : 0 ≤ e*(1+e) := by positivity
      have : 0 ≤ M₁*(1+e) := by positivity
      linarith

def coldRate (s A₀ : ℝ) := 2*quad s A₀*exp (quad s A₀)*exp (A₀/s)
def midRate (s B₀ : ℝ) := 8*B₀*exp (8*B₀)+exp (B₀/s)

set_option maxHeartbeats 1600000 in
/-- The pair inequality, for a pair ordered by energy. No constant depends on the kernel itself. -/
theorem ordered_pair (h : CollisionGeometry) (hγ : 0 < γ) (hg : γ ≤ 1) (hs : s = γ/2)
    (hb : Tame b M₁ g₀ r₀) (hM : 0 < M₁) (hg₀ : 0 < g₀) (hr₀ : 0 < r₀)
    (hε : 0 < ε) (hB : 32 ≤ B₀) (hA : 17*B₀ ≤ A₀)
    (hfar : ∀ Y, B₀ ≤ Y → 4*(24*Y*exp (-(2*Y/5)) + 2*(32*π/√Y/r₀)) ≤ ε)
    (hslow : ∀ ρ, A₀ ≤ ρ → 4*(3*quad s ρ*exp (-(ρ/5))*M₁) ≤ ε)
    (hc : c = g₀/(8*(1+g₀))) (hY₀ : ε*Y₀ = c+4*midRate s B₀)
    (hK : K = 2*coldRate s A₀*M₁ + c*(1+A₀*M₁)*exp (A₀/s) + c*(1+M₁) + (1+M₁))
    (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1) (hτY : 16*(Y₀*τ) ≤ 1) (he : 0 ≤ e) {v w : V}
    (hvw : ‖w‖^2 ≤ ‖v‖^2) :
    pairMean γ b (wt s τ) e v w ≤
      share ε c K (output b s τ) (wt s τ) e (‖v‖^2) (‖w‖^2) +
      share ε c K (output b s τ) (wt s τ) e (‖w‖^2) (‖v‖^2) := by
  have hs0 : 0 < s := by linarith
  have hs1 : s ≤ 1 := by linarith
  let x := ‖v‖^2
  let y := ‖w‖^2
  have hy : 0 ≤ y := sq_nonneg _
  change y ≤ x at hvw
  have hx : 0 ≤ x := hy.trans hvw
  let q := ‖v-w‖^γ
  have hq : 0 ≤ q := rpow_nonneg (norm_nonneg _) _
  let W := wt s τ
  have hW (u : ℝ) : 0 < W u := wt_pos ..
  have hWc : Continuous W := by
    unfold W wt
    exact ((continuous_const.add (continuous_const.mul continuous_id)).rpow_const
      fun _ => Or.inr hs0.le).rexp
  let E := e+(x+y)
  let l := slope s τ E
  let ρ := (x+y)*l
  have hl : 0 ≤ l := slope_nonneg hs0.le hτ (by unfold E; linarith)
  have hρ0 : 0 ≤ ρ := by unfold ρ; positivity
  have heff : 0 < effective b := effective_pos hb.cut
  have hc0 : 0 < c := by rw [hc]; positivity
  have hmid : 0 < midRate s B₀ := by unfold midRate; positivity
  have hY₀0 : 0 < Y₀ := by
    by_contra hn
    have := mul_nonpos_of_nonneg_of_nonpos hε.le (not_lt.mp hn)
    linarith
  have hA0 : 0 < A₀ := by linarith
  have hcold0 : 0 ≤ coldRate s A₀ := by
    have := quad_nonneg hs0 hA0.le
    unfold coldRate; positivity
  have hK1 : 0 ≤ 2*coldRate s A₀*M₁ := by positivity
  have hK2 : 0 ≤ c*(1+A₀*M₁)*exp (A₀/s) := by positivity
  have hK3 : 0 ≤ c*(1+M₁) := by positivity
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  -- the terms of the right side
  let J := output b s τ
  have hJ (x e : ℝ) : 0 ≤ J x e := output_nonneg hb.cut ..
  have hJval (x u : ℝ) (hx : 0 ≤ x) : J x u = x^s*(1+gain b (x*slope s τ u))*W u := by
    change |x|^s*_*_ = _
    rw [abs_of_nonneg hx]
  have hxs : 0 ≤ x^s := rpow_nonneg hx _
  have hys : 0 ≤ y^s := rpow_nonneg hy _
  have hyx : y^s ≤ x^s := rpow_le_rpow hy hvw hs0.le
  obtain ⟨hq₁,hq₂⟩ := rate_upper hγ.le hg v w
  rw [← hs] at hq₁
  change q ≤ 2*(x^s+y^s) at hq₁
  change q ≤ 2*(1+(x+y)) at hq₂
  have hq4 : q ≤ 4*x^s := by linarith
  have hright : share ε c K J W e x y + share ε c K J W e y x =
      ε*J x E + ε*J y E + K*(1+x)*W e + K*(1+y)*W e +
      ((ε*(1+y)-c)*J x (e+x) + K*(1+y)*W (e+x)) +
      ((ε*(1+x)-c)*J y (e+y) + K*(1+x)*W (e+y)) := by
    unfold share
    rw [show e+x+y = E by unfold E; ring,show e+y+x = E by unfold E; ring]
    ring
  change pairMean γ b W e v w ≤ share ε c K J W e x y + share ε c K J W e y x
  rw [hright]
  have t₁ : 0 ≤ ε*J x E := mul_nonneg hε.le (hJ _ _)
  have t₂ : 0 ≤ ε*J y E := mul_nonneg hε.le (hJ _ _)
  have t₃ : 0 ≤ K*(1+x)*W e := by have := (hW e).le; positivity
  have t₄ : 0 ≤ K*(1+y)*W e := by have := (hW e).le; positivity
  have t₅ : 0 ≤ K*(1+y)*W (e+x) := by have := (hW (e+x)).le; positivity
  have t₆ : 0 ≤ K*(1+x)*W (e+y) := by have := (hW (e+y)).le; positivity
  have t₇ : 0 ≤ ε*(1+y)*J x (e+x) := by have := hJ x (e+x); positivity
  have t₈ : 0 ≤ ε*(1+x)*J y (e+y) := by have := hJ y (e+y); positivity
  rcases le_or_gt ρ A₀ with hρ | hρ
  · -- cold pairs
    have hE : W E ≤ exp (A₀/s)*W e := by
      refine (wt_cold hs0 hs1 hτ he (by unfold E; linarith : e ≤ E)).trans
        (mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) (hW e).le)
      rw [show E-e = x+y by unfold E; ring]
      exact div_le_div_of_nonneg_right hρ hs0.le
    have hmain := pair_bound (e:=e) (v:=v) (w:=w) h hb.cut hγ hWc 0 (coldRate s A₀*W e) 0 0 0 0
      (by
        intro δ z θ hδ h0 h1 h2 h3 h4
        have := cold_change hs0 hs1 hτ he hy hvw h0 h1 (sharp_weak h0 hx hy h2) h3 h4 hρ
        rw [← hδ]
        change _ ≤ δ*coldRate s A₀*W e at this
        change balanced W e x y δ z ≤ _
        linarith only [this])
    have h1 : q*(0*gain b 0 + coldRate s A₀*W e*effective b + 0*angleMean b (rare 0 0)) ≤
        2*(1+(x+y))*(coldRate s A₀*W e*M₁) := by
      rw [zero_mul,zero_mul,zero_add,add_zero]
      have := (hW e).le
      exact mul_le_mul hq₂ (mul_le_mul_of_nonneg_left hb.upper (by positivity)) (by positivity)
        (by positivity)
    have hJb (r : ℝ) (hr : 0 ≤ r) (hrS : r ≤ x+y) :
        c*J r (e+r) ≤ (1+r)*(c*(1+A₀*M₁)*exp (A₀/s)*W e) := by
      have a1 : r*slope s τ (e+r) ≤ A₀ := (slope_move hs0.le hτ he hr hrS).trans hρ
      have a0 : 0 ≤ r*slope s τ (e+r) :=
        mul_nonneg hr (slope_nonneg hs0.le hτ (by linarith))
      have a2 : gain b (r*slope s τ (e+r)) ≤ A₀*M₁ := by
        refine (gain_upper hb.cut _).trans ?_
        rw [abs_of_nonneg a0]
        exact mul_le_mul a1 hb.upper heff.le hA0.le
      have a3 : W (e+r) ≤ exp (A₀/s)*W e :=
        (wt_mono hs0.le hτ (by linarith) (by unfold E; linarith)).trans hE
      have a4 := power_linear hs0.le hs1 hr
      have a5 := gain_nonneg hb.cut (r*slope s τ (e+r))
      rw [hJval r _ hr]
      have a6 : r^s*(1+gain b (r*slope s τ (e+r)))*W (e+r) ≤
          (1+r)*(1+A₀*M₁)*(exp (A₀/s)*W e) :=
        mul_le_mul (mul_le_mul a4 (by linarith) (by linarith) (by linarith)) a3 (hW _).le
          (by positivity)
      have := mul_le_mul_of_nonneg_left a6 hc0.le
      linarith only [this]
    have j1 := hJb x hx (by linarith)
    have j2 := hJb y hy (by linarith)
    have hKW : (2*coldRate s A₀*M₁ + c*(1+A₀*M₁)*exp (A₀/s))*W e ≤ K*W e :=
      mul_le_mul_of_nonneg_right (by rw [hK]; linarith) (hW e).le
    have k1 := mul_le_mul_of_nonneg_left hKW (show 0 ≤ 1+x by linarith)
    have k2 := mul_le_mul_of_nonneg_left hKW (show 0 ≤ 1+y by linarith)
    have hm2 := hmain.trans h1
    have t₉ : 0 ≤ coldRate s A₀*W e*M₁ := by have := (hW e).le; positivity
    linarith only [hm2,j1,j2,k1,k2,t₁,t₂,t₅,t₆,t₇,t₈,t₉]
  -- hot pairs
  let S := 3*quad s ρ*exp (-(ρ/5))
  have hS0 : 0 ≤ S := by
    have := quad_nonneg hs0 hρ0
    unfold S; positivity
  have hS : 4*(S*M₁) ≤ ε := hslow ρ hρ.le
  have hl0 : 0 < l := by
    rcases hl.eq_or_lt with h0 | h0
    · have : ρ = 0 := by unfold ρ; rw [← h0,mul_zero]
      linarith
    · exact h0
  have hJE : J x E = x^s*(1+gain b (x*l))*W E := hJval x E hx
  have hslowpart : q*(S*W E*effective b) ≤ ε*(x^s*W E) := by
    have h1 := (hW E).le
    calc q*(S*W E*effective b) ≤ 4*x^s*(S*W E*M₁) :=
          mul_le_mul hq4 (mul_le_mul_of_nonneg_left hb.upper (by positivity)) (by positivity)
            (by positivity)
      _ = 4*(S*M₁)*(x^s*W E) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hS (by positivity)
  rcases le_or_gt (y*l) B₀ with hYB | hYB
  · -- one hot particle
    have h16 : 16*y ≤ x := by
      by_contra hn
      have := mul_lt_mul_of_pos_right (not_le.mp hn) hl0
      have h2 : ρ = x*l+y*l := by unfold ρ; ring
      linarith
    let r := x*slope s τ (e+x)
    have hr1 : 1 ≤ r := by
      have h2 : ρ = x*l+y*l := by unfold ρ; ring
      have h3 : x*l ≤ r := mul_le_mul_of_nonneg_left
        (slope_anti hs0.le hs1 hτ (by linarith) (by unfold E; linarith)) hx
      linarith
    let G := gain b r
    have hG : g₀ ≤ G := hb.lower.trans (gain_lower hb.cut hr1)
    have hG0 : 0 < G := lt_of_lt_of_le hg₀ hG
    have hJx : J x (e+x) = x^s*(1+G)*W (e+x) := hJval x _ hx
    have hslowE : ε*(x^s*W E) ≤ ε*J x E := by
      rw [hJE]
      have h1 := gain_nonneg hb.cut (x*l)
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right hxs (by linarith)) (hW E).le) hε.le
    have slow {δ z : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1/2) (h2 : z^2 ≤ 4*δ*(1-δ)*x*y)
        (h4 : |z| ≤ y+δ*(x-y)) := slow_change (s:=s) (τ:=τ) (e:=e) hs0 hs1 hτ he hy hvw h0
          (sharp_weak h0 hx hy h2) h4 (keep_fast h1 hy h16 h2)
    have hcut {δ θ : ℝ} (hδ : δ = fraction θ) : min 1 (δ*(x*slope s τ (e+x))) = cut r θ := by
      unfold cut
      rw [hδ,abs_of_nonneg (by linarith : 0 ≤ r)]
    rcases le_or_gt y Y₀ with hyY | hyY
    · -- the loss
      have hyτ : 16*(y*τ) ≤ 1 := by linarith [mul_le_mul_of_nonneg_right hyY hτ]
      have hmain := pair_bound (e:=e) (v:=v) (w:=w) h hb.cut hγ hWc (-(W (e+x)/4)) (S*W E) 0 r 0 0
        (by
          intro δ z θ hδ h0 h1 h2 h3 h4
          have a1 := slow h0 h1 h2 h4
          have a2 := fast_loss hs0 hs1 hτ he hy h16 h0 (sharp_weak h0 hx hy h2) h3 hyτ
          rw [hcut hδ] at a2
          rw [← hδ]
          change _ ≤ δ*S*W E at a1
          change _ ≤ -(cut r θ/4)*W (e+x) at a2
          change balanced W e x y δ z ≤ _
          unfold balanced
          linarith only [a1,a2])
      have hqx : x^s/2 ≤ q := by
        have n1 : ‖w‖ ≤ ‖v‖/4 := by
          refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
          change 16*‖w‖^2 ≤ ‖v‖^2 at h16
          linarith
        have n2 : ‖v‖/2 ≤ ‖v-w‖ := by
          have := norm_sub_norm_le v w
          have := norm_nonneg v
          linarith
        have n3 := rpow_le_rpow (by positivity) n2 hγ.le
        have n4 : ‖v‖^γ = x^s := by rw [norm_half hγ.le,← hs]
        have n5 : (1:ℝ)/2 ≤ (1/2)^γ := by
          simpa using rpow_le_rpow_of_exponent_ge (show (0:ℝ) < 1/2 by norm_num) (by norm_num) hg
        rw [div_eq_mul_one_div,mul_rpow (norm_nonneg _) (by norm_num),n4] at n3
        exact (by linarith [mul_le_mul_of_nonneg_left n5 hxs] : x^s/2 ≤ x^s*(1/2)^γ).trans n3
      have hcG : c*(1+G) ≤ G/8 := by
        rw [hc,div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      have f1 : c*J x (e+x) ≤ q*(W (e+x)/4*G) := by
        rw [hJx]
        have a1 := mul_le_mul_of_nonneg_right hcG (mul_nonneg hxs (hW (e+x)).le)
        have a2 := mul_le_mul_of_nonneg_right hqx
          (show 0 ≤ W (e+x)/4*G by have := (hW (e+x)).le; positivity)
        linarith only [a1,a2]
      have f2 : c*J y (e+y) ≤ K*(1+x)*W (e+y) := by
        rw [hJval y _ hy]
        have hyl0 : 0 ≤ y*slope s τ (e+y) :=
          mul_nonneg hy (slope_nonneg hs0.le hτ (by linarith))
        have hyl : y*slope s τ (e+y) ≤ 1 := by
          have := mul_le_mul_of_nonneg_left (slope_le hs0.le hs1 hτ (by linarith : 0 ≤ e+y)) hy
          have := mul_nonneg hy hτ
          linarith
        have a1 : gain b (y*slope s τ (e+y)) ≤ M₁ := by
          refine (gain_upper hb.cut _).trans ?_
          rw [abs_of_nonneg hyl0]
          exact (mul_le_of_le_one_left heff.le hyl).trans hb.upper
        have a2 : y^s ≤ 1+x := (power_linear hs0.le hs1 hy).trans (by linarith)
        have a3 := gain_nonneg hb.cut (y*slope s τ (e+y))
        have a4 : y^s*(1+gain b (y*slope s τ (e+y))) ≤ (1+x)*(1+M₁) :=
          mul_le_mul a2 (by linarith) (by linarith) (by linarith)
        have a5 := mul_le_mul_of_nonneg_right a4 (hW (e+y)).le
        have a6 := mul_le_mul_of_nonneg_left a5 hc0.le
        have a7 : c*(1+M₁) ≤ K := by rw [hK]; linarith
        have a8 := mul_le_mul_of_nonneg_right a7
          (show 0 ≤ (1+x)*W (e+y) by have := (hW (e+y)).le; positivity)
        linarith only [a6,a8]
      change _ ≤ q*(-(W (e+x)/4)*G + S*W E*effective b + 0*angleMean b (rare 0 0)) at hmain
      linarith only [hmain,f1,f2,hslowpart,hslowE,t₂,t₃,t₄,t₅,t₇,t₈]
    · -- a partner of moderate energy
      have hbig (u : ℝ) (hu : Y₀ < u) : c+4*midRate s B₀ ≤ ε*(1+u) := by
        have := mul_le_mul_of_nonneg_left hu.le hε.le
        linarith
      have hmain := pair_bound (e:=e) (v:=v) (w:=w) h hb.cut hγ hWc (midRate s B₀*W (e+x)) (S*W E)
        0 r 0 0
        (by
          intro δ z θ hδ h0 h1 h2 h3 h4
          have a1 := slow h0 h1 h2 h4
          have a2 := fast_mid hs0 hs1 hτ he hy hvw h0 (sharp_weak h0 hx hy h2) h3 h4 hYB
          rw [hcut hδ] at a2
          rw [← hδ]
          change _ ≤ δ*S*W E at a1
          change _ ≤ midRate s B₀*cut r θ*W (e+x) at a2
          change balanced W e x y δ z ≤ _
          unfold balanced
          linarith only [a1,a2])
      have f1 : q*(midRate s B₀*W (e+x)*G) ≤ 4*midRate s B₀*J x (e+x) := by
        rw [hJx]
        have a0 := (hW (e+x)).le
        have a1 := mul_le_mul_of_nonneg_right hq4
          (show 0 ≤ midRate s B₀*W (e+x)*G by positivity)
        have a2 : 0 ≤ 4*midRate s B₀*(x^s*W (e+x)) := by positivity
        linarith only [a1,a2]
      have f2 := mul_le_mul_of_nonneg_right (hbig y hyY) (hJ x (e+x))
      have f3 := mul_le_mul_of_nonneg_right (hbig x (lt_of_lt_of_le hyY hvw)) (hJ y (e+y))
      have f4 : 0 ≤ 4*midRate s B₀*J y (e+y) := by have := hJ y (e+y); positivity
      change _ ≤ q*(midRate s B₀*W (e+x)*G + S*W E*effective b + 0*angleMean b (rare 0 0)) at hmain
      linarith only [hmain,f1,f2,f3,f4,hslowpart,hslowE,t₂,t₃,t₄,t₅,t₆]
  -- two hot particles
  let X := x*l
  let Y := y*l
  change B₀ < Y at hYB
  have hXY : Y ≤ X := mul_le_mul_of_nonneg_right hvw hl
  have hY32 : 32 ≤ Y := hB.trans hYB.le
  have hX0 : 0 < X := by linarith
  let P := 24*Y*exp (-(2*Y/5))
  have hP0 : 0 ≤ P := by unfold P; positivity
  have hlY : y ≤ Y₀ → False := fun hn => by
    have h1 : l ≤ τ := slope_le hs0.le hs1 hτ (by unfold E; linarith)
    have h2 : Y ≤ Y₀*τ := mul_le_mul hn h1 hl hY₀0.le
    linarith
  have hyY : Y₀ < y := lt_of_not_ge hlY
  have hmain := pair_bound (e:=e) (v:=v) (w:=w) h hb.cut hγ hWc (P*W E) (S*W E) (2*W E) X X Y
    (by
      intro δ z θ hδ h0 h1 h2 h3 h4
      have hz := sharp_weak h0 hx hy h2
      have hcut : min 1 (δ*(x*slope s τ (e+(x+y)))) = cut X θ := by
        unfold cut
        rw [hδ,abs_of_pos hX0]
      have p1 : 0 ≤ P*W E*cut X θ := by
        have := cut_nonneg X θ
        have := (hW E).le
        positivity
      have p2 : 0 ≤ S*W E*δ := by have := (hW E).le; positivity
      have p3 : 0 ≤ 2*W E*rare X Y θ := by
        have := rare_nonneg X Y θ
        have := (hW E).le
        positivity
      rw [← hδ]
      change balanced W e x y δ z ≤ _
      by_cases hd : Y/16 < δ*X
      · have a1 := far_large hs0 hs1 hτ he hy hvw h0 h1 h2
        have a2 : rare X Y θ = exp (-(rest X Y δ)^2) := by
          unfold rare
          rw [← hδ,ite_eq_left hd]
        change _ ≤ 2*exp (-(rest X Y δ)^2)*W E at a1
        rw [← a2] at a1
        linarith only [a1,p1,p2]
      · have h16 : 16*(δ*x) ≤ y := by
          by_contra hn
          have := mul_lt_mul_of_pos_right (not_le.mp hn) hl0
          apply hd
          change y*l/16 < δ*(x*l)
          linarith
        obtain ⟨k1,k2⟩ := keep_both h0 hy hvw h16 hz
        have a1 := slow_change (s:=s) (τ:=τ) (e:=e) hs0 hs1 hτ he hy hvw h0 hz h4 k1
        have a2 := fast_far (s:=s) (τ:=τ) (e:=e) hs0 hs1 hτ he hy hvw h0 hz h3 k2
          (by change 1 ≤ Y; linarith)
        rw [hcut] at a2
        change _ ≤ δ*S*W E at a1
        change _ ≤ P*cut X θ*W E at a2
        unfold balanced
        linarith only [a1,a2,p3])
  let G := gain b X
  have hG0 : 0 ≤ G := gain_nonneg hb.cut X
  have hrare := rare_mean hb hr₀ hY32 hXY
  have f1 : q*(P*W E*G + 2*W E*angleMean b (rare X Y)) ≤ ε*(x^s*G*W E) := by
    have a0 := (hW E).le
    have a1 := mul_le_mul_of_nonneg_left hrare (mul_nonneg zero_le_two a0)
    have a2 : P*W E*G + 2*W E*angleMean b (rare X Y) ≤
        (P + 2*(32*π/√Y/r₀))*(G*W E) := by
      change _ ≤ 2*W E*(32*π/√Y/r₀*G) at a1
      linarith only [a1]
    have a3 : 0 ≤ (P + 2*(32*π/√Y/r₀))*(G*W E) := by positivity
    have a4 := mul_le_mul_of_nonneg_left a2 hq
    have a5 := mul_le_mul_of_nonneg_right hq4 a3
    have a6 := mul_le_mul_of_nonneg_right (hfar Y hYB.le)
      (show 0 ≤ x^s*(G*W E) by positivity)
    change 4*(P + 2*(32*π/√Y/r₀))*_ ≤ _ at a6
    linarith only [a4,a5,a6]
  have f2 : ε*J x E = ε*(x^s*W E) + ε*(x^s*G*W E) := by
    rw [hJE]
    change ε*(x^s*(1+G)*W E) = _
    ring
  have hbig (u : ℝ) (hu : Y₀ < u) : c ≤ ε*(1+u) := by
    have := mul_le_mul_of_nonneg_left hu.le hε.le
    linarith
  have f3 := mul_le_mul_of_nonneg_right (hbig y hyY) (hJ x (e+x))
  have f4 := mul_le_mul_of_nonneg_right (hbig x (lt_of_lt_of_le hyY hvw)) (hJ y (e+y))
  change _ ≤ q*(P*W E*G + S*W E*effective b + 2*W E*angleMean b (rare X Y)) at hmain
  linarith only [hmain,f1,f2,f3,f4,hslowpart,t₂,t₃,t₄,t₅,t₆]

end KacRelaxation.Create
