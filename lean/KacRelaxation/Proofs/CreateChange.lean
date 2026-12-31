-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.CreateWeight
public import KacRelaxation.Proofs.CreateAngle

@[expose] public section
noncomputable section
open Real Set

namespace KacRelaxation.Create

variable {s τ e x y δ z A₀ B₀ : ℝ}

lemma exp_small {t M : ℝ} (ht : 0 ≤ t) (hM : t ≤ M) : exp t - 1 ≤ t*exp M := by
  have h1 := mul_le_mul_of_nonneg_right (add_one_le_exp (-t)) (exp_pos t).le
  rw [← exp_add,neg_add_cancel,exp_zero] at h1
  have h2 := mul_le_mul_of_nonneg_left (exp_le_exp.mpr hM) ht
  linarith only [h1,h2]

lemma exp_one_three : exp (1:ℝ) ≤ 3 := by linarith [exp_one_lt_d9]

/-- Both signs of the transverse part, by the tangent of the exponent. -/
lemma mean_exp (hs : 0 ≤ s) (hs1 : s ≤ 1) (hτ : 0 ≤ τ) (he : 0 ≤ e) {p P : ℝ} (hp : 0 ≤ p)
    (hz : |z| ≤ P) : (wt s τ (e+(P+z)) + wt s τ (e+(P-z)))/2 ≤
      exp (slope s τ (e+p)*(P-p) + slope s τ (e+p)^2*z^2/2) * wt s τ (e+p) := by
  let l := slope s τ (e+p)
  have hz' := abs_le.mp hz
  have h1 := wt_above hs hs1 hτ (show 0 ≤ e+(P+z) by linarith) (show 0 ≤ e+p by linarith)
  have h2 := wt_above hs hs1 hτ (show 0 ≤ e+(P-z) by linarith) (show 0 ≤ e+p by linarith)
  have h3 := cosh_le_exp_half_sq (l*z)
  rw [cosh_eq] at h3
  have e1 : exp (l*(e+(P+z)-(e+p))) = exp (l*(P-p))*exp (l*z) := by rw [← exp_add]; ring_nf
  have e2 : exp (l*(e+(P-z)-(e+p))) = exp (l*(P-p))*exp (-(l*z)) := by rw [← exp_add]; ring_nf
  have e3 : exp (l*(P-p)+l^2*z^2/2) = exp (l*(P-p))*exp ((l*z)^2/2) := by
    rw [← exp_add]; ring_nf
  change _ ≤ exp (l*(e+(P+z)-(e+p))) * _ at h1
  change _ ≤ exp (l*(e+(P-z)-(e+p))) * _ at h2
  change _ ≤ exp (l*(P-p)+l^2*z^2/2) * _
  rw [e1] at h1
  rw [e2] at h2
  rw [e3]
  have h4 := mul_le_mul_of_nonneg_left h3
    (mul_nonneg (exp_pos (l*(P-p))).le (wt_pos s τ (e+p)).le)
  linarith only [h1,h2,h4]

/-- A particle that does not get the energy `r` of the pair. -/
lemma missing {r S : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) (hτ : 0 ≤ τ) (he : 0 ≤ e) (hr : r ≤ S)
    (hS : 0 ≤ S) {q : ℝ} (hq : q ≤ r*slope s τ (e+S)) :
    wt s τ (e+(S-r)) ≤ exp (-q) * wt s τ (e+S) := by
  refine (wt_above hs hs1 hτ (by linarith) (by linarith : 0 ≤ e+S)).trans
    (mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) (wt_pos ..).le)
  linarith only [hq]

def base (s ρ : ℝ) := 2*ρ+(2*ρ/s)^(1/s)
def quad (s ρ : ℝ) := base s ρ + 2*(base s ρ)^2

lemma base_nonneg (hs : 0 < s) {ρ : ℝ} (hρ : 0 ≤ ρ) : 0 ≤ base s ρ := by
  unfold base; positivity

lemma quad_nonneg (hs : 0 < s) {ρ : ℝ} (hρ : 0 ≤ ρ) : 0 ≤ quad s ρ := by
  have := base_nonneg hs hρ
  unfold quad; positivity

lemma quad_mono (hs : 0 < s) {ρ r : ℝ} (hρ : 0 ≤ ρ) (h : ρ ≤ r) : quad s ρ ≤ quad s r := by
  have h1 : base s ρ ≤ base s r := by
    unfold base
    exact add_le_add (by linarith) (rpow_le_rpow (by positivity)
      (div_le_div_of_nonneg_right (by linarith) hs.le) (by positivity))
  have h2 := pow_le_pow_left₀ (base_nonneg hs hρ) h1 2
  unfold quad
  linarith

/-- The exponent for the slower particle. -/
lemma slow_exponent (hs : 0 < s) (hs1 : s ≤ 1) (hτ : 0 ≤ τ) (he : 0 ≤ e) (hy : 0 ≤ y)
    (hxy : y ≤ x) (hδ : 0 ≤ δ) (hz : z^2 ≤ 4*δ*x*y) :
    slope s τ (e+y)*(y+δ*(x-y)-y) + slope s τ (e+y)^2*z^2/2 ≤
      δ*quad s ((x+y)*slope s τ (e+(x+y))) := by
  have hx := hy.trans hxy
  let L := slope s τ e
  let l := slope s τ (e+y)
  have hl : 0 ≤ l := slope_nonneg hs.le hτ (by linarith)
  have hL : l ≤ L := slope_anti hs.le hs1 hτ he (by linarith)
  have hL0 := hl.trans hL
  have hQ : (x+y)*L ≤ base s ((x+y)*slope s τ (e+(x+y))) :=
    slope_base hs hs1 hτ he (by linarith)
  have h1 : l*(x-y) ≤ (x+y)*L := by
    calc l*(x-y) ≤ L*(x+y) := mul_le_mul hL (by linarith) (by linarith) hL0
      _ = _ := by ring
  have h2 : l^2*(x*y) ≤ ((x+y)*L)^2 := by
    calc l^2*(x*y) ≤ L^2*(x+y)^2 := mul_le_mul (pow_le_pow_left₀ hl hL 2) (by nlinarith)
          (by positivity) (sq_nonneg _)
      _ = _ := by ring
  have h3 : ((x+y)*L)^2 ≤ (base s ((x+y)*slope s τ (e+(x+y))))^2 :=
    pow_le_pow_left₀ (by positivity) hQ 2
  have h4 := mul_le_mul_of_nonneg_left hz (sq_nonneg l)
  have h5 := mul_le_mul_of_nonneg_left (h1.trans hQ) hδ
  have h6 := mul_le_mul_of_nonneg_left (h2.trans h3) hδ
  change l*(y+δ*(x-y)-y) + l^2*z^2/2 ≤ _
  unfold quad
  linarith only [h4,h5,h6]

/-- The exponent for the faster particle. -/
lemma fast_exponent (hz : z^2 ≤ 4*δ*x*y) :
    slope s τ (e+x)*(x-δ*(x-y)-x) + slope s τ (e+x)^2*z^2/2 ≤
      -(δ*(x-y)*slope s τ (e+x)) + 2*δ*(x*slope s τ (e+x))*(y*slope s τ (e+x)) := by
  have h4 := mul_le_mul_of_nonneg_left hz (sq_nonneg (slope s τ (e+x)))
  linarith only [h4]

/-- Cold pairs. -/
lemma cold_change (hs : 0 < s) (hs1 : s ≤ 1) (hτ : 0 ≤ τ) (he : 0 ≤ e) (hy : 0 ≤ y)
    (hxy : y ≤ x) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1/2) (hz : z^2 ≤ 4*δ*x*y)
    (hzA : |z| ≤ x-δ*(x-y)) (hzB : |z| ≤ y+δ*(x-y))
    (hρ : (x+y)*slope s τ (e+(x+y)) ≤ A₀) :
    balanced (wt s τ) e x y δ z ≤
      δ*(2*quad s A₀*exp (quad s A₀)*exp (A₀/s)) * wt s τ e := by
  have hx := hy.trans hxy
  let ρ := (x+y)*slope s τ (e+(x+y))
  have hρ0 : 0 ≤ ρ := mul_nonneg (by linarith) (slope_nonneg hs.le hτ (by linarith))
  let Q := quad s A₀
  have hQρ : quad s ρ ≤ Q := quad_mono hs hρ0 hρ
  have hQ : 0 ≤ Q := quad_nonneg hs (hρ0.trans hρ)
  have hδQ : δ*quad s ρ ≤ δ*Q := mul_le_mul_of_nonneg_left hQρ hδ
  have h1 := mean_exp hs.le hs1 hτ he hx hzA
  have h2 := mean_exp hs.le hs1 hτ he hy hzB
  have hl : 0 ≤ slope s τ (e+x) := slope_nonneg hs.le hτ (by linarith)
  have t1 : slope s τ (e+x)*(x-δ*(x-y)-x) + slope s τ (e+x)^2*z^2/2 ≤ δ*Q := by
    refine (fast_exponent (s:=s) (τ:=τ) (e:=e) hz).trans (le_trans ?_ hδQ)
    have hX : x*slope s τ (e+x) ≤ ρ := slope_move hs.le hτ he hx (by linarith)
    have hY : y*slope s τ (e+x) ≤ ρ :=
      (mul_le_mul_of_nonneg_right hxy hl).trans hX
    have h3 := mul_le_mul hX hY (by positivity) hρ0
    have h4 : ρ ≤ base s ρ := by
      have : 0 ≤ (2*ρ/s)^(1/s) := by positivity
      unfold base; linarith
    have h5 := pow_le_pow_left₀ hρ0 h4 2
    have h6 : 0 ≤ δ*(x-y)*slope s τ (e+x) := by
      have : 0 ≤ x-y := by linarith
      positivity
    have h7 := mul_le_mul_of_nonneg_left h3 hδ
    have h8 := mul_le_mul_of_nonneg_left h5 hδ
    have h9 := mul_nonneg hδ (base_nonneg hs hρ0)
    unfold quad
    linarith only [h6,h7,h8,h9]
  have t2 := (slow_exponent hs hs1 hτ he hy hxy hδ hz).trans hδQ
  have hexp : exp (δ*Q) - 1 ≤ δ*Q*exp Q :=
    exp_small (mul_nonneg hδ hQ) (mul_le_of_le_one_left hQ (by linarith))
  have hE : wt s τ (e+(x+y)) ≤ exp (A₀/s) * wt s τ e := by
    refine (wt_cold hs hs1 hτ he (by linarith : e ≤ e+(x+y))).trans
      (mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) (wt_pos ..).le)
    rw [add_sub_cancel_left]
    exact div_le_div_of_nonneg_right hρ hs.le
  have w1 := (wt_mono hs.le hτ (by linarith : 0 ≤ e+x) (by linarith : e+x ≤ e+(x+y))).trans hE
  have w2 := (wt_mono hs.le hτ (by linarith : 0 ≤ e+y) (by linarith : e+y ≤ e+(x+y))).trans hE
  have g (p T : ℝ) (hT : T ≤ δ*Q) (hw : wt s τ (e+p) ≤ exp (A₀/s) * wt s τ e) :
      exp T * wt s τ (e+p) - wt s τ (e+p) ≤ δ*Q*exp Q*(exp (A₀/s) * wt s τ e) := by
    have a1 : exp T - 1 ≤ δ*Q*exp Q := (sub_le_sub_right (exp_le_exp.mpr hT) 1).trans hexp
    have a2 := mul_le_mul_of_nonneg_right a1 (wt_pos s τ (e+p)).le
    have a3 := mul_le_mul_of_nonneg_left hw (show 0 ≤ δ*Q*exp Q by positivity)
    linarith only [a2,a3]
  have g1 := g x _ t1 w1
  have g2 := g y _ t2 w2
  unfold balanced
  change _ ≤ δ*(2*Q*exp Q*exp (A₀/s)) * wt s τ e
  linarith only [h1,h2,g1,g2]

/-- Hot pairs: the slower particle, when the faster one keeps a part of the energy. -/
lemma slow_change (hs : 0 < s) (hs1 : s ≤ 1) (hτ : 0 ≤ τ) (he : 0 ≤ e) (hy : 0 ≤ y)
    (hxy : y ≤ x) (hδ : 0 ≤ δ) (hz : z^2 ≤ 4*δ*x*y)
    (hzB : |z| ≤ y+δ*(x-y)) (hA : (x+y)/5 ≤ x-δ*(x-y)-|z|) :
    (wt s τ (e+(y+δ*(x-y)-z)) + wt s τ (e+(y+δ*(x-y)+z)))/2 - wt s τ (e+y) ≤
      δ*(3*quad s ((x+y)*slope s τ (e+(x+y)))*exp (-((x+y)*slope s τ (e+(x+y))/5))) *
        wt s τ (e+(x+y)) := by
  have hx := hy.trans hxy
  let l := slope s τ (e+(x+y))
  have hl : 0 ≤ l := slope_nonneg hs.le hτ (by linarith)
  let ρ := (x+y)*l
  have hρ0 : 0 ≤ ρ := mul_nonneg (by linarith) hl
  have hQ : 0 ≤ quad s ρ := quad_nonneg hs hρ0
  have hz' := abs_le.mp hzB
  have hz1 := le_abs_self z
  have hz2 := neg_abs_le z
  change _ ≤ δ*(3*quad s ρ*exp (-(ρ/5))) * wt s τ (e+(x+y))
  have hW := wt_pos s τ (e+(x+y))
  rcases le_total (δ*quad s ρ) 1 with h | h
  · have h1 := mean_exp hs.le hs1 hτ he hy hzB
    rw [add_comm (wt s τ (e+(y+δ*(x-y)+z)))] at h1
    have t := slow_exponent hs hs1 hτ he hy hxy hδ hz
    have h2 : exp (δ*quad s ρ) - 1 ≤ δ*quad s ρ*exp 1 := exp_small (mul_nonneg hδ hQ) h
    have h3 : exp (δ*quad s ρ) - 1 ≤ δ*quad s ρ*3 :=
      h2.trans (mul_le_mul_of_nonneg_left exp_one_three (mul_nonneg hδ hQ))
    have h4 := mul_le_mul_of_nonneg_right ((exp_le_exp.mpr t).trans
      (sub_le_iff_le_add.mp h3)) (wt_pos s τ (e+y)).le
    have h5 : wt s τ (e+y) ≤ exp (-(ρ/5)) * wt s τ (e+(x+y)) := by
      have := missing (r:=x) (S:=x+y) (q:=ρ/5) hs.le hs1 hτ he (by linarith) (by linarith)
        (by unfold ρ; nlinarith)
      rwa [add_sub_cancel_left] at this
    have h6 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ δ*quad s ρ*3 by positivity)
    linarith only [h1,h4,h6]
  · have m (r : ℝ) (h1 : r ≤ x+y) (h2 : (x+y)/5 ≤ r) :
        wt s τ (e+(x+y-r)) ≤ exp (-(ρ/5)) * wt s τ (e+(x+y)) :=
      missing hs.le hs1 hτ he h1 (by linarith) (by
        have := mul_le_mul_of_nonneg_right h2 hl
        unfold ρ
        linarith only [this])
    have h1 := m (x-δ*(x-y)+z) (by linarith) (by linarith)
    have h2 := m (x-δ*(x-y)-z) (by linarith) (by linarith)
    rw [show x+y-(x-δ*(x-y)+z) = y+δ*(x-y)-z by ring] at h1
    rw [show x+y-(x-δ*(x-y)-z) = y+δ*(x-y)+z by ring] at h2
    have h3 := mul_le_mul_of_nonneg_right h
      (mul_nonneg (exp_pos (-(ρ/5))).le hW.le)
    have h4 := wt_pos s τ (e+y)
    have h5 : 0 ≤ δ*quad s ρ*(exp (-(ρ/5)) * wt s τ (e+(x+y))) := by positivity
    linarith only [h1,h2,h3,h4,h5]

lemma loss_exp {t : ℝ} (ht : 0 ≤ t) : exp (-(t/2)) - 1 ≤ -(min 1 t/4) := by
  let m := min 1 t
  have hm0 : 0 ≤ m := le_min zero_le_one ht
  have hm1 : m ≤ 1 := min_le_left _ _
  have hmt : m ≤ t := min_le_right _ _
  have h1 : exp (-(t/2)) ≤ exp (-(m/2)) := exp_le_exp.mpr (by linarith)
  have h2 : exp (-(m/2)) ≤ (1+m/2)⁻¹ := by
    rw [exp_neg]
    exact inv_anti₀ (by positivity) (by linarith [add_one_le_exp (m/2)])
  have h3 : (1+m/2)⁻¹ ≤ 1-m/4 := by
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    nlinarith
  change _ ≤ -(m/4)
  linarith

/-- Hot pairs with a slow partner: the loss. -/
lemma fast_loss (hs : 0 < s) (hs1 : s ≤ 1) (hτ : 0 ≤ τ) (he : 0 ≤ e) (hy : 0 ≤ y)
    (hyx : 16*y ≤ x) (hδ : 0 ≤ δ) (hz : z^2 ≤ 4*δ*x*y)
    (hzA : |z| ≤ x-δ*(x-y)) (hyτ : 16*(y*τ) ≤ 1) :
    (wt s τ (e+(x-δ*(x-y)+z)) + wt s τ (e+(x-δ*(x-y)-z)))/2 - wt s τ (e+x) ≤
      -(min 1 (δ*(x*slope s τ (e+x)))/4) * wt s τ (e+x) := by
  have hx : 0 ≤ x := by linarith
  let l := slope s τ (e+x)
  have hl : 0 ≤ l := slope_nonneg hs.le hτ (by linarith)
  have hlτ : l ≤ τ := slope_le hs.le hs1 hτ (by linarith)
  have hyl : 16*(y*l) ≤ 1 := by linarith [mul_le_mul_of_nonneg_left hlτ hy]
  have h1 := mean_exp hs.le hs1 hτ he hx hzA
  have h2 := fast_exponent (s:=s) (τ:=τ) (e:=e) hz
  change _ ≤ -(δ*(x-y)*l) + 2*δ*(x*l)*(y*l) at h2
  have h3 : -(δ*(x-y)*l) + 2*δ*(x*l)*(y*l) ≤ -(δ*(x*l)/2) := by
    have a1 := mul_le_mul_of_nonneg_left hyl (show 0 ≤ δ*(x*l) by positivity)
    have a2 := mul_le_mul_of_nonneg_right hyx (show 0 ≤ δ*l by positivity)
    have a3 : 0 ≤ δ*(x*l) := by positivity
    linarith only [a1,a2,a3]
  have h4 := loss_exp (show 0 ≤ δ*(x*l) by positivity)
  have h5 := mul_le_mul_of_nonneg_right
    ((sub_le_sub_right (exp_le_exp.mpr (h2.trans h3)) 1).trans h4) (wt_pos s τ (e+x)).le
  linarith only [h1,h5]

/-- Hot pairs with a partner of moderate energy. -/
lemma fast_mid (hs : 0 < s) (hs1 : s ≤ 1) (hτ : 0 ≤ τ) (he : 0 ≤ e) (hy : 0 ≤ y)
    (hxy : y ≤ x) (hδ : 0 ≤ δ) (hz : z^2 ≤ 4*δ*x*y)
    (hzA : |z| ≤ x-δ*(x-y)) (hzB : |z| ≤ y+δ*(x-y)) (hY : y*slope s τ (e+(x+y)) ≤ B₀) :
    (wt s τ (e+(x-δ*(x-y)+z)) + wt s τ (e+(x-δ*(x-y)-z)))/2 - wt s τ (e+x) ≤
      (8*B₀*exp (8*B₀)+exp (B₀/s)) * min 1 (δ*(x*slope s τ (e+x))) * wt s τ (e+x) := by
  have hx := hy.trans hxy
  let l := slope s τ (e+x)
  let L := slope s τ (e+(x+y))
  have hl : 0 ≤ l := slope_nonneg hs.le hτ (by linarith)
  have hL : 0 ≤ L := slope_nonneg hs.le hτ (by linarith)
  have hB : 0 ≤ B₀ := (mul_nonneg hy hL).trans hY
  have hlL : l ≤ 2*L := slope_double hs.le hs1 hτ (by linarith) (by linarith) (by linarith)
  let r := δ*(x*l)
  have hr : 0 ≤ r := by unfold r; positivity
  have hW := wt_pos s τ (e+x)
  change _ ≤ (8*B₀*exp (8*B₀)+exp (B₀/s)) * min 1 r * _
  rcases le_total r 1 with h | h
  · rw [min_eq_right h]
    have h1 := mean_exp hs.le hs1 hτ he hx hzA
    have h2 := fast_exponent (s:=s) (τ:=τ) (e:=e) hz
    change _ ≤ -(δ*(x-y)*l) + 2*δ*(x*l)*(y*l) at h2
    have h3 : -(δ*(x-y)*l) + 2*δ*(x*l)*(y*l) ≤ 8*B₀*r := by
      have a1 : y*l ≤ 2*B₀ := by linarith [mul_le_mul_of_nonneg_left hlL hy]
      have a2 := mul_le_mul_of_nonneg_left a1 hr
      have a3 : 0 ≤ δ*(x-y)*l := by
        have : 0 ≤ x-y := by linarith
        positivity
      have a4 : 0 ≤ B₀*r := by positivity
      unfold r at a2 a4 ⊢
      linarith only [a2,a3,a4]
    have h4 : exp (8*B₀*r) - 1 ≤ 8*B₀*r*exp (8*B₀) :=
      exp_small (by positivity) (mul_le_of_le_one_right (by positivity) h)
    have h5 := mul_le_mul_of_nonneg_right
      ((sub_le_sub_right (exp_le_exp.mpr (h2.trans h3)) 1).trans h4) hW.le
    have h6 : 0 ≤ exp (B₀/s)*r*wt s τ (e+x) := by positivity
    linarith only [h1,h5,h6]
  · rw [min_eq_left h,mul_one]
    have hE : wt s τ (e+(x+y)) ≤ exp (B₀/s) * wt s τ (e+x) := by
      refine (wt_cold hs hs1 hτ (by linarith : 0 ≤ e+x) (by linarith : e+x ≤ e+(x+y))).trans
        (mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) hW.le)
      rw [show e+(x+y)-(e+x) = y by ring]
      exact div_le_div_of_nonneg_right hY hs.le
    have hz' := abs_le.mp hzB
    have hz'' := abs_le.mp hzA
    have h1 := (wt_mono hs.le hτ (by linarith : 0 ≤ e+(x-δ*(x-y)+z))
      (by linarith : _ ≤ e+(x+y))).trans hE
    have h2 := (wt_mono hs.le hτ (by linarith : 0 ≤ e+(x-δ*(x-y)-z))
      (by linarith : _ ≤ e+(x+y))).trans hE
    have h3 : 0 ≤ 8*B₀*exp (8*B₀)*wt s τ (e+x) := by positivity
    linarith only [h1,h2,h3,hW]

/-- Two hot particles and small angles. -/
lemma fast_far (hs : 0 < s) (hs1 : s ≤ 1) (hτ : 0 ≤ τ) (he : 0 ≤ e) (hy : 0 ≤ y)
    (hxy : y ≤ x) (hδ : 0 ≤ δ) (hz : z^2 ≤ 4*δ*x*y)
    (hzA : |z| ≤ x-δ*(x-y)) (hzB : 2*y/5 ≤ y+δ*(x-y)-|z|)
    (hY : 1 ≤ y*slope s τ (e+(x+y))) :
    (wt s τ (e+(x-δ*(x-y)+z)) + wt s τ (e+(x-δ*(x-y)-z)))/2 - wt s τ (e+x) ≤
      (24*(y*slope s τ (e+(x+y)))*exp (-(2*(y*slope s τ (e+(x+y)))/5))) *
        min 1 (δ*(x*slope s τ (e+(x+y)))) * wt s τ (e+(x+y)) := by
  have hx := hy.trans hxy
  let l := slope s τ (e+x)
  let L := slope s τ (e+(x+y))
  have hl : 0 ≤ l := slope_nonneg hs.le hτ (by linarith)
  have hL : 0 ≤ L := slope_nonneg hs.le hτ (by linarith)
  have hlL : l ≤ 2*L := slope_double hs.le hs1 hτ (by linarith) (by linarith) (by linarith)
  let Y := y*L
  let r := δ*(x*L)
  change 1 ≤ Y at hY
  have hr : 0 ≤ r := by unfold r; positivity
  have hW := wt_pos s τ (e+(x+y))
  change _ ≤ (24*Y*exp (-(2*Y/5))) * min 1 r * wt s τ (e+(x+y))
  rcases le_total (8*(Y*r)) 1 with h | h
  · have hr1 : r ≤ 1 := by nlinarith
    rw [min_eq_right hr1]
    have h1 := mean_exp hs.le hs1 hτ he hx hzA
    have h2 := fast_exponent (s:=s) (τ:=τ) (e:=e) hz
    change _ ≤ -(δ*(x-y)*l) + 2*δ*(x*l)*(y*l) at h2
    have h3 : -(δ*(x-y)*l) + 2*δ*(x*l)*(y*l) ≤ 8*(Y*r) := by
      have a1 := pow_le_pow_left₀ hl hlL 2
      have a2 := mul_le_mul_of_nonneg_left a1 (show 0 ≤ 2*δ*x*y by positivity)
      have a3 : 0 ≤ δ*(x-y)*l := by
        have : 0 ≤ x-y := by linarith
        positivity
      unfold Y r
      linarith only [a2,a3]
    have h4 : exp (8*(Y*r)) - 1 ≤ 8*(Y*r)*3 :=
      (exp_small (by positivity) h).trans (mul_le_mul_of_nonneg_left exp_one_three (by positivity))
    have h5 := mul_le_mul_of_nonneg_right
      ((sub_le_sub_right (exp_le_exp.mpr (h2.trans h3)) 1).trans h4) (wt_pos s τ (e+x)).le
    have h6 : wt s τ (e+x) ≤ exp (-(2*Y/5)) * wt s τ (e+(x+y)) := by
      have := missing (r:=y) (S:=x+y) (q:=2*Y/5) hs.le hs1 hτ he (by linarith) (by linarith)
        (by change _ ≤ Y; linarith)
      rwa [add_sub_cancel_right] at this
    have h7 := mul_le_mul_of_nonneg_left h6 (show 0 ≤ 8*(Y*r)*3 by positivity)
    linarith only [h1,h5,h7]
  · have hm : 1 ≤ 24*Y*min 1 r := by
      rcases le_total r 1 with h' | h'
      · rw [min_eq_right h']; linarith
      · rw [min_eq_left h']; linarith
    have hz1 := le_abs_self z
    have hz2 := neg_abs_le z
    have hz' := abs_le.mp hzA
    have m (q : ℝ) (h1 : q ≤ x+y) (h2 : 2*y/5 ≤ q) :
        wt s τ (e+(x+y-q)) ≤ exp (-(2*Y/5)) * wt s τ (e+(x+y)) :=
      missing hs.le hs1 hτ he h1 (by linarith) (by
        have := mul_le_mul_of_nonneg_right h2 hL
        unfold Y
        linarith only [this])
    have h1 := m (y+δ*(x-y)-z) (by linarith) (by linarith)
    have h2 := m (y+δ*(x-y)+z) (by linarith) (by linarith)
    rw [show x+y-(y+δ*(x-y)-z) = x-δ*(x-y)+z by ring] at h1
    rw [show x+y-(y+δ*(x-y)+z) = x-δ*(x-y)-z by ring] at h2
    have h3 := mul_le_mul_of_nonneg_right hm (mul_nonneg (exp_pos (-(2*Y/5))).le hW.le)
    have h4 := wt_pos s τ (e+x)
    linarith only [h1,h2,h3,h4]

/-- Two hot particles and large angles. Only an almost complete transfer of energy is dangerous. -/
lemma far_large (hs : 0 < s) (hs1 : s ≤ 1) (hτ : 0 ≤ τ) (he : 0 ≤ e) (hy : 0 ≤ y)
    (hxy : y ≤ x) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1/2) (hz : z^2 ≤ 4*δ*(1-δ)*x*y) :
    balanced (wt s τ) e x y δ z ≤
      2*exp (-(√(δ*(x*slope s τ (e+(x+y)))) - √((1-δ)*(y*slope s τ (e+(x+y)))))^2) *
        wt s τ (e+(x+y)) := by
  have hx := hy.trans hxy
  have hδ' : 0 ≤ 1-δ := by linarith
  let L := slope s τ (e+(x+y))
  have hL : 0 ≤ L := slope_nonneg hs.le hτ (by linarith)
  let p := √(δ*x)
  let q := √((1-δ)*y)
  have hp : p^2 = δ*x := sq_sqrt (by positivity)
  have hq : q^2 = (1-δ)*y := sq_sqrt (by positivity)
  have hpq : |z| ≤ 2*(p*q) := by
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    calc z^2 ≤ 4*δ*(1-δ)*x*y := hz
      _ = 4*(p^2*q^2) := by rw [hp,hq]; ring
      _ = _ := by ring
  have hφ : (√(δ*(x*L)) - √((1-δ)*(y*L)))^2 = (p-q)^2*L := by
    have e1 : √(δ*(x*L)) = p*√L := by
      rw [← mul_assoc,sqrt_mul (show 0 ≤ δ*x by positivity)]
    have e2 : √((1-δ)*(y*L)) = q*√L := by
      rw [← mul_assoc,sqrt_mul (show 0 ≤ (1-δ)*y by positivity)]
    rw [e1,e2,← sub_mul,mul_pow,sq_sqrt hL]
  have hz1 := le_abs_self z
  have hz2 := neg_abs_le z
  have hB : (p-q)^2 ≤ y+δ*(x-y)-|z| := by
    have : (p-q)^2 = p^2+q^2-2*(p*q) := by ring
    rw [this,hp,hq]
    linarith
  have hA : (p-q)^2 ≤ x-δ*(x-y)-|z| := by
    have h2 : 0 ≤ (1-2*δ)*(x-y) := mul_nonneg (by linarith) (by linarith)
    linarith
  have h0 := sq_nonneg (p-q)
  have m (r : ℝ) (h1 : r ≤ x+y) (h2 : (p-q)^2 ≤ r) :
      wt s τ (e+(x+y-r)) ≤ exp (-((p-q)^2*L)) * wt s τ (e+(x+y)) :=
    missing hs.le hs1 hτ he h1 (by linarith) (mul_le_mul_of_nonneg_right h2 hL)
  change _ ≤ 2*exp (-(√(δ*(x*L)) - √((1-δ)*(y*L)))^2) * _
  rw [hφ]
  have h1 := m (y+δ*(x-y)-z) (by linarith) (by linarith)
  have h2 := m (y+δ*(x-y)+z) (by linarith) (by linarith)
  have h3 := m (x-δ*(x-y)+z) (by linarith) (by linarith)
  have h4 := m (x-δ*(x-y)-z) (by linarith) (by linarith)
  rw [show x+y-(y+δ*(x-y)-z) = x-δ*(x-y)+z by ring] at h1
  rw [show x+y-(y+δ*(x-y)+z) = x-δ*(x-y)-z by ring] at h2
  rw [show x+y-(x-δ*(x-y)+z) = y+δ*(x-y)-z by ring] at h3
  rw [show x+y-(x-δ*(x-y)-z) = y+δ*(x-y)+z by ring] at h4
  have h5 := wt_pos s τ (e+x)
  have h6 := wt_pos s τ (e+y)
  unfold balanced
  linarith only [h1,h2,h3,h4,h5,h6]

end KacRelaxation.Create
