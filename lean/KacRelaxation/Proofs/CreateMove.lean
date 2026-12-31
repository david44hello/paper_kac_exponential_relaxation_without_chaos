-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.CreateSum
public import KacRelaxation.Proofs.CreateWeight
public import KacRelaxation.Proofs.CreateTime

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation.Create

variable {n m : ℕ} {s a B Θ t x : ℝ} {γ : ℝ} {b : Kernel}

lemma exp_second (x : ℝ) : exp x ≤ 1 + x + x^2*exp |x| ∧ |exp x - 1| ≤ |x| * exp |x| := by
  have h0 := add_one_le_exp x
  have h1 := add_one_le_exp (-x)
  have h2 : exp x - 1 ≤ x*exp x := by
    have := mul_le_mul_of_nonneg_right h1 (exp_pos x).le
    rw [← exp_add,neg_add_cancel,exp_zero] at this
    linarith only [this]
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h]
    constructor
    · have := mul_le_mul_of_nonneg_left h2 h
      linarith only [this,h2]
    · rw [abs_of_nonneg (by linarith)]
      exact h2
  · rw [abs_of_nonpos h]
    have he : 1 ≤ exp (-x) := one_le_exp (by linarith)
    have hx1 : exp x ≤ 1 := exp_le_one_iff.mpr h
    constructor
    · have a₁ := mul_le_mul_of_nonneg_left (show 1 - exp x ≤ -x by linarith) (neg_nonneg.mpr h)
      have a₂ := mul_le_mul_of_nonneg_left he (sq_nonneg x)
      linarith only [a₁,a₂,h2]
    · rw [abs_of_nonpos (by linarith)]
      have := mul_le_mul_of_nonneg_left he (neg_nonneg.mpr h)
      linarith

/-- First order in the length of a time step, with a uniform remainder. -/
lemma exp_step {x₀ x₁ g d : ℝ} (h0 : |x₀| ≤ Θ) (h1 : |x₁| ≤ Θ) (hd : 0 ≤ d) (hd1 : d ≤ 1)
    (hy : |x₁-x₀| ≤ Θ*d) (hg : x₁-x₀ ≤ g*d+Θ*d^2) :
    exp x₁ ≤ exp x₀ + d*(g*exp x₀) + (Θ+Θ^2)*exp (2*Θ)*d^2 ∧
    |exp x₁ - exp x₀| ≤ Θ*exp (2*Θ)*d ∧ exp x₁ ≤ exp Θ := by
  have hΘ : 0 ≤ Θ := (abs_nonneg _).trans h0
  have hy' : exp |x₁-x₀| ≤ exp Θ := exp_le_exp.mpr (hy.trans (mul_le_of_le_one_right hΘ hd1))
  have he : exp x₁ = exp x₀*exp (x₁-x₀) := by rw [← exp_add]; congr 1; ring
  have h2 : exp (2*Θ) = exp Θ*exp Θ := by rw [← exp_add]; congr 1; ring
  have hrx : exp x₀ ≤ exp Θ := exp_le_exp.mpr ((le_abs_self _).trans h0)
  have hΘ1 : 1 ≤ exp Θ := one_le_exp hΘ
  obtain ⟨h₁,h₃⟩ := exp_second (x₁-x₀)
  refine ⟨?_,?_,exp_le_exp.mpr ((le_abs_self _).trans h1)⟩
  · have hq : (x₁-x₀)^2*exp |x₁-x₀| ≤ (Θ*d)^2*exp Θ :=
      mul_le_mul (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hy 2) hy'
        (exp_pos _).le (by positivity)
    have hr : Θ*d^2 ≤ Θ*d^2*exp Θ := le_mul_of_one_le_right (by positivity) hΘ1
    have a₁ := mul_le_mul_of_nonneg_left (h₁.trans (add_le_add (add_le_add le_rfl hg) hq))
      (exp_pos x₀).le
    have a₂ := mul_le_mul_of_nonneg_left hr (exp_pos x₀).le
    have a₃ := mul_le_mul_of_nonneg_right hrx (show 0 ≤ (Θ+Θ^2)*d^2*exp Θ by positivity)
    rw [he,h2]
    linarith only [a₁,a₂,a₃]
  · have a₁ : |exp x₁ - exp x₀| = exp x₀*|exp (x₁-x₀)-1| := by
      rw [he,show exp x₀*exp (x₁-x₀) - exp x₀ = exp x₀*(exp (x₁-x₀)-1) by ring,abs_mul,
        abs_of_pos (exp_pos _)]
    have a₂ : |exp (x₁-x₀)-1| ≤ Θ*d*exp Θ :=
      h₃.trans (mul_le_mul hy hy' (exp_pos _).le (by positivity))
    rw [a₁,h2]
    exact (mul_le_mul hrx a₂ (abs_nonneg _) (exp_pos _).le).trans_eq (by ring)

lemma power_tangent {p α β : ℝ} (hp : 1 ≤ p) (hα : 0 ≤ α) (h : α ≤ β) :
    β^p - α^p ≤ p*β^(p-1)*(β-α) := by
  rcases (hα.trans h).eq_or_lt with hβ | hβ
  · have : α = 0 := le_antisymm (h.trans hβ.symm.le) hα
    rw [← hβ,this]; simp
  have ht : -1 ≤ (α-β)/β := by rw [le_div_iff₀ hβ]; linarith
  have h1 := one_add_mul_self_le_rpow_one_add ht hp
  have h2 : 1+(α-β)/β = α/β := by field_simp; ring
  rw [h2,div_rpow hα hβ.le,le_div_iff₀ (rpow_pos_of_pos hβ _)] at h1
  have h3 : β^p = β^(p-1)*β := by rw [← rpow_add_one hβ.ne',sub_add_cancel]
  have h4 : (1+p*((α-β)/β))*β^p = β^p + p*β^(p-1)*(α-β) := by
    rw [h3]; field_simp
  rw [h4] at h1
  linarith

lemma power_step {p α β : ℝ} (hp : 2 ≤ p) (hα : 0 ≤ α) (h : α ≤ β) (hβ : β ≤ 1) :
    β^p - α^p ≤ p*α^(p-1)*(β-α) + p^2*(β-α)^2 := by
  have h1 := power_tangent (by linarith : 1 ≤ p) hα h
  have h2 := power_tangent (by linarith : 1 ≤ p-1) hα h
  have h3 : β^(p-1-1) ≤ 1 := rpow_le_one (hα.trans h) hβ (by linarith)
  have hd : 0 ≤ β-α := by linarith
  have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ (p-1)*(β-α) by nlinarith)
  have h5 : β^(p-1) - α^(p-1) ≤ p*(β-α) := by nlinarith
  have h6 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ p*(β-α) by nlinarith)
  linarith only [h1,h6]

/-- Rate of the weight at the time `t`. -/
def lam (s a t : ℝ) := (a*t)^(1/s)

lemma lam_nonneg (ha : 0 ≤ a) (ht : 0 ≤ t) : 0 ≤ lam s a t := rpow_nonneg (mul_nonneg ha ht) _

lemma lam_le (hs : 0 < s) (hs1 : s ≤ 1) (ha : 0 ≤ a) (ha1 : a ≤ 1) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    lam s a t ≤ a := by
  have h1 : a*t ≤ a := mul_le_of_le_one_right ha ht1
  have h2 : (a*t)^(1/s) ≤ (a*t)^(1:ℝ) := rpow_le_rpow_of_exponent_ge' (mul_nonneg ha ht)
    (h1.trans ha1) zero_le_one (by rw [le_div_iff₀ hs]; linarith)
  rw [rpow_one] at h2
  exact h2.trans h1

def height (s a B E k t : ℝ) := (1+lam s a t*E)^s - B*k*t
def rise (s a B E k t : ℝ) := a*((1+lam s a t*E)^(s-1)*(a*t)^(1/s-1)*E) - B*k

/-- The time derivative of the exponent, bounded in terms of the energy only. -/
lemma rise_le (hs : 0 < s) (hs1 : s ≤ 1/2) (ha : 0 ≤ a) {E k : ℝ} (hE : 0 ≤ E) (ht : 0 ≤ t) :
    rise s a B E k t ≤ a*E^s - B*k := by
  refine sub_le_sub_right (mul_le_mul_of_nonneg_left ?_ ha) _
  have hat : 0 ≤ a*t := mul_nonneg ha ht
  have hp : 2 ≤ 1/s := by rw [le_div_iff₀ hs]; linarith
  rcases hE.eq_or_lt with h | hE
  · rw [← h,mul_zero]; positivity
  rcases hat.eq_or_lt with h | hat
  · rw [← h,zero_rpow (by linarith),mul_zero,zero_mul]; positivity
  have h1 : (1+lam s a t*E)^(s-1) ≤ (lam s a t*E)^(s-1) :=
    rpow_le_rpow_of_nonpos (mul_pos (rpow_pos_of_pos hat _) hE) (by linarith) (by linarith)
  have h2 : (lam s a t*E)^(s-1) = (a*t)^(1-1/s)*E^(s-1) := by
    rw [lam,mul_rpow (rpow_nonneg hat.le _) hE.le,← rpow_mul hat.le]
    congr 2
    field_simp
  have h3 : (a*t)^(1-1/s)*(a*t)^(1/s-1) = 1 := by
    rw [← rpow_add hat]; simp
  have h4 : E^(s-1)*E = E^s := by rw [← rpow_add_one hE.ne',sub_add_cancel]
  calc
    _ ≤ (a*t)^(1-1/s)*E^(s-1)*(a*t)^(1/s-1)*E := by
      rw [← h2]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1
        (rpow_nonneg hat.le _)) hE.le
    _ = ((a*t)^(1-1/s)*(a*t)^(1/s-1))*(E^(s-1)*E) := by ring
    _ = _ := by rw [h3,h4,one_mul]

def reach (s B M N : ℝ) := 1 + M + M*(1/s) + M*(1/s)^2 + B*N

/-- Bounds for the exponent on one time step. -/
lemma height_step (hs : 0 < s) (hs1 : s ≤ 1/2) (ha : 0 ≤ a) (ha1 : a ≤ 1) (hB : 0 ≤ B)
    {E k M N r u : ℝ} (hE : 0 ≤ E) (hEM : E ≤ M) (hk : 0 ≤ k) (hkN : k ≤ N)
    (hr : 0 ≤ r) (hru : r ≤ u) (hu : u ≤ 1) :
    |height s a B E k u| ≤ reach s B M N ∧
    |height s a B E k u - height s a B E k r| ≤ reach s B M N*(u-r) ∧
    height s a B E k u - height s a B E k r ≤ rise s a B E k r*(u-r) + reach s B M N*(u-r)^2 := by
  have hp : 2 ≤ 1/s := by rw [le_div_iff₀ hs]; linarith
  let p := 1/s
  have hp0 : 0 ≤ p := by unfold p; positivity
  have hM : 0 ≤ M := hE.trans hEM
  have hN : 0 ≤ N := hk.trans hkN
  have hu0 := hr.trans hru
  have hd : 0 ≤ u-r := by linarith
  have h0 : 0 ≤ M*p := by positivity
  have h0' : 0 ≤ M*p^2 := by positivity
  have h0'' : 0 ≤ B*N := by positivity
  have hBk := mul_le_mul_of_nonneg_left hkN hB
  have hBk0 := mul_nonneg hB hk
  have hR : reach s B M N = 1 + M + M*p + M*p^2 + B*N := rfl
  have hlu : 0 ≤ lam s a u := lam_nonneg ha hu0
  have hlr : 0 ≤ lam s a r := lam_nonneg ha hr
  have hlu1 : lam s a u ≤ 1 := (lam_le hs (by linarith) ha ha1 hu0 hu).trans ha1
  have hle : lam s a r ≤ lam s a u :=
    rpow_le_rpow (mul_nonneg ha hr) (mul_le_mul_of_nonneg_left hru ha) hp0
  let G := (1+lam s a u*E)^s
  let G₀ := (1+lam s a r*E)^s
  have hG₀ : 0 ≤ G₀ := by unfold G₀; positivity
  have hG : G ≤ 1+M := by
    have a1 : lam s a u*E ≤ M := (mul_le_of_le_one_left hE hlu1).trans hEM
    have a2 : 1 ≤ 1+lam s a u*E := by linarith [mul_nonneg hlu hE]
    have a3 := rpow_le_rpow_of_exponent_le a2 (show s ≤ 1 by linarith)
    rw [rpow_one] at a3
    linarith
  have hGG : G₀ ≤ G := rpow_le_rpow (by positivity)
    (by linarith [mul_le_mul_of_nonneg_right hle hE]) hs.le
  let q := (1+lam s a r*E)^(s-1)
  have hq0 : 0 ≤ q := by unfold q; positivity
  have hq1 : q ≤ 1 := rpow_le_one_of_one_le_of_nonpos
    (by linarith [mul_nonneg hlr hE]) (by linarith)
  let w := (a*r)^(p-1)
  have hw0 : 0 ≤ w := rpow_nonneg (mul_nonneg ha hr) _
  have hw1 : w ≤ 1 := rpow_le_one (mul_nonneg ha hr)
    (mul_le_one₀ ha1 hr (hru.trans hu)) (by linarith)
  have hmain : G - G₀ ≤ a*(q*w*E)*(u-r) + M*p^2*(u-r)^2 := by
    have a1 := power_above hs.le (by linarith : s ≤ 1) (mul_nonneg hlu hE) (mul_nonneg hlr hE)
    change G ≤ G₀ + s*q*(lam s a u*E-lam s a r*E) at a1
    have a2 := power_step hp (mul_nonneg ha hr) (mul_le_mul_of_nonneg_left hru ha)
      (mul_le_one₀ ha1 hu0 hu)
    change lam s a u - lam s a r ≤ p*w*(a*u-a*r) + p^2*(a*u-a*r)^2 at a2
    have a3 := mul_le_mul_of_nonneg_left a2 (show 0 ≤ s*q*E by positivity)
    have a4 : s*p = 1 := mul_one_div_cancel hs.ne'
    have a5 : s*q*E*(p^2*(a*u-a*r)^2) ≤ M*(p^2*(u-r)^2) := by
      have b1 : s*q ≤ 1 := mul_le_one₀ (by linarith) hq0 hq1
      have b2 : s*q*E ≤ M := (mul_le_of_le_one_left hE b1).trans hEM
      have b3 : (a*u-a*r)^2 ≤ (u-r)^2 := by
        rw [← mul_sub,mul_pow]
        exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ ha ha1)
      exact mul_le_mul b2 (mul_le_mul_of_nonneg_left b3 (sq_nonneg _)) (by positivity) hM
    have a6 : s*q*E*(p*w*(a*u-a*r)) = a*(q*w*E)*(u-r) := by
      calc _ = (s*p)*(a*(q*w*E)*(u-r)) := by ring
        _ = _ := by rw [a4,one_mul]
    linarith only [a1,a3,a5,a6]
  have hqw : a*(q*w*E) ≤ M := by
    have b1 : q*w ≤ 1 := mul_le_one₀ hq1 hw0 hw1
    have b2 : q*w*E ≤ M := (mul_le_of_le_one_left hE b1).trans hEM
    exact (mul_le_of_le_one_left (by positivity) ha1).trans b2
  have hsq : (u-r)^2 ≤ u-r := by nlinarith
  have e1 : height s a B E k u = G - B*k*u := rfl
  have e2 : height s a B E k r = G₀ - B*k*r := rfl
  have e3 : rise s a B E k r = a*(q*w*E) - B*k := rfl
  rw [e1,e2,e3,hR]
  have c1 : B*k*u ≤ B*N := (mul_le_of_le_one_right hBk0 hu).trans hBk
  have c2 : 0 ≤ B*k*u := mul_nonneg hBk0 hu0
  have c3 := mul_le_mul_of_nonneg_right hBk hd
  have c4 := mul_le_mul_of_nonneg_right hqw hd
  have c5 := mul_le_mul_of_nonneg_left hsq h0'
  have c6 := mul_nonneg h0 hd
  have c7 := mul_nonneg hBk0 hd
  have c8 := mul_nonneg h0' hd
  have c9 := mul_nonneg hM hd
  have c10 := mul_nonneg h0'' hd
  have hsq0 := sq_nonneg (u-r)
  refine ⟨?_,?_,?_⟩
  · rw [abs_le]
    constructor <;> linarith
  · rw [abs_le]
    constructor
    · linarith only [hGG,c3,c6,c8,c9,hd]
    · linarith only [hmain,c4,c5,c6,c7,c8,c9,c10,hd]
  · have d1 := mul_nonneg hM hsq0
    have d2 := mul_nonneg h0 hsq0
    have d3 := mul_nonneg h0'' hsq0
    linarith only [hmain,d1,d2,d3,hsq0]

/-- The moving test, zero away from the energy shell. -/
def movingTest (m : ℕ) (s a B t : ℝ) (v : Gas n) :=
  if energy v = 3 * Count n then
    ∑ D : Finset (Idx n), coef m (Count n) (1/2) D.card *
      exp (height s a B (Peel.load D v) D.card t) else 0

lemma moving_term (m : ℕ) (s a B t : ℝ) (v : Gas n) (D : Finset (Idx n)) :
    coef m (Count n) (1/2) D.card * exp (height s a B (Peel.load D v) D.card t) =
      coef m (Count n) (exp (-B*t)/2) D.card * wt s (lam s a t) (Peel.load D v) := by
  unfold coef
  split
  · have h1 : exp (height s a B (Peel.load D v) D.card t) =
        exp (-B*t)^D.card * wt s (lam s a t) (Peel.load D v) := by
      rw [← exp_natCast_mul,wt,← exp_add]
      congr 1
      unfold height
      ring
    rw [h1]
    ring
  · simp

lemma moving_eq (m : ℕ) (s a B t : ℝ) {v : Gas n} (hv : energy v = 3 * Count n) :
    movingTest m s a B t v = level (coef m (Count n) (exp (-B*t)/2)) (wt s (lam s a t)) v := by
  rw [movingTest,ite_eq_left hv,level]
  exact Finset.sum_congr rfl fun D _ => moving_term ..

lemma moving_meas (m : ℕ) (s a B t : ℝ) : Measurable (movingTest (n:=n) m s a B t) := by
  refine Measurable.ite (measurableSet_eq_fun (by unfold energy; fun_prop) measurable_const)
    (Finset.measurable_fun_sum _ fun D _ => ?_) measurable_const
  unfold height Peel.load
  fun_prop

lemma power_sum (hs : 0 < s) (hs1 : s ≤ 1) (D : Finset (Idx n)) (v : Gas n) :
    (Peel.load D v)^s ≤ ∑ i ∈ D, (‖v i‖^2)^s := by
  induction D using Finset.induction_on with
  | empty => simp [Peel.load,zero_rpow hs.ne']
  | insert i D hi ih =>
    rw [load_insert hi,Finset.sum_insert hi]
    refine (rpow_add_le_add_rpow (Peel.load_nonneg D v) (sq_nonneg _) hs.le hs1).trans ?_
    linarith only [ih]

/-- The time derivative of the exponent is paid by the production. -/
lemma derivative_bound (hs : 0 < s) (hs1 : s ≤ 1/2) (ha : 0 ≤ a) (ht : 0 ≤ t) {J : ℝ → ℝ → ℝ}
    {τ : ℝ} (hJ : ∀ x e, 0 ≤ x → x ≤ e → x^s * wt s τ e ≤ J x e) (D : Finset (Idx n))
    (v : Gas n) : rise s a B (Peel.load D v) D.card t * wt s τ (Peel.load D v) ≤
      a*fastSum J D v - B*D.card * wt s τ (Peel.load D v) := by
  have h := mul_le_mul_of_nonneg_right (power_sum hs (by linarith) D v)
    (wt_pos s τ (Peel.load D v)).le
  have h' : (∑ i ∈ D, (‖v i‖^2)^s) * wt s τ (Peel.load D v) ≤ fastSum J D v := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i hi => hJ _ _ (sq_nonneg _)
      (Finset.single_le_sum (f:=fun j => ‖v j‖^2) (fun _ _ => sq_nonneg _) hi)
  have a₁ := mul_le_mul_of_nonneg_left (h.trans h') ha
  have a₂ := mul_le_mul_of_nonneg_right
    (rise_le (B:=B) (k:=D.card) hs hs1 ha (Peel.load_nonneg D v) ht)
    (wt_pos s τ (Peel.load D v)).le
  linarith only [a₁,a₂]

/-- The generator sees only states on the shell. -/
lemma generator_shell {φ η : Gas n → ℝ} (h : ∀ v, energy v = 3 * Count n → φ v = η v)
    {v : Gas n} (hv : energy v = 3 * Count n) :
    gasGenerator γ b φ v = gasGenerator γ b η v := by
  unfold gasGenerator
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => integral_congr_ae ?_
  filter_upwards [angular_unit] with u hu
  rw [h v hv,h _ ((gas_conservation i j (Finset.mem_Ioi.mp hj).ne v u hu).1.trans hv)]

end KacRelaxation.Create
