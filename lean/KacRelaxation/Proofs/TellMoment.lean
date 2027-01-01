-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.TellStirling
public import KacRelaxation.Proofs.CreateMove
public import KacRelaxation.Proofs.FastLevels

@[expose] public section
noncomputable section
open Real Set MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KacRelaxation.Tell

open Peel Fast
variable {n : ℕ} {a s C : ℝ}

/-- Two Gaussian integrals: the mass and the energy of the normal law in three dimensions, weighted
with the exponential of a multiple of the energy. -/
def NormalTilt : Prop :=
  ∀ a : ℝ, -1/2 < a → Integrable (fun v : V => exp (-a*‖v‖^2)) normal ∧
    Integrable (fun v : V => exp (-a*‖v‖^2)*‖v‖^2) normal ∧
    (∫ v, exp (-a*‖v‖^2) ∂normal) = (1+2*a)^(-(3/2):ℝ) ∧
    (∫ v, exp (-a*‖v‖^2)*‖v‖^2 ∂normal) = 3/(1+2*a)*(1+2*a)^(-(3/2):ℝ)

/-- One factor of the generating function. -/
def generating (a : ℝ) (w : V → ℝ) (s : ℝ) : ℝ :=
  ∫ v, (chance a v*exp (s*w v) + exp (-a*‖v‖^2)) ∂normal

lemma square_exp (x : ℝ) : x^2*exp (|x|/8) ≤ 128*exp (|x|/4) := by
  have h := pow_div_factorial_le_exp (|x|/8) (by positivity) 2
  have e : (|x|/8)^2/(Nat.factorial 2 : ℝ) = x^2/128 := by
    rw [div_pow,sq_abs]; norm_num; ring
  rw [e,div_le_iff₀ (by norm_num)] at h
  have h2 := mul_le_mul_of_nonneg_right h (exp_pos (|x|/8)).le
  have e2 : exp (|x|/8)*128*exp (|x|/8) = 128*exp (|x|/4) := by
    rw [show |x|/4 = |x|/8+|x|/8 by ring,exp_add]; ring
  linarith

def tiltConst : ℝ := 128*exp 1*(1/2:ℝ)^(-(3/2):ℝ)

lemma tiltConst_pos : 0 < tiltConst := by unfold tiltConst; positivity

/-- Second order bound for the generating function of a quantity that grows like the energy. -/
lemma generating_bound (h : NormalTilt) (ha : 0 ≤ a) {w : V → ℝ} (hw : Measurable w)
    (hwb : ∀ v, |w v| ≤ ‖v‖^2+3) (hs : |s| ≤ 1/8) :
    Integrable (fun v => chance a v*exp (s*w v) + exp (-a*‖v‖^2)) normal ∧
    Integrable (fun v => chance a v*w v) normal ∧
    generating a w s ≤ exp (s*(∫ v, chance a v*w v ∂normal) + tiltConst*s^2) := by
  obtain ⟨q1,_,q3,_⟩ := h (-1/4) (by norm_num)
  obtain ⟨p1,_,_,_⟩ := h a (by linarith)
  have e4 : ∀ v : V, exp (-(-1/4)*‖v‖^2) = exp (‖v‖^2/4) := fun v => by congr 1; ring
  simp only [e4] at q1 q3
  have q3' : (∫ v : V, exp (‖v‖^2/4) ∂normal) = (1/2:ℝ)^(-(3/2):ℝ) := by rw [q3]; norm_num
  have hcm := chance_meas a
  have hbd (v : V) : (w v)^2*exp (|w v|/8) ≤ 128*exp 1*exp (‖v‖^2/4) := by
    refine (square_exp _).trans ?_
    rw [mul_assoc,← exp_add]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by norm_num)
    linarith [hwb v]
  have hexp (v : V) : exp (s*w v) ≤ exp 1*exp (‖v‖^2/4) := by
    rw [← exp_add]
    refine exp_le_exp.mpr ((le_abs_self _).trans ?_)
    rw [abs_mul]
    have := mul_le_mul hs (hwb v) (abs_nonneg _) (by norm_num)
    nlinarith [sq_nonneg ‖v‖]
  have i1 : Integrable (fun v => chance a v*exp (s*w v)) normal := by
    refine (q1.const_mul (exp 1)).mono' (hcm.mul (by fun_prop)).aestronglyMeasurable
      (ae_of_all _ fun v => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (chance_nonneg ha v) (exp_pos _).le)]
    exact (mul_le_of_le_one_left (exp_pos _).le (chance_le_one a v)).trans (hexp v)
  have i2 : Integrable (fun v => chance a v*w v) normal := by
    refine (q1.const_mul 8).mono' (hcm.mul hw).aestronglyMeasurable (ae_of_all _ fun v => ?_)
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (chance_nonneg ha v)]
    have h1 := add_one_le_exp (‖v‖^2/4)
    refine (mul_le_of_le_one_left (abs_nonneg _) (chance_le_one a v)).trans ?_
    linarith [hwb v,sq_nonneg ‖v‖]
  have i3 : Integrable (fun v => (w v)^2*exp (|w v|/8)) normal := by
    refine (q1.const_mul (128*exp 1)).mono' ((hw.pow_const 2).mul (by fun_prop)).aestronglyMeasurable
      (ae_of_all _ fun v => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact hbd v
  refine ⟨i1.add p1,i2,?_⟩
  have hI3 : (∫ v, (w v)^2*exp (|w v|/8) ∂normal) ≤ tiltConst := by
    refine (integral_mono i3 (q1.const_mul (128*exp 1)) hbd).trans_eq ?_
    rw [integral_const_mul,q3']; rfl
  have hpt (v : V) : chance a v*exp (s*w v) + exp (-a*‖v‖^2) ≤
      1 + (s*(chance a v*w v) + s^2*((w v)^2*exp (|w v|/8))) := by
    have h1 := (Create.exp_second (s*w v)).1
    have h2 : exp |s*w v| ≤ exp (|w v|/8) := by
      refine exp_le_exp.mpr ?_
      rw [abs_mul]
      have := mul_le_mul_of_nonneg_right hs (abs_nonneg (w v))
      linarith
    have h3 : (s*w v)^2*exp |s*w v| ≤ s^2*((w v)^2*exp (|w v|/8)) := by
      rw [mul_pow,mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (sq_nonneg _)) (sq_nonneg _)
    have h4 := mul_le_mul_of_nonneg_left (h1.trans (add_le_add le_rfl h3)) (chance_nonneg ha v)
    have h5 : chance a v*(s^2*((w v)^2*exp (|w v|/8))) ≤ s^2*((w v)^2*exp (|w v|/8)) :=
      mul_le_of_le_one_left (by positivity) (chance_le_one a v)
    have h6 : exp (-a*‖v‖^2) = 1 - chance a v := by unfold chance; ring
    rw [h6]
    linarith
  have i4 : Integrable (fun v => s*(chance a v*w v) + s^2*((w v)^2*exp (|w v|/8))) normal :=
    (i2.const_mul s).add (i3.const_mul _)
  have h7 : generating a w s ≤ 1 + (s*(∫ v, chance a v*w v ∂normal) + tiltConst*s^2) := by
    unfold generating
    refine (integral_mono (i1.add p1) ((integrable_const 1).add i4) hpt).trans ?_
    have e5 : (∫ v, ((fun _ : V => (1:ℝ)) + fun v => s*(chance a v*w v) +
        s^2*((w v)^2*exp (|w v|/8))) v ∂normal) =
          1 + (s*(∫ v, chance a v*w v ∂normal) + s^2*∫ v, (w v)^2*exp (|w v|/8) ∂normal) := by
      rw [integral_add' (integrable_const 1) i4,integral_add (i2.const_mul s) (i3.const_mul _),
        integral_const_mul,integral_const_mul]
      simp
    rw [e5]
    have := mul_le_mul_of_nonneg_left hI3 (sq_nonneg s)
    linarith
  refine h7.trans ?_
  linarith [add_one_le_exp (s*(∫ v, chance a v*w v ∂normal) + tiltConst*s^2)]

/-- Sum over the told particles. -/
lemma told_product (h : NormalTilt) (ha : 0 ≤ a) {w : V → ℝ} (hw : Measurable w)
    (hwb : ∀ v, |w v| ≤ ‖v‖^2+3) (hs : |s| ≤ 1/8) :
    (∀ T : Finset (Idx n), Integrable (fun x => told a T x*exp (s*∑ i ∈ T, w (x i))) (free n)) ∧
    (∑ T : Finset (Idx n), ∫ x, told a T x*exp (s*∑ i ∈ T, w (x i)) ∂free n) =
      generating a w s^(n+2) := by
  classical
  obtain ⟨hi,_,_⟩ := generating_bound h ha hw hwb hs
  obtain ⟨p1,_,_,_⟩ := h a (by linarith)
  have i1 : Integrable (fun v => chance a v*exp (s*w v)) normal := by
    have := hi.sub p1
    refine this.congr (ae_of_all _ fun v => ?_)
    change (chance a v*exp (s*w v) + exp (-a*‖v‖^2)) - exp (-a*‖v‖^2) = chance a v*exp (s*w v)
    ring
  let g := fun (T : Finset (Idx n)) (i : Idx n) (v : V) =>
    if i ∈ T then chance a v*exp (s*w v) else exp (-a*‖v‖^2)
  have hg (T : Finset (Idx n)) (i : Idx n) : Integrable (g T i) normal := by
    unfold g; by_cases h : i ∈ T
    · simp only [h,ite_true]; exact i1
    · simp only [h,ite_false]; exact p1
  have he (T : Finset (Idx n)) (x : Gas n) : told a T x*exp (s*∑ i ∈ T, w (x i)) = ∏ i, g T i (x i) := by
    rw [← Finset.prod_mul_prod_compl T (fun i => g T i (x i))]
    have e1 : (∏ i ∈ T, g T i (x i)) = (∏ i ∈ T, chance a (x i))*exp (s*∑ i ∈ T, w (x i)) := by
      rw [Finset.mul_sum,exp_sum,← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i hi => by unfold g; rw [ite_eq_left hi]
    have e2 : (∏ i ∈ Tᶜ, g T i (x i)) = ∏ i ∈ Tᶜ, exp (-a*‖x i‖^2) :=
      Finset.prod_congr rfl fun i hi => by unfold g; rw [ite_eq_right (Finset.mem_compl.mp hi)]
    rw [e1,e2]; unfold told; ring
  simp only [he]
  refine ⟨fun T => Integrable.fintype_prod (hg T),?_⟩
  have e3 (T : Finset (Idx n)) : (∫ x, ∏ i, g T i (x i) ∂free n) = ∏ i, ∫ v, g T i v ∂normal :=
    integral_fintype_prod_eq_prod _
  simp only [e3]
  let A := ∫ v, chance a v*exp (s*w v) ∂normal
  let B := ∫ v : V, exp (-a*‖v‖^2) ∂normal
  have e4 : generating a w s = A+B := integral_add i1 p1
  have h5 := Finset.prod_add (fun _ : Idx n => A) (fun _ => B) Finset.univ
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin,Finset.powerset_univ] at h5
  rw [e4,h5]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [← Finset.prod_mul_prod_compl T,Finset.compl_eq_univ_sdiff]
  congr 1
  · exact Finset.prod_congr rfl fun i hi => by unfold g; simp only [hi,ite_true]; rfl
  · refine Finset.prod_congr rfl fun i hi => ?_
    have : i ∉ T := (Finset.mem_sdiff.mp hi).2
    unfold g; simp only [this,ite_false]; rfl

/-- Exponential moments of a centred sum over the told particles. Here q is the mean. -/
theorem told_exponential (h : NormalTilt) (ha : 0 ≤ a) {w : V → ℝ} (hw : Measurable w)
    (hwb : ∀ v, |w v| ≤ ‖v‖^2+3) (hs : |s| ≤ 1/8) {q : ℝ} (hq : (∫ v, chance a v*w v ∂normal) = q) :
    (∑ T : Finset (Idx n), ∫ x, told a T x*exp (s*((∑ i ∈ T, w (x i)) - q*Count n)) ∂free n) ≤
      exp (tiltConst*s^2*Count n) := by
  obtain ⟨_,_,h3⟩ := generating_bound h ha hw hwb hs
  obtain ⟨_,h4⟩ := told_product (n:=n) h ha hw hwb hs
  have e1 (T : Finset (Idx n)) : (∫ x, told a T x*exp (s*((∑ i ∈ T, w (x i)) - q*Count n)) ∂free n) =
      exp (-(s*q*Count n))*∫ x, told a T x*exp (s*∑ i ∈ T, w (x i)) ∂free n := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    rw [show s*((∑ i ∈ T, w (x i)) - q*Count n) = -(s*q*Count n) + s*∑ i ∈ T, w (x i) by ring,exp_add]
    ring
  simp only [e1]
  rw [← Finset.mul_sum,h4]
  have h0 : 0 ≤ generating a w s := integral_nonneg fun v =>
    add_nonneg (mul_nonneg (chance_nonneg ha v) (exp_pos _).le) (exp_pos _).le
  have h5 := pow_le_pow_left₀ h0 h3 (n+2)
  rw [hq,← exp_natCast_mul] at h5
  refine (mul_le_mul_of_nonneg_left h5 (exp_pos _).le).trans_eq ?_
  rw [← exp_add]
  congr 1
  change -(s*q*Count n) + Count n*(s*q+tiltConst*s^2) = _
  ring

/-- A square in the exponent as a sum of exponentials of linear terms. -/
lemma square_grid {lam N Q : ℝ} (hlam : 0 < lam) (hlam1 : 64*lam ≤ 1) (hN : 1 ≤ N) (hQ : |Q| ≤ 4*N) :
    ∃ j : ℕ, (j:ℝ)/(16*√N) ≤ 1/8 ∧ exp (lam*Q^2/N) ≤ exp (1/(1024*lam))*
      (exp ((j:ℝ)/(16*√N)*Q - ((j:ℝ)/16)^2/(4*lam)) + exp (-((j:ℝ)/(16*√N))*Q - ((j:ℝ)/16)^2/(4*lam))) := by
  have hN0 : 0 < N := by linarith
  have hr : 1 ≤ √N := by rw [← sqrt_one]; exact sqrt_le_sqrt hN
  have hr0 : 0 < √N := by linarith
  have hrr : √N*√N = N := mul_self_sqrt hN0.le
  let u := 2*lam*|Q|/N
  have hu0 : 0 ≤ u := by positivity
  have hu : u ≤ 1/8 := by
    unfold u; rw [div_le_iff₀ hN0]
    have := mul_le_mul_of_nonneg_left hQ (show 0 ≤ 2*lam by positivity)
    nlinarith
  let j := ⌊u*(16*√N)⌋₊
  let s := (j:ℝ)/(16*√N)
  have h16 : 0 < 16*√N := by positivity
  have h1 : s ≤ u := by
    unfold s; rw [div_le_iff₀ h16]; exact Nat.floor_le (by positivity)
  have h2 : u - s ≤ 1/(16*√N) := by
    have := Nat.lt_floor_add_one (u*(16*√N))
    unfold s
    rw [sub_le_iff_le_add,← add_div,le_div_iff₀ h16]
    linarith
  refine ⟨j,h1.trans hu,?_⟩
  have h3 : ((j:ℝ)/16)^2 = s^2*N := by
    unfold s; rw [div_pow,div_pow,mul_pow,sq_sqrt hN0.le]; field_simp
  have h4 : lam*Q^2/N ≤ 1/(1024*lam) + (s*|Q| - s^2*N/(4*lam)) := by
    have e1 : lam*Q^2/N - (s*|Q| - s^2*N/(4*lam)) = N/(4*lam)*(u-s)^2 := by
      unfold u; rw [← sq_abs Q]; field_simp; ring
    have h5 : (u-s)^2 ≤ (1/(16*√N))^2 := pow_le_pow_left₀ (by linarith) h2 2
    have e2 : (1/(16*√N))^2 = 1/(256*N) := by rw [div_pow,mul_pow,sq_sqrt hN0.le]; norm_num
    rw [e2] at h5
    have h6 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ N/(4*lam) by positivity)
    have e3 : N/(4*lam)*(1/(256*N)) = 1/(1024*lam) := by field_simp; norm_num
    rw [e3] at h6
    linarith
  have h7 := exp_le_exp.mpr h4
  rw [exp_add] at h7
  refine h7.trans (mul_le_mul_of_nonneg_left ?_ (exp_pos _).le)
  rw [h3]
  rcases abs_cases Q with ⟨h8,_⟩ | ⟨h8,_⟩
  · rw [h8]; linarith [exp_pos (-s*Q - s^2*N/(4*lam))]
  · rw [h8,mul_neg,← neg_mul]; linarith [exp_pos (s*Q - s^2*N/(4*lam))]

/-- The square of a centred sum over the told particles has an exponential moment. -/
theorem told_square (h : NormalTilt) : ∃ lam C : ℝ, 0 < lam ∧ 0 < C ∧ ∀ (n : ℕ) (a : ℝ), 0 ≤ a →
    ∀ w : V → ℝ, Measurable w → (∀ v, |w v| ≤ ‖v‖^2+3) → ∀ q : ℝ, (∫ v, chance a v*w v ∂normal) = q →
    ∀ (S : Finset (Idx n) → Set (Gas n)), (∀ T, MeasurableSet (S T)) →
    (∀ T, ∀ x ∈ S T, |(∑ i ∈ T, w (x i)) - q*Count n| ≤ 4*Count n) →
    (∑ T, ∫⁻ x in S T, ENNReal.ofReal (told a T x*exp (lam*((∑ i ∈ T, w (x i)) - q*Count n)^2/Count n))
      ∂free n) ≤ ENNReal.ofReal C := by
  have ht := tiltConst_pos
  let lam := 1/(4*(tiltConst+256))
  have hlam : 0 < lam := by positivity
  have hl4 : 1/(4*lam) = tiltConst+256 := by unfold lam; field_simp
  have hlam1 : 64*lam ≤ 1 := by
    unfold lam; rw [mul_one_div,div_le_one (by positivity)]; linarith
  let K := exp (1/(1024*lam))
  refine ⟨lam,4*K,hlam,by positivity,fun n a ha w hw hwb q hq S hS hQ => ?_⟩
  have hN : 1 ≤ Count n := by unfold Count; push_cast; linarith [n.cast_nonneg (α:=ℝ)]
  have hr : 0 < √(Count n) := sqrt_pos.mpr (by linarith)
  let Q := fun (T : Finset (Idx n)) (x : Gas n) => (∑ i ∈ T, w (x i)) - q*Count n
  let J := ⌊2*√(Count n)⌋₊+1
  let s := fun j : ℕ => (j:ℝ)/(16*√(Count n))
  let c := fun j : ℕ => ((j:ℝ)/16)^2/(4*lam)
  have hs (j : ℕ) (hj : j ∈ Finset.range J) : |s j| ≤ 1/8 := by
    have h1 : (j:ℝ) ≤ 2*√(Count n) :=
      (Nat.le_floor_iff (by positivity)).mp (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    unfold s
    rw [abs_of_nonneg (by positivity),div_le_iff₀ (by positivity)]
    linarith
  let E := fun (j : ℕ) (T : Finset (Idx n)) (x : Gas n) =>
    told a T x*exp (s j*Q T x) + told a T x*exp (-s j*Q T x)
  have hQm (T : Finset (Idx n)) : Measurable (Q T) :=
    (Finset.measurable_fun_sum _ fun i _ => hw.comp (measurable_pi_apply i)).sub_const _
  have hint (j : ℕ) (hj : j ∈ Finset.range J) (T : Finset (Idx n)) (r : ℝ) (hr : |r| ≤ 1/8) :
      Integrable (fun x => told a T x*exp (r*Q T x)) (free n) := by
    have := ((told_product (n:=n) h ha hw hwb hr).1 T).const_mul (exp (-(r*q*Count n)))
    refine this.congr (ae_of_all _ fun x => ?_)
    dsimp only
    unfold Q
    rw [show r*((∑ i ∈ T, w (x i)) - q*Count n) = -(r*q*Count n) + r*∑ i ∈ T, w (x i) by ring,exp_add]
    ring
  have hE (j : ℕ) (hj : j ∈ Finset.range J) (T : Finset (Idx n)) : Integrable (E j T) (free n) :=
    (hint j hj T (s j) (hs j hj)).add (hint j hj T (-s j) (by rw [abs_neg]; exact hs j hj))
  have hE0 (j : ℕ) (T : Finset (Idx n)) (x : Gas n) : 0 ≤ E j T x := by
    have := told_nonneg ha T x; unfold E; positivity
  -- pointwise bound
  have hpt (T : Finset (Idx n)) (x : Gas n) (hx : x ∈ S T) :
      told a T x*exp (lam*(Q T x)^2/Count n) ≤ ∑ j ∈ Finset.range J, K*exp (-c j)*E j T x := by
    obtain ⟨j,hj1,hj2⟩ := square_grid hlam hlam1 hN (hQ T x hx)
    have hjJ : j ∈ Finset.range J := by
      refine Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor ?_))
      rw [div_le_iff₀ (by positivity)] at hj1; linarith
    refine le_trans ?_ (Finset.single_le_sum (f:=fun j => K*exp (-c j)*E j T x) (fun j _ => by
      have := hE0 j T x; positivity) hjJ)
    have h1 := mul_le_mul_of_nonneg_left hj2 (told_nonneg ha T x)
    refine h1.trans (le_of_eq ?_)
    unfold E c s K Q
    rw [sub_eq_add_neg,sub_eq_add_neg (-((j:ℝ)/(16*√(Count n)))*_),exp_add,exp_add]
    ring
  have hterm (j : ℕ) (hj : j ∈ Finset.range J) : exp (-c j)*(∑ T, ∫ x, E j T x ∂free n) ≤ 2*(1/2)^j := by
    have h1 (r : ℝ) (hr1 : |r| ≤ 1/8) (hr2 : r^2 = (s j)^2) :
        (∑ T : Finset (Idx n), ∫ x, told a T x*exp (r*Q T x) ∂free n) ≤ exp (tiltConst*((j:ℝ)/16)^2) := by
      refine (told_exponential (n:=n) h ha hw hwb hr1 hq).trans_eq ?_
      congr 1
      rw [hr2]
      unfold s
      rw [div_pow,div_pow,mul_pow,sq_sqrt (by linarith)]
      have : Count n ≠ 0 := by linarith
      field_simp
    have h2 : (∑ T, ∫ x, E j T x ∂free n) ≤ 2*exp (tiltConst*((j:ℝ)/16)^2) := by
      have e1 : ∀ T, (∫ x, E j T x ∂free n) = (∫ x, told a T x*exp (s j*Q T x) ∂free n) +
          ∫ x, told a T x*exp (-s j*Q T x) ∂free n := fun T =>
        integral_add (hint j hj T (s j) (hs j hj)) (hint j hj T (-s j) (by rw [abs_neg]; exact hs j hj))
      simp only [e1]
      rw [Finset.sum_add_distrib]
      have a1 := h1 (s j) (hs j hj) rfl
      have a2 := h1 (-s j) (by rw [abs_neg]; exact hs j hj) (by ring)
      linarith
    have h3 : exp (-c j)*exp (tiltConst*((j:ℝ)/16)^2) = exp (-(j:ℝ)^2) := by
      rw [← exp_add]; congr 1
      have : c j = ((j:ℝ)/16)^2*(1/(4*lam)) := by unfold c; ring
      rw [this,hl4]; ring
    have h4 : exp (-(j:ℝ)^2) ≤ (1/2)^j := by
      have a1 : (j:ℝ) ≤ (j:ℝ)^2 := by
        have : j ≤ j^2 := Nat.le_self_pow two_ne_zero j
        exact_mod_cast this
      have a2 : exp (-1) ≤ (1/2:ℝ) := by
        rw [exp_neg,one_div]
        exact inv_anti₀ two_pos (by linarith [add_one_le_exp (1:ℝ)])
      calc _ ≤ exp (-(j:ℝ)) := exp_le_exp.mpr (by linarith)
        _ = (exp (-1))^j := by rw [← exp_natCast_mul]; congr 1; ring
        _ ≤ _ := pow_le_pow_left₀ (exp_pos _).le a2 j
    have := mul_le_mul_of_nonneg_left h2 (exp_pos (-c j)).le
    linarith
  calc _ ≤ ∑ T, ∫⁻ x, ENNReal.ofReal (∑ j ∈ Finset.range J, K*exp (-c j)*E j T x) ∂free n := by
        refine Finset.sum_le_sum fun T _ => ?_
        exact (setLIntegral_mono' (hS T) fun x hx => ENNReal.ofReal_le_ofReal (hpt T x hx)).trans
          (setLIntegral_le_lintegral _ _)
    _ = ∑ T, ENNReal.ofReal (∫ x, ∑ j ∈ Finset.range J, K*exp (-c j)*E j T x ∂free n) := by
        refine Finset.sum_congr rfl fun T _ => ?_
        rw [ofReal_integral_eq_lintegral_ofReal (integrable_finsetSum _ fun j hj => (hE j hj T).const_mul _)
          (ae_of_all _ fun x => Finset.sum_nonneg fun j _ => by have := hE0 j T x; positivity)]
    _ = ENNReal.ofReal (∑ T, ∫ x, ∑ j ∈ Finset.range J, K*exp (-c j)*E j T x ∂free n) :=
        (ENNReal.ofReal_sum_of_nonneg fun T _ => integral_nonneg fun x =>
          Finset.sum_nonneg fun j _ => by have := hE0 j T x; positivity).symm
    _ ≤ ENNReal.ofReal (4*K) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have e1 : (∑ T, ∫ x, ∑ j ∈ Finset.range J, K*exp (-c j)*E j T x ∂free n) =
            ∑ j ∈ Finset.range J, K*(exp (-c j)*∑ T, ∫ x, E j T x ∂free n) := by
          have : ∀ T, (∫ x, ∑ j ∈ Finset.range J, K*exp (-c j)*E j T x ∂free n) =
              ∑ j ∈ Finset.range J, K*exp (-c j)*∫ x, E j T x ∂free n := fun T => by
            rw [integral_finsetSum _ fun j hj => (hE j hj T).const_mul _]
            exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _
          simp only [this]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Finset.mul_sum,mul_assoc]
        rw [e1,← Finset.mul_sum,mul_comm 4 K]
        refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
        refine (Finset.sum_le_sum hterm).trans ?_
        rw [← Finset.mul_sum]
        have := sum_geometric_two_le J
        linarith

end KacRelaxation.Tell
