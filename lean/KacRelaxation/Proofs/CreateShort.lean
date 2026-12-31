-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.CreateMove
public import KacRelaxation.Proofs.CutPair
public import KacRelaxation.Proofs.GasBounds

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation.Create

variable {n m : ℕ} {s a B Θ t x c : ℝ} {γ : ℝ} {b : Kernel} {K τ₀ : ℝ → ℝ}

/-- The last group size is so rare that the energy bound is enough. -/
lemma top_constant (n : ℕ) : let N := Count n; let m := (n+2)/4
    (m:ℝ) * (1/2)^m * ((1+3*N)^2 * exp ((1+3*N)/100)) ≤ 6000000 * exp 1 := by
  intro N m
  let y := 1+3*N
  have hN : 2 ≤ N := by unfold N Count; push_cast; linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hy : 0 ≤ y := by unfold y; linarith
  have hm : (N-3)/4 ≤ m := by
    have : n+2 ≤ 4*m+3 := by unfold m; omega
    have : (((n+2 : ℕ)):ℝ) ≤ 4*(m:ℝ)+3 := by exact_mod_cast this
    unfold N Count
    linarith
  have hm' : (m:ℝ) ≤ y := by
    have : m ≤ n+2 := by unfold m; omega
    have : (m:ℝ) ≤ N := by unfold N Count; exact_mod_cast this
    unfold y
    linarith
  have h1 : y^3 ≤ 6000000 * exp (y/100) := by
    have h := pow_div_factorial_le_exp (y/100) (by positivity) 3
    have hf : ((Nat.factorial 3 : ℕ) : ℝ) = 6 := by norm_num [Nat.factorial]
    rw [hf,div_pow,div_div,div_le_iff₀ (by norm_num)] at h
    linarith only [h]
  have h2 : ((1:ℝ)/2)^m ≤ exp (-(m:ℝ)/2) := by
    have : (1:ℝ)/2 ≤ exp (-(1/2:ℝ)) := by
      have he := exp_one_lt_d9
      have hsq : exp (1/2:ℝ)*exp (1/2) = exp 1 := by rw [← exp_add]; norm_num
      have h2 : exp (1/2:ℝ) ≤ 2 := by nlinarith [exp_pos (1/2:ℝ)]
      rw [exp_neg]
      exact (one_div (2:ℝ)).trans_le (inv_anti₀ (exp_pos _) h2)
    refine (pow_le_pow_left₀ (by norm_num) this m).trans_eq ?_
    rw [← exp_natCast_mul]
    congr 1
    ring
  calc
    _ ≤ y * exp (-(m:ℝ)/2) * (y^2 * exp (y/100)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul hm' h2 (by positivity) hy) (by positivity)
    _ = y^3 * (exp (-(m:ℝ)/2) * exp (y/100)) := by ring
    _ ≤ (6000000 * exp (y/100)) * (exp (-(m:ℝ)/2) * exp (y/100)) :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = 6000000 * exp (y/100 + (-(m:ℝ)/2 + y/100)) := by rw [exp_add,exp_add]; ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr _) (by norm_num)
      unfold y
      linarith

lemma start_total (m n : ℕ) :
    (∑ D : Finset (Idx n), coef m (Count n) (1/2) D.card) ≤ 2 := by
  have hs := Finset.sum_powerset_apply_card (coef m (Count n) (1/2))
    (x := (Finset.univ : Finset (Idx n)))
  rw [Finset.powerset_univ,Finset.card_univ,Fintype.card_fin] at hs
  rw [hs]
  refine le_trans (Finset.sum_le_sum fun k _ => ?_) (sum_geometric_two_le (n+2+1))
  rw [nsmul_eq_mul]
  unfold coef
  split
  · have hh := choose_weight (n+2) k
    have hN : 0 < Count n := by unfold Count; positivity
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    calc
      _ = (1/2)^k * (((n+2).choose k : ℝ) * (k.factorial:ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hh (by positivity)
  · rw [mul_zero]; positivity

/-- Pointwise drift of the moving test on the shell. -/
lemma moving_drift (hb : Cutoff b) (hγ : 0 < γ) (hg : γ ≤ 1) {ε k τ₁ : ℝ}
    (hε : 0 ≤ ε) (hk : 0 ≤ k) (ha : 0 ≤ a) (ha1 : a ≤ 1/100)
    (hc : 20*ε + a ≤ c/2) (hB : 16*k + a ≤ B) (hB0 : 0 < B) (hn : 2 ≤ n)
    (haτ : a ≤ τ₁)
    (hp : ∀ τ, 0 ≤ τ → τ ≤ τ₁ → ∃ J : ℝ → ℝ → ℝ, (∀ x e, 0 ≤ J x e) ∧
      (∀ x e, 0 ≤ x → x ≤ e → x^(γ/2) * wt (γ/2) τ e ≤ J x e ∧
        J x e ≤ k * (1+e)^2 * wt (γ/2) τ e) ∧
      ∀ e, 0 ≤ e → ∀ v w : V, pairMean γ b (wt (γ/2) τ) e v w ≤
        share ε c k J (wt (γ/2) τ) e (‖v‖^2) (‖w‖^2) +
        share ε c k J (wt (γ/2) τ) e (‖w‖^2) (‖v‖^2))
    {t : ℝ} (ht : 0 ≤ t) (htB : B*t ≤ 1) (ht1 : t ≤ 1) {v : Gas n} (hv : energy v = 3 * Count n) :
    gasGenerator γ b (movingTest ((n+2)/4) (γ/2) a B t) v +
      (∑ D, coef ((n+2)/4) (Count n) (1/2) D.card *
        (rise (γ/2) a B (Peel.load D v) D.card t *
          exp (height (γ/2) a B (Peel.load D v) D.card t))) ≤
      12*k + 2*ε*k*(6000000*exp 1*exp 1) := by
  let m := (n+2)/4
  let z := exp (-B*t)/2
  let s := γ/2
  let ψ := wt s (lam s a t)
  let N := Count n
  have hs₀ : 0 < s := by unfold s; linarith
  have hs₂ : s ≤ 1/2 := by unfold s; linarith
  have hs : 0 ≤ s := hs₀.le
  have hs1 : s ≤ 1 := by linarith
  have hN : 2 ≤ N := by unfold N Count; push_cast; linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hat : 0 ≤ lam s a t := lam_nonneg ha ht
  have hat1 : lam s a t ≤ a := lam_le hs₀ hs1 ha (by linarith) ht ht1
  obtain ⟨J,hJ,hJb,hpair⟩ := hp (lam s a t) hat (hat1.trans haτ)
  have hψ (e : ℝ) : 0 ≤ ψ e := (wt_pos ..).le
  have hψc : Continuous ψ := by
    unfold ψ wt
    exact ((continuous_const.add (continuous_const.mul continuous_id)).rpow_const
      fun _ => Or.inr hs).rexp
  have hz : 1/6 ≤ z := by
    have h1 : exp (-1:ℝ) ≤ exp (-B*t) := exp_le_exp.mpr (by linarith)
    have h2 : (1:ℝ)/3 ≤ exp (-1:ℝ) := by
      rw [exp_neg,one_div]
      exact inv_anti₀ (exp_pos _) (by linarith [exp_one_lt_d9])
    unfold z
    linarith
  have hz2 : z ≤ 1/2 := by
    have : exp (-B*t) ≤ 1 := exp_le_one_iff.mpr (by nlinarith)
    unfold z
    linarith
  have hz0 : 0 ≤ z := by linarith
  have hN0 : 0 ≤ N := by linarith
  have hm1 : 1 ≤ m := by unfold m; omega
  have hm2 : 2*m ≤ n+2 := by unfold m; omega
  let M := k*((1+3*N)^2*(exp ((1+3*N)/100)*exp 1))
  have hpow (E : ℝ) (h0 : 0 ≤ E) (h1 : E ≤ 3*N) : (1+lam s a t*E)^s ≤ (1+3*N)/100+1 := by
    have h3 : lam s a t*E ≤ (1/100)*(3*N) := mul_le_mul (hat1.trans ha1) h1 h0 (by norm_num)
    have h4 := mul_nonneg hat h0
    refine (rpow_le_rpow_of_exponent_le (by linarith) hs1).trans ?_
    rw [rpow_one]
    linarith
  have hJM (i : Idx n) (D : Finset (Idx n)) (hi : i ∈ D) :
      J (‖v i‖^2) (Peel.load D v) ≤ M := by
    have h0 := Peel.load_nonneg D v
    have h1 := (Peel.load_le D v).trans_eq hv
    refine (hJb _ _ (sq_nonneg _)
      (Finset.single_le_sum (f:=fun j => ‖v j‖^2) (fun _ _ => sq_nonneg _) hi)).2.trans ?_
    unfold M
    rw [mul_assoc]
    have h01 : 0 ≤ 1+Peel.load D v := by linarith
    have h02 : 1+Peel.load D v ≤ 1+3*N := add_le_add le_rfl h1
    rw [← exp_add]
    refine mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ h01 h02 2)
      (exp_le_exp.mpr ?_) (wt_pos ..).le (by positivity)) hk
    exact hpow _ h0 h1
  have hgen := generator_upper (W:=coef m N z) hb hψc hψ hJ
    (coef_nonneg hN0 hz0) hε hk hpair hv
  have hnet := net_sum (n:=n) (m:=m) (v:=v) (M:=M) hz (by linarith) hε hk ha hc hB hm1 hm2 hψ hJ
    (by unfold M; positivity) hJM
  have hg' : gasGenerator γ b (level (coef m N z) ψ) v ≤
      (N-1)⁻¹ * ∑ D, groupBound ε c k J ψ (coef m N z) v D := by
    rw [le_inv_mul_iff₀ (by linarith)]
    exact hgen
  have hder : (∑ D, coef m N (1/2) D.card * (rise s a B (Peel.load D v) D.card t *
      exp (height s a B (Peel.load D v) D.card t))) ≤
      ∑ D : Finset (Idx n), coef m N z D.card * (a * fastSum J D v + a * ψ (Peel.load D v) -
        B * D.card * ψ (Peel.load D v)) := by
    refine Finset.sum_le_sum fun D _ => ?_
    rw [mul_left_comm,moving_term,mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (coef_nonneg hN0 hz0 _)
    have := derivative_bound (B:=B) hs₀ hs₂ ha ht (fun x e hx he => (hJb x e hx he).1) D v
    have h' := mul_nonneg ha (hψ (Peel.load D v))
    change _ ≤ _ - B * D.card * ψ (Peel.load D v) at this
    change _ * ψ (Peel.load D v) ≤ _
    linarith only [this,h']
  have hψ0 : ψ 0 ≤ 3 := by
    unfold ψ wt
    rw [mul_zero,add_zero,one_rpow]
    linarith [exp_one_lt_d9]
  rw [generator_shell (fun w hw => moving_eq m s a B t hw) hv]
  refine (add_le_add hg' hder).trans ?_
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  refine hnet.trans ?_
  have hc1 : z^m ≤ (1/2)^m := pow_le_pow_left₀ (by linarith) hz2 m
  have ht' := top_constant n
  dsimp only at ht'
  change (m:ℝ) * (1/2)^m * ((1+3*N)^2 * exp ((1+3*N)/100)) ≤ _ at ht'
  have h1 : ε*m*z^m*M*2 ≤ 2*ε*k*(6000000*exp 1*exp 1) := by
    calc
      _ = (2*ε*k*m*((1+3*N)^2 * exp ((1+3*N)/100))*exp 1) * z^m := by unfold M; ring
      _ ≤ (2*ε*k*m*((1+3*N)^2 * exp ((1+3*N)/100))*exp 1) * (1/2)^m :=
        mul_le_mul_of_nonneg_left hc1 (by positivity)
      _ = (2*ε*k*exp 1) * ((m:ℝ) * (1/2)^m * ((1+3*N)^2 * exp ((1+3*N)/100))) := by ring
      _ ≤ (2*ε*k*exp 1) * (6000000*exp 1) := mul_le_mul_of_nonneg_left ht' (by positivity)
      _ = _ := by ring
  have h2 := mul_le_mul_of_nonneg_left hψ0 (show 0 ≤ 4*k by positivity)
  linarith only [h1,h2]

end KacRelaxation.Create
