-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.CreateDrift

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation.Create

variable {n m : ℕ} {γ ε c K z a B M : ℝ} {b : Kernel} {ψ : ℝ → ℝ} {J : ℝ → ℝ → ℝ} {v : Gas n}

/-- Weights of groups with at most m particles. -/
def coef (m : ℕ) (N z : ℝ) (k : ℕ) : ℝ :=
  if 1 ≤ k ∧ k ≤ m then z^k * (k.factorial : ℝ) / N^k else 0

lemma coef_nonneg {N : ℝ} (hN : 0 ≤ N) (hz : 0 ≤ z) (k : ℕ) : 0 ≤ coef m N z k := by
  unfold coef
  split <;> positivity

lemma coef_step {N : ℝ} (hN : 0 < N) {k : ℕ} (hk : 1 ≤ k) (hm : k+1 ≤ m) :
    coef m N z (k+1) * N = z * (k+1) * coef m N z k := by
  unfold coef
  rw [ite_eq_left ⟨by omega,hm⟩,ite_eq_left ⟨hk,by omega⟩,Nat.factorial_succ]
  push_cast
  field_simp
  ring

lemma coef_next {N : ℝ} (hN : 0 < N) (hz : 0 ≤ z) {k : ℕ} (hk : 1 ≤ k) :
    coef m N z (k+1) * N ≤ z * (k+1) * coef m N z k := by
  by_cases hm : k+1 ≤ m
  · exact (coef_step hN hk hm).le
  · have h : coef m N z (k+1) = 0 := ite_eq_right fun h => hm h.2
    rw [h,zero_mul]
    exact mul_nonneg (by positivity) (coef_nonneg hN.le hz k)

lemma choose_weight (N h : ℕ) :
    (N.choose h : ℝ) * (h.factorial : ℝ) ≤ (N : ℝ)^h := by
  have hh := Nat.descFactorial_le_pow N h
  rw [Nat.descFactorial_eq_factorial_mul_choose,mul_comm] at hh
  exact_mod_cast hh

/-- Contribution of one group after division by N-1, including the time derivative. -/
def netBound (ε c K a B : ℝ) (J : ℝ → ℝ → ℝ) (ψ : ℝ → ℝ) (W : ℕ → ℝ) (v : Gas n)
    (D : Finset (Idx n)) :=
  (Count n - 1)⁻¹ * groupBound ε c K J ψ W v D +
    W D.card * (a * fastSum J D v + a * ψ (Peel.load D v) - B * D.card * ψ (Peel.load D v))

lemma fast_nonneg (hJ : ∀ x e, 0 ≤ J x e) (D : Finset (Idx n)) (v : Gas n) :
    0 ≤ fastSum J D v := Finset.sum_nonneg fun _ _ => hJ _ _

lemma net_empty (hz1 : z ≤ 1) (hK : 0 ≤ K) (hψ : 0 ≤ ψ 0) :
    netBound ε c K a B J ψ (coef m (Count n) z) v (∅ : Finset (Idx n)) ≤ 4*K*ψ 0 := by
  have hN : 2 ≤ Count n := by unfold Count; push_cast; linarith [Nat.cast_nonneg (α:=ℝ) n]
  have h0 : coef m (Count n) z 0 = 0 := ite_eq_right (by omega)
  have h1 : coef m (Count n) z 1 * Count n ≤ 1 := by
    unfold coef
    split
    · simp only [pow_one,Nat.factorial_one,Nat.cast_one,mul_one]
      rw [div_mul_cancel₀ _ (by linarith)]
      exact hz1
    · simp
  have hl : Peel.load (∅ : Finset (Idx n)) v = 0 := Finset.sum_empty
  have hf : fastSum J (∅ : Finset (Idx n)) v = 0 := Finset.sum_empty
  simp only [netBound,groupBound,Finset.card_empty,hl,hf,h0,zero_mul,mul_zero,zero_add,add_zero]
  have hi : (Count n - 1)⁻¹ * (Count n - 1) = 1 := inv_mul_cancel₀ (by linarith)
  calc
    _ = 4*K*ψ 0 * ((Count n - 1)⁻¹ * (Count n - 1)) * (coef m (Count n) z 1 * Count n) := by ring
    _ ≤ 4*K*ψ 0 := by
      rw [hi,mul_one]
      exact mul_le_of_le_one_right (by positivity) h1

lemma net_middle (hz : 1/6 ≤ z) (hz1 : z ≤ 1) (hε : 0 ≤ ε) (hK : 0 ≤ K) (ha : 0 ≤ a)
    (hc : 20*ε + a ≤ c/2) (hB : 16*K + a ≤ B) (hm : 2*m ≤ n+2)
    (hψ : ∀ e, 0 ≤ ψ e) (hJ : ∀ x e, 0 ≤ J x e) {D : Finset (Idx n)}
    (h1 : 1 ≤ D.card) (h2 : D.card ≤ m) :
    netBound ε c K a B J ψ (coef m (Count n) z) v D ≤ 0 := by
  let N := Count n
  let k := D.card
  let W := coef m N z
  let I := (N-1)⁻¹
  let X := fastSum J D v
  let Y := ψ (Peel.load D v)
  have hN : 2 ≤ N := by unfold N Count; push_cast; linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hX : 0 ≤ X := fast_nonneg hJ D v
  have hY : 0 ≤ Y := hψ _
  have hW (j : ℕ) : 0 ≤ W j := coef_nonneg (by linarith) (by linarith) j
  have hI : 0 ≤ I := inv_nonneg.mpr (by linarith)
  have hIN : I*N ≤ 2 := by
    unfold I
    rw [inv_mul_le_iff₀ (by linarith)]
    linarith
  have hI1 : I*(N-1) = 1 := inv_mul_cancel₀ (by linarith)
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast h1
  have hkm : 2*(k:ℝ) ≤ N := by
    unfold N Count
    exact_mod_cast (show 2*k ≤ n+2 by unfold k; omega)
  have hhalf : 1/2 ≤ I*(N-k) := by
    unfold I
    rw [le_inv_mul_iff₀ (by linarith)]
    linarith
  have hprev : ((k-1 : ℕ):ℝ) * W (k-1) ≤ 6*N*W k := by
    rcases Nat.lt_or_ge 1 k with h | h
    · have hs := coef_step (m:=m) (N:=N) (z:=z) (by linarith) (show 1 ≤ k-1 by omega)
        (show k-1+1 ≤ m by unfold k; omega)
      rw [Nat.sub_add_cancel h1] at hs
      change W k * N = z * (((k-1 : ℕ):ℝ)+1) * W (k-1) at hs
      have hw := hW (k-1)
      have hj : (0:ℝ) ≤ ((k-1 : ℕ):ℝ) := Nat.cast_nonneg _
      have hzj : ((k-1 : ℕ):ℝ) * W (k-1) ≤ 6*(z * (((k-1 : ℕ):ℝ)+1) * W (k-1)) := by
        have : ((k-1 : ℕ):ℝ) ≤ 6*(z*(((k-1 : ℕ):ℝ)+1)) := by nlinarith
        calc _ ≤ 6*(z*(((k-1 : ℕ):ℝ)+1)) * W (k-1) := mul_le_mul_of_nonneg_right this hw
          _ = _ := by ring
      linarith only [hs,hzj]
    · have : k-1 = 0 := by omega
      rw [this,Nat.cast_zero,zero_mul]
      have := hW k
      positivity
  have hnext : N * W (k+1) ≤ 2*k*W k := by
    have hs := coef_next (m:=m) (N:=N) (z:=z) (by linarith) (by linarith) h1
    change W (k+1)*N ≤ z*((k:ℝ)+1)*W k at hs
    have : z*((k:ℝ)+1) ≤ 2*k := by nlinarith
    linarith only [hs,mul_le_mul_of_nonneg_right this (hW k)]
  have e₁ : I * (ε * ((k-1 : ℕ):ℝ) * W (k-1) * X) ≤ 12*ε*W k*X := by
    calc
      _ = (ε*I*X) * (((k-1 : ℕ):ℝ) * W (k-1)) := by ring
      _ ≤ (ε*I*X) * (6*N*W k) := mul_le_mul_of_nonneg_left hprev (by positivity)
      _ = (6*ε*W k*X) * (I*N) := by ring
      _ ≤ (6*ε*W k*X) * 2 := mul_le_mul_of_nonneg_left hIN (by have := hW k; positivity)
      _ = _ := by ring
  have hc0 : 0 ≤ c := by linarith
  have e₂ : I * (W k * ((-c*(N-k) + 4*ε*N) * X + 4*K*N*k*Y)) ≤
      W k * ((-(c/2) + 8*ε)*X + 8*K*k*Y) := by
    have a₁ := mul_le_mul_of_nonneg_left hhalf (mul_nonneg hc0 (mul_nonneg (hW k) hX))
    have a₂ := mul_le_mul_of_nonneg_left hIN (show 0 ≤ 4*ε*(W k*X) by have := hW k; positivity)
    have a₃ := mul_le_mul_of_nonneg_left hIN (show 0 ≤ 4*K*k*(W k*Y) by have := hW k; positivity)
    linarith only [a₁,a₂,a₃]
  have e₃ : I * (4*K*N*(N-1)*W (k+1)*Y) ≤ 8*K*k*W k*Y := by
    calc
      _ = (4*K*Y) * (I*(N-1)) * (N*W (k+1)) := by ring
      _ ≤ (4*K*Y) * 1 * (2*k*W k) := by
        rw [hI1]
        exact mul_le_mul_of_nonneg_left hnext (by positivity)
      _ = _ := by ring
  have f₁ := mul_nonneg (sub_nonneg.mpr hc) (mul_nonneg (hW k) hX)
  have f₂ : 0 ≤ (B*k - 16*K*k - a) * (W k*Y) := by
    refine mul_nonneg ?_ (mul_nonneg (hW k) hY)
    have := mul_le_mul_of_nonneg_right hB (by linarith : (0:ℝ) ≤ k)
    have := mul_le_mul_of_nonneg_left hk1 ha
    linarith
  change I * (ε * ((k-1 : ℕ):ℝ) * W (k-1) * X + W k * ((-c*(N-k) + 4*ε*N) * X + 4*K*N*k*Y) +
    4*K*N*(N-1)*W (k+1)*Y) + W k * (a*X + a*Y - B*k*Y) ≤ 0
  linarith only [e₁,e₂,e₃,f₁,f₂]

lemma net_top (hz : 0 ≤ z) (hε : 0 ≤ ε) (hJ : ∀ x e, 0 ≤ J x e) (hm1 : 1 ≤ m)
     (hJM : ∀ i (D : Finset (Idx n)), i ∈ D → J (‖v i‖^2) (Peel.load D v) ≤ M)
    {D : Finset (Idx n)} (h : D.card = m+1) :
    netBound ε c K a B J ψ (coef m (Count n) z) v D ≤
      ε * m * z^m * M * 2 * (((m+1).factorial : ℝ) / Count n^(m+1)) := by
  let N := Count n
  have hN : 2 ≤ N := by unfold N Count; push_cast; linarith [Nat.cast_nonneg (α:=ℝ) n]
  have h1 : coef m N z (m+1) = 0 := ite_eq_right (by omega)
  have h2 : coef m N z (m+1+1) = 0 := ite_eq_right (by omega)
  have h3 : coef m N z m = z^m * (m.factorial : ℝ) / N^m := ite_eq_left ⟨hm1,le_rfl⟩
  have hX : fastSum J D v ≤ (m+1)*M := by
    refine (Finset.sum_le_card_nsmul _ _ _ fun i hi => hJM i D hi).trans_eq ?_
    rw [h,nsmul_eq_mul]
    push_cast
    ring
  have hIN : (N-1)⁻¹ ≤ 2/N := by
    rw [inv_eq_one_div,div_le_div_iff₀ (by linarith) (by linarith)]
    linarith
  simp only [netBound,groupBound,h,Nat.add_sub_cancel]
  change (N-1)⁻¹ * (ε*m*coef m N z m*fastSum J D v + coef m N z (m+1) * _ +
    4*K*N*(N-1)*coef m N z (m+1+1)*_) + coef m N z (m+1) * _ ≤ _
  rw [h1,h2,h3]
  simp only [zero_mul,mul_zero,add_zero]
  calc
    _ ≤ (2/N) * (ε*m*(z^m*(m.factorial:ℝ)/N^m)*((m+1)*M)) :=
      mul_le_mul hIN (mul_le_mul_of_nonneg_left hX (by positivity))
        (mul_nonneg (by positivity) (fast_nonneg hJ D v)) (by positivity)
    _ = _ := by
      change _ = ε*m*z^m*M*2*(((m+1).factorial:ℝ)/N^(m+1))
      rw [Nat.factorial_succ]
      push_cast
      field_simp
      ring

/-- Total over all groups. Only the empty group and those with m+1 particles contribute. -/
theorem net_sum (hz : 1/6 ≤ z) (hz1 : z ≤ 1) (hε : 0 ≤ ε) (hK : 0 ≤ K) (ha : 0 ≤ a)
    (hc : 20*ε + a ≤ c/2) (hB : 16*K + a ≤ B) (hm1 : 1 ≤ m) (hm : 2*m ≤ n+2)
    (hψ : ∀ e, 0 ≤ ψ e) (hJ : ∀ x e, 0 ≤ J x e) (hM : 0 ≤ M)
    (hJM : ∀ i (D : Finset (Idx n)), i ∈ D → J (‖v i‖^2) (Peel.load D v) ≤ M) :
    (∑ D, netBound ε c K a B J ψ (coef m (Count n) z) v D) ≤ 4*K*ψ 0 + ε*m*z^m*M*2 := by
  let q := ((m+1).factorial : ℝ) / Count n^(m+1)
  let f := fun k : ℕ => (if k = 0 then 4*K*ψ 0 else 0) + (if k = m+1 then ε*m*z^m*M*2*q else 0)
  have hN : 0 < Count n := by unfold Count; positivity
  have hq : 0 ≤ q := by unfold q; positivity
  have hz0 : 0 ≤ z := by linarith
  have hle (D : Finset (Idx n)) :
      netBound ε c K a B J ψ (coef m (Count n) z) v D ≤ f D.card := by
    rcases Nat.eq_zero_or_pos D.card with h | h
    · have hD := Finset.card_eq_zero.mp h
      subst hD
      simpa [f] using net_empty (m:=m) (ε:=ε) (c:=c) (a:=a) (B:=B) (J:=J) (v:=v) hz1 hK (hψ 0)
    rcases Nat.lt_trichotomy D.card (m+1) with h' | h' | h'
    · have : f D.card = 0 := by simp [f,h.ne',h'.ne]
      rw [this]
      exact net_middle hz hz1 hε hK ha hc hB hm hψ hJ h (by omega)
    · have : f D.card = ε*m*z^m*M*2*q := by simp [f,h']
      rw [this]
      exact net_top hz0 hε hJ hm1 hJM h'
    · have : f D.card = 0 := by simp [f,h.ne',h'.ne']
      have h1 : coef m (Count n) z (D.card-1) = 0 := ite_eq_right (by omega)
      have h2 : coef m (Count n) z D.card = 0 := ite_eq_right (by omega)
      have h3 : coef m (Count n) z (D.card+1) = 0 := ite_eq_right (by omega)
      rw [this,netBound,groupBound,h1,h2,h3]
      simp
  refine (Finset.sum_le_sum fun D _ => hle D).trans ?_
  have hs := Finset.sum_powerset_apply_card f (x := (Finset.univ : Finset (Idx n)))
  rw [Finset.powerset_univ,Finset.card_univ,Fintype.card_fin] at hs
  rw [hs]
  simp only [f,smul_add,Finset.sum_add_distrib,smul_ite,smul_zero]
  rw [Finset.sum_ite_eq',Finset.sum_ite_eq',ite_eq_left (by simp),
    ite_eq_left (Finset.mem_range.mpr (by omega)),Nat.choose_zero_right,one_smul]
  refine add_le_add le_rfl ?_
  rw [nsmul_eq_mul]
  have hh := choose_weight (n+2) (m+1)
  have hcq : ((n+2).choose (m+1) : ℝ) * q ≤ 1 := by
    unfold q
    rw [← mul_div_assoc,div_le_one (by positivity)]
    exact hh
  calc
    _ = ε*m*z^m*M*2 * (((n+2).choose (m+1) : ℝ) * q) := by ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) hcq

end KacRelaxation.Create
