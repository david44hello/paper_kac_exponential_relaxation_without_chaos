-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.FastBands
public import KacRelaxation.Proofs.EntropyBounds

@[expose] public section
noncomputable section
open Real Set MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KacRelaxation.Fast

variable {n : ℕ} {l L D : ℝ} {G : Gas n → ℝ≥0∞} {B : ℝ≥0∞} {i j : Idx n}

/-- Comparison with independent velocities, when at most about one half of them is known. -/
structure Budget (l : ℝ) (G : Gas n → ℝ≥0∞) (D : ℝ) : Prop where
  total : ∀ J : Finset (Idx n), 2*J.card ≤ n+6 →
    (∫⁻ x, rel (hide l J G x) 1 ∂free n) ≤ ENNReal.ofReal D
  band : ∀ J : Finset (Idx n), 2*J.card ≤ n+3 →
    (∑ i, ∫⁻ x, band (l/2) l i x * rel (hide l (insert i J) G x) 1 ∂free n) ≤
      ENNReal.ofReal (D*Count n/l)

lemma halves (n : ℕ) : ∃ J : Finset (Idx n), 2*J.card ≤ n+3 ∧ 2*Jᶜ.card ≤ n+3 := by
  obtain ⟨J,_,hJ⟩ := Finset.exists_subset_card_eq
    (s:=(Finset.univ : Finset (Idx n))) (n:=(n+2)/2) (by simp; omega)
  refine ⟨J,by omega,?_⟩
  rw [Finset.card_compl,Fintype.card_fin,hJ]
  omega

lemma sum_halves (J : Finset (Idx n)) (f : Idx n → ℝ≥0∞) :
    (∑ j, f j) = (∑ j ∈ J, f j) + ∑ j ∈ Jᶜ, f j := (Finset.sum_add_sum_compl J f).symm

/-- What the data say about the single slow velocities. -/
theorem slow_total (hl : 0 < l) (hG : Measurable G) (hB : B ≠ ∞) (hB1 : 1 ≤ B)
    (hGB : ∀ x, G x ≤ B) (hD : 0 ≤ D) (hb : Budget l G D) :
    (∑ j, ∫⁻ x, rel (hide l {j} G x) (seen l G x) ∂free n) ≤ ENNReal.ofReal (2*D) := by
  obtain ⟨J,h1,h2⟩ := halves n
  have key (J : Finset (Idx n)) (hJ : 2*J.card ≤ n+3) :
      (∑ j ∈ J, ∫⁻ x, rel (hide l {j} G x) (seen l G x) ∂free n) ≤ ENNReal.ofReal D := by
    have h := slow_information hl hG hB hB1 hGB ∅ J (Finset.disjoint_empty_right J)
      (measurable_const (a:=(1:ℝ≥0∞))) (fun _ _ _ => rfl)
    simp only [one_mul,insert_empty_eq,Finset.union_empty] at h
    exact h.trans (hb.total J (by omega))
  rw [sum_halves J]
  refine (add_le_add (key J h1) (key Jᶜ h2)).trans_eq ?_
  rw [← ENNReal.ofReal_add hD hD]
  congr 1; ring

lemma band_sees (l L : ℝ) (i : Idx n) : Sees l {i} (band L l i) := by
  intro x y h
  have := h i (Or.inr (Or.inr (Finset.mem_singleton_self i)))
  unfold band
  rw [this]

/-- The same, if one velocity in the band just below the level is known too. -/
theorem slow_band (hl : 0 < l) (hG : Measurable G) (hB : B ≠ ∞) (hB1 : 1 ≤ B)
    (hGB : ∀ x, G x ≤ B) (hD : 0 ≤ D) (hb : Budget l G D) :
    (∑ i, ∑ j ∈ Finset.univ.erase i, ∫⁻ x, band (l/2) l i x *
      rel (hide l {i,j} G x) (hide l {i} G x) ∂free n) ≤ ENNReal.ofReal (2*(D*Count n/l)) := by
  obtain ⟨J,h1,h2⟩ := halves n
  have key (J : Finset (Idx n)) (hJ : 2*J.card ≤ n+3) :
      (∑ i, ∑ j ∈ J.erase i, ∫⁻ x, band (l/2) l i x *
        rel (hide l {i,j} G x) (hide l {i} G x) ∂free n) ≤ ENNReal.ofReal (D*Count n/l) := by
    refine le_trans (Finset.sum_le_sum fun i _ => ?_) (hb.band J hJ)
    have h := slow_information hl hG hB hB1 hGB {i} (J.erase i)
      (Finset.disjoint_singleton_right.mpr (Finset.notMem_erase i J)) (band_meas (l/2) l i)
      (band_sees l (l/2) i)
    have hu : J.erase i ∪ {i} = insert i J := by
      ext k
      by_cases hk : k = i <;> simp [hk]
    rw [hu] at h
    refine le_trans (Finset.sum_le_sum fun j _ => le_of_eq ?_) h
    rw [Finset.pair_comm]
  have hsplit (i : Idx n) (f : Idx n → ℝ≥0∞) : (∑ j ∈ Finset.univ.erase i, f j) =
      (∑ j ∈ J.erase i, f j) + ∑ j ∈ Jᶜ.erase i, f j := by
    rw [← Finset.sum_union]
    · congr 1
      ext k
      by_cases hk : k ∈ J <;> simp [hk]
    · exact (disjoint_compl_right (a:=J)).mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)
  simp only [hsplit,Finset.sum_add_distrib]
  refine (add_le_add (key J h1) (key Jᶜ h2)).trans_eq ?_
  rw [← ENNReal.ofReal_add (by unfold Count; positivity) (by unfold Count; positivity)]
  congr 1; ring

/-- A fast velocity is known anyway. -/
lemma hide_known (hl : 0 < l) (I : Finset (Idx n)) {x : Gas n} (hx : l < ‖x i‖^2)
    (hG : Measurable G) : hide l (insert i I) G x = hide l I G x := by
  let _ := slow_probability hl
  by_cases hi : i ∈ I
  · rw [Finset.insert_eq_of_mem hi]
  let μ := fun _ : Idx n => slowLaw l
  let h := fun y => G (mix l x y)
  have hh : Measurable h := hG.comp (mix_right l x)
  have hfree : Free {i} h := fun y z hyz => by
    change G _ = G _
    congr 1
    funext k
    change pick l (x k) _ = pick l (x k) _
    by_cases hk : k = i
    · subst hk; rw [pick_fast hx,pick_fast hx]
    · rw [hyz k (by simpa using hk)]
  have e : avg μ {i} h = h := by
    funext y
    change (∫⁻ z, h _ ∂_) = _
    simp only [hfree.fill]
    simp
  change avg μ (insert i I)ᶜ h x = avg μ Iᶜ h x
  have d : Disjoint (insert i I)ᶜ {i} := by simp
  have u : (insert i I)ᶜ ∪ {i} = Iᶜ := by
    ext k
    by_cases hk : k = i <;> simp [hk,hi]
  rw [← u,← avg_merge hh d,e]

/-- Energy of the fast velocities. -/
def fastLoad (l : ℝ) (x : Gas n) : ℝ := ∑ i, if l < ‖x i‖^2 then ‖x i‖^2 else 0

/-- The energy is bounded where the density does not vanish. -/
def Contained (G : Gas n → ℝ≥0∞) : Prop := ∀ x, G x ≠ 0 → energy x ≤ 4*Count n

lemma hide_load (hc : Contained G) (I : Finset (Idx n)) {x : Gas n} (h : hide l I G x ≠ 0) :
    fastLoad l x ≤ 4*Count n := by
  have he : ∃ z : ↥(Iᶜ : Finset (Idx n)) → V, G (mix l x (Function.updateFinset x Iᶜ z)) ≠ 0 := by
    by_contra! hn
    apply h
    change (∫⁻ z, G (mix l x (Function.updateFinset x Iᶜ z)) ∂_) = 0
    simp only [hn,lintegral_zero]
  obtain ⟨z,hz⟩ := he
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) (hc _ hz)
  by_cases hi : l < ‖x i‖^2
  · simp only [hi,ite_true]
    change _ ≤ ‖pick l (x i) _‖^2
    rw [pick_fast hi]
  · simp only [hi,ite_false]
    exact sq_nonneg _

lemma rel_ne {a b : ℝ≥0∞} (h : rel a b ≠ 0) : a ≠ 0 ∨ b ≠ 0 := by
  by_contra hn
  push Not at hn
  apply h
  rw [hn.1,hn.2,rel_self]

/-- Cost of a product of two densities. -/
lemma cost_product {a p q : ℝ} (ha : 0 ≤ a) (hp : 0 ≤ p) (hq : 0 ≤ q) (h1 : p = 0 → a = 0)
    (h2 : q = 0 → p = 0) : cost a q ≤ 9*((a/p+1)*cost p q + cost a p) := by
  rcases hp.eq_or_lt with h | hp
  · rw [← h,h1 h.symm]
    simp only [cost,zero_mul,sub_zero,zero_add,div_zero,one_mul,add_zero]
    linarith
  have hq : 0 < q := lt_of_le_of_ne hq fun h => hp.ne' (h2 h.symm)
  let s := p/q
  let k := a/p
  have hs : 0 < s := div_pos hp hq
  have hk : 0 ≤ k := div_nonneg ha hp.le
  have e1 : p = q*s := by unfold s; field_simp
  have e2 : a = p*k := by unfold k; field_simp
  have c1 : cost p q = q*Tightening.eta s := cost_eta hq
  have c2 : cost a p = p*Tightening.eta k := cost_eta hp
  have hsplit : cost a q = cost a p + k*cost p q + (k-1)*(p-q) := by
    have hlog : a*log a - a*log q - (a*log a - a*log p) = k*(p*log p-p*log q) := by
      rw [e2]; ring
    unfold cost
    rw [show k*(p*log p-p*log q-p+q) = k*(p*log p-p*log q)-k*p+k*q by ring,← hlog]
    have : a = k*p := by rw [e2]; ring
    linarith
  have n1 : 0 ≤ Tightening.eta s := by
    have := eta_lower hs.le
    change _ ≤ 2*max 1 s*Tightening.eta s at this
    have h3 : 0 < max 1 s := lt_max_of_lt_left one_pos
    by_contra hn
    nlinarith [sq_nonneg (s-1),mul_neg_of_pos_of_neg h3 (not_le.mp hn)]
  have n2 : 0 ≤ Tightening.eta k := by
    have := eta_lower hk
    change _ ≤ 2*max 1 k*Tightening.eta k at this
    have h3 : 0 < max 1 k := lt_max_of_lt_left one_pos
    by_contra hn
    nlinarith [sq_nonneg (k-1),mul_neg_of_pos_of_neg h3 (not_le.mp hn)]
  have hkey : (k-1)*(s-1) ≤ 8*((k+1)*Tightening.eta s) + 8*(s*Tightening.eta k) := by
    have l1 := eta_lower hs.le
    have l2 := eta_lower hk
    change _ ≤ 2*max 1 s*Tightening.eta s at l1
    change _ ≤ 2*max 1 k*Tightening.eta k at l2
    have m1 : 0 ≤ (k+1)*Tightening.eta s := by positivity
    have m2 : 0 ≤ s*Tightening.eta k := by positivity
    have m3 : 0 ≤ k*Tightening.eta s := by positivity
    rcases le_total (1/2) s with hs2 | hs2
    · -- weighted arithmetic and geometric mean
      let M := max 1 s
      let N := max 1 k
      have hM : 0 < M := lt_max_of_lt_left one_pos
      have hN : 0 < N := lt_max_of_lt_left one_pos
      have hM2 : M ≤ 2*s := max_le (by linarith) (by linarith)
      have hN2 : N ≤ k+1 := max_le (by linarith) (by linarith)
      have a1 : 2*((k-1)*(s-1)) ≤ (s-1)^2/M*N + (k-1)^2/N*M := by
        have h0 := sq_nonneg ((s-1)*N-(k-1)*M)
        have e : (s-1)^2/M*N + (k-1)^2/N*M - 2*((k-1)*(s-1)) = ((s-1)*N-(k-1)*M)^2/(M*N) := by
          field_simp; ring
        have : 0 ≤ ((s-1)*N-(k-1)*M)^2/(M*N) := by positivity
        linarith
      have a2 : (s-1)^2/M ≤ 2*Tightening.eta s := by
        rw [div_le_iff₀ hM]; linarith
      have a3 : (k-1)^2/N ≤ 2*Tightening.eta k := by
        rw [div_le_iff₀ hN]; linarith
      have a4 := mul_le_mul a2 hN2 hN.le (by positivity)
      have a5 := mul_le_mul a3 hM2 hM.le (by positivity)
      linarith
    · rw [max_eq_left (by linarith)] at l1
      have h8 : 1 ≤ 8*Tightening.eta s := by nlinarith
      rcases le_total 1 k with h | h
      · have : (k-1)*(s-1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
        linarith
      · have : (k-1)*(s-1) ≤ 1 := by nlinarith
        linarith
  have h3 := mul_le_mul_of_nonneg_left hkey hq.le
  have e3 : (k-1)*(p-q) = q*((k-1)*(s-1)) := by rw [e1]; ring
  have n3 : 0 ≤ cost a p := by rw [c2]; positivity
  have n4 : 0 ≤ cost p q := by rw [c1]; positivity
  have n5 : 0 ≤ k*cost p q := by positivity
  change _ ≤ 9*((k+1)*cost p q + cost a p)
  rw [hsplit,e3]
  have e4 : q*(8*((k+1)*Tightening.eta s) + 8*(s*Tightening.eta k)) =
      8*((k+1)*cost p q) + 8*cost a p := by
    have e5 : p*Tightening.eta k = q*s*Tightening.eta k := by rw [← e1]
    rw [c1,c2,e5]
    ring
  rw [e4] at h3
  linarith

lemma rel_product {a p q : ℝ≥0∞} (ha : a ≠ ∞) (hp : p ≠ ∞) (hq : q ≠ ∞) (h1 : p = 0 → a = 0)
    (h2 : q = 0 → p = 0) : rel a q ≤ 9*((a/p+1)*rel p q + rel a p) := by
  have h3 : q = 0 → a = 0 := fun h => h1 (h2 h)
  have t {x y : ℝ≥0∞} (hy : y ≠ ∞) (h : y = 0 → x = 0) : y.toReal = 0 → x.toReal = 0 := fun h0 => by
    rw [h ((ENNReal.toReal_eq_zero_iff y).mp h0 |>.resolve_right hy)]; rfl
  have n1 := cost_nonneg (a:=p.toReal) (b:=q.toReal) ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    (t hq h2)
  have n2 := cost_nonneg (a:=a.toReal) (b:=p.toReal) ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    (t hp h1)
  have hk : 0 ≤ a.toReal/p.toReal := div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hdiv : a/p = ENNReal.ofReal (a.toReal/p.toReal) := by
    rcases eq_or_ne p 0 with h | h
    · rw [h1 h,h]; simp
    · rw [ENNReal.ofReal_div_of_pos (ENNReal.toReal_pos h hp),ENNReal.ofReal_toReal ha,
        ENNReal.ofReal_toReal hp]
  rw [rel_of h3,rel_of h2,rel_of h1,hdiv]
  have := cost_product (a:=a.toReal) ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    ENNReal.toReal_nonneg (t hp h1) (t hq h2)
  refine (ENNReal.ofReal_le_ofReal this).trans_eq ?_
  rw [ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_add (by positivity) n2,
    ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_add hk zero_le_one,ENNReal.ofReal_one]
  norm_num

end KacRelaxation.Fast
