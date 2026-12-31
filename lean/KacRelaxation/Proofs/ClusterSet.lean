-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.TellSplit
public import KacRelaxation.Proofs.NearResult
public import KacRelaxation.Proofs.FourthMean
public import KacRelaxation.Proofs.MeanControl

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation.Crowd

open Peel
open Sphere (Boxed)
open Tightening (eta)
open Tell (eta_nonneg eta_meas eta_int)
variable {n m : ℕ} {a B r γ ρ : ℝ} {f : Gas n → ℝ} {v : Gas n}

open Classical in
/-- Number of the velocities in a ball. -/
def inside (r : ℝ) (v : Gas n) (c : V) : ℕ := (Finset.univ.filter fun j => ‖v j - c‖ < r).card

/-- At least m velocities lie in one ball of radius r. -/
def crowd (n : ℕ) (r : ℝ) (m : ℕ) : Set (Gas n) := {v | ∃ c, m ≤ inside r v c}

lemma crowd_open (r : ℝ) (m : ℕ) : IsOpen (crowd n r m) := by
  classical
  have h : crowd n r m = ⋃ c : V, ⋃ A : Finset (Idx n), ⋃ _ : m ≤ A.card,
      ⋂ j ∈ A, {v : Gas n | ‖v j - c‖ < r} := by
    ext v
    simp only [crowd,mem_ofPred_eq,mem_iUnion,mem_iInter,exists_prop]
    constructor
    · rintro ⟨c,hc⟩
      exact ⟨c,_,hc,fun j hj => (Finset.mem_filter.mp hj).2⟩
    · rintro ⟨c,A,hA,hj⟩
      exact ⟨c,hA.trans (Finset.card_le_card fun j hjA =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ j,hj j hjA⟩)⟩
  rw [h]
  refine isOpen_iUnion fun c => isOpen_iUnion fun A => isOpen_iUnion fun _ => ?_
  exact isOpen_biInter_finset fun j _ => isOpen_lt (by fun_prop) continuous_const

lemma crowd_meas (r : ℝ) (m : ℕ) : MeasurableSet (crowd n r m) := (crowd_open r m).measurableSet

lemma crowd_mono {m' : ℕ} (h : m' ≤ m) : crowd n r m ⊆ crowd n r m' := fun _ ⟨c,hc⟩ => ⟨c,h.trans hc⟩

/-- Three changed velocities change the number by at most three. -/
lemma crowd_redraw (v : Gas n) (y z : Gas 1) (h : redraw v y ∈ crowd n r (m+3)) :
    redraw v z ∈ crowd n r m := by
  classical
  obtain ⟨c,hc⟩ := h
  refine ⟨c,?_⟩
  let A := Finset.univ.filter fun j => ‖redraw v y j - c‖ < r
  let D : Finset (Idx n) := {0,1,2}
  have h1 : A \ D ⊆ Finset.univ.filter fun j => ‖redraw v z j - c‖ < r := fun j hj => by
    obtain ⟨h1,h2⟩ := Finset.mem_sdiff.mp hj
    have h3 : j ≠ 0 ∧ j ≠ 1 ∧ j ≠ 2 := by simpa [D] using h2
    have e (w : Gas 1) : redraw v w j = v j := by
      unfold redraw; simp only [h3.1,h3.2.1,h3.2.2,ite_false]
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ j,?_⟩
    have := (Finset.mem_filter.mp h1).2
    rw [e] at this ⊢
    exact this
  have h2 := Finset.card_le_card h1
  have h3 : A.card ≤ (A \ D).card + 3 := by
    have a1 := Finset.card_le_card_sdiff_add_card (s:=A) (t:=D)
    have a2 : D.card ≤ 3 := Finset.card_le_three
    omega
  have h4 : m+3 ≤ A.card := hc
  exact (show m ≤ (A \ D).card by omega).trans h2

lemma inside_perm (r : ℝ) (e : Equiv.Perm (Idx n)) (v : Gas n) (c : V) : inside r (v ∘ e) c = inside r v c := by
  classical
  unfold inside
  refine Finset.card_bij (fun j _ => e j) (fun j hj => ?_) (fun _ _ _ _ h => e.injective h) fun j hj => ?_
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hj).2⟩
  · refine ⟨e.symm j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,e.apply_symm_apply j⟩
    have := (Finset.mem_filter.mp hj).2
    simpa using this

lemma crowd_perm (e : Equiv.Perm (Idx n)) (v : Gas n) : v ∘ e ∈ crowd n r m ↔ v ∈ crowd n r m := by
  change (∃ c, m ≤ inside r (v ∘ e) c) ↔ ∃ c, m ≤ inside r v c
  simp only [inside_perm]

open Classical in
/-- The density, replaced by 1 in the crowded states. -/
def thin (r : ℝ) (m : ℕ) (f : Gas n → ℝ) (v : Gas n) : ℝ := if v ∈ crowd n r m then 1 else f v

lemma thin_box (hf : Boxed f B) : Boxed (thin r m f) (max B 1) := by
  classical
  refine ⟨Measurable.ite (crowd_meas r m) measurable_const hf.meas,fun v => ?_⟩
  unfold thin; split
  · exact ⟨zero_le_one,le_max_right _ _⟩
  · exact ⟨(hf.bound v).1,(hf.bound v).2.trans (le_max_left _ _)⟩

lemma thin_invariant (hs : invariant f) : invariant (thin r m f) := fun e v => by
  classical
  unfold thin
  simp only [crowd_perm,hs e v]

lemma thin_le (hf : ∀ v, 0 ≤ f v) (v : Gas n) : thin r m f v ≤ f v+1 := by
  classical
  unfold thin; split
  · linarith [hf v]
  · linarith

lemma eta_one : eta (1:ℝ) = 0 := by unfold eta; simp

lemma triple_small {v : Gas n} : ∀ i : Idx n, i = 0 ∨ i = 1 ∨ i = 2 →
    ‖v i - tripleMean v‖^2 ≤ tripleEnergy v := by
  intro i hi
  change _ ≤ ‖v 0 - tripleMean v‖^2 + ‖v 1 - tripleMean v‖^2 + ‖v 2 - tripleMean v‖^2
  rcases hi with rfl | rfl | rfl <;> linarith [sq_nonneg ‖v 0 - tripleMean v‖,
    sq_nonneg ‖v 1 - tripleMean v‖,sq_nonneg ‖v 2 - tripleMean v‖]

/-- Outside of the crowded states a fourth particle gives a weight to each triple. -/
lemma weight_outside (hγ : 0 < γ) (hg : γ ≤ 1) (hr : 0 < r) (hr1 : r ≤ 1) (hm : 4*m ≤ 3*(n+2)) {v : Gas n}
    (h : v ∉ crowd n r m) : r^γ/16 ≤ meanWeight γ v := by
  classical
  have hN : 0 < Count n := by unfold Count; positivity
  have h4 (j : Idx n) : 0 ≤ fourEnergy v j := by unfold fourEnergy tripleEnergy; positivity
  have hrγ : 0 < r^γ := rpow_pos_of_pos hr _
  have hpow {x c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hx : c*r^2 ≤ x) : c*r^γ ≤ x^(γ/2) := by
    have a1 := rpow_le_rpow (by positivity) hx (show 0 ≤ γ/2 by linarith)
    rw [mul_rpow hc.le (sq_nonneg r)] at a1
    have a2 : (r^2)^(γ/2) = r^γ := by
      rw [← rpow_two,← rpow_mul hr.le]; congr 1; ring
    have a3 : c ≤ c^(γ/2) := by
      have := rpow_le_rpow_of_exponent_ge hc hc1 (show γ/2 ≤ 1 by linarith)
      rwa [rpow_one] at this
    rw [a2] at a1
    exact (mul_le_mul_of_nonneg_right a3 hrγ.le).trans a1
  unfold meanWeight
  rw [inv_mul_eq_div,le_div_iff₀ hN]
  by_cases he : r^2/4 ≤ tripleEnergy v
  · have h1 (j : Idx n) : 1/4*r^γ ≤ fourEnergy v j^(γ/2) := by
      refine hpow (by norm_num) (by norm_num) ?_
      unfold fourEnergy; nlinarith [sq_nonneg ‖v j - tripleMean v‖]
    have h2 := Finset.sum_le_sum fun j (_ : j ∈ (Finset.univ : Finset (Idx n))) => h1 j
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h2
    refine le_trans ?_ h2
    change _ ≤ Count n*(1/4*r^γ)
    have : 0 ≤ Count n*r^γ := by positivity
    linarith
  · let A := Finset.univ.filter fun j => ‖v j - tripleMean v‖ < r
    have hA : A.card < m := by
      by_contra hn; exact h ⟨tripleMean v,not_lt.mp hn⟩
    have hAc : n+2 ≤ 4*Aᶜ.card := by rw [Finset.card_compl,Fintype.card_fin]; omega
    have h1 : ∀ j ∈ Aᶜ, 3/4*r^γ ≤ fourEnergy v j^(γ/2) := fun j hj => by
      have hj' : r ≤ ‖v j - tripleMean v‖ := by
        by_contra hn
        exact Finset.mem_compl.mp hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j,not_le.mp hn⟩)
      refine hpow (by norm_num) (by norm_num) ?_
      have := pow_le_pow_left₀ hr.le hj' 2
      have h0 : 0 ≤ tripleEnergy v := Tell.triple_nonneg v
      unfold fourEnergy; linarith
    have h2 := Finset.sum_le_sum h1
    rw [Finset.sum_const,nsmul_eq_mul] at h2
    have h3 : (∑ j ∈ Aᶜ, fourEnergy v j^(γ/2)) ≤ ∑ j, fourEnergy v j^(γ/2) :=
      Finset.sum_le_univ_sum_of_nonneg fun j => rpow_nonneg (h4 j) _
    have h5 : Count n ≤ 4*(Aᶜ.card:ℝ) := by unfold Count; exact_mod_cast hAc
    have h6 := mul_le_mul_of_nonneg_right h5 hrγ.le
    have h7 : 0 ≤ (Aᶜ.card:ℝ)*r^γ := by positivity
    linarith

/-- Each state lies on the orbit of its first triple. -/
lemma redraw_self (hn : 2 ≤ n) (v : Gas n) : ∃ y, redraw v y = v := by
  let s := Peel.scale v
  let y : Gas 1 := fun k => s⁻¹ • ((if k = 0 then v 0 else if k = 1 then v 1 else v 2) - tripleMean v)
  have key (i : Idx n) (hi : i = 0 ∨ i = 1 ∨ i = 2) :
      tripleMean v + s • (s⁻¹ • (v i - tripleMean v)) = v i := by
    by_cases hs : s = 0
    · have h1 : tripleEnergy v = 0 := by
        have h2 : √(tripleEnergy v/9) = 0 := hs
        rw [sqrt_eq_zero (by have := Tell.triple_nonneg v; positivity)] at h2
        linarith
      have h3 := triple_small (v:=v) i hi
      rw [h1] at h3
      have h4 : v i - tripleMean v = 0 := norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp
        (le_antisymm h3 (sq_nonneg _)))
      rw [h4,smul_zero,smul_zero,add_zero,sub_eq_zero.mp h4]
    · rw [smul_smul,mul_inv_cancel₀ hs,one_smul]; abel
  obtain ⟨h01,h02,h12⟩ := distinct hn
  refine ⟨y,funext fun i => ?_⟩
  unfold redraw
  dsimp only
  by_cases h0 : i = 0
  · subst h0; rw [ite_eq_left rfl]; exact key 0 (Or.inl rfl)
  by_cases h1 : i = 1
  · subst h1; rw [ite_eq_right h0,ite_eq_left rfl]; exact key 1 (Or.inr (Or.inl rfl))
  by_cases h2 : i = 2
  · subst h2; rw [ite_eq_right h0,ite_eq_right h1,ite_eq_left rfl]; exact key 2 (Or.inr (Or.inr rfl))
  · rw [ite_eq_right h0,ite_eq_right h1,ite_eq_right h2]

lemma decay_weight (ha : 0 < a) (ha1 : a ≤ 1) (v : Gas n) :
    0 ≤ exp (-a*tripleSq v)*weight 2 v ∧ exp (-a*tripleSq v)*weight 2 v ≤ 1/a := by
  have h1 : tripleEnergy v ≤ tripleSq v := by
    rw [raw3]; linarith [sq_nonneg ‖tripleMean v‖]
  have h0 := Tell.triple_nonneg v
  rw [Tell.weight_two]
  refine ⟨mul_nonneg (exp_pos _).le (by linarith),?_⟩
  have h2 := add_one_le_exp (a*tripleSq v)
  have h3 : exp (-a*tripleSq v) = (exp (a*tripleSq v))⁻¹ := by rw [← exp_neg]; congr 1; ring
  rw [h3,inv_mul_eq_div,div_le_div_iff₀ (exp_pos _) ha]
  have h4 := mul_le_mul_of_nonneg_left h1 ha.le
  linarith

/-- The cost of one triple after the change in the crowded states. -/
theorem triple_cost (hγ : 0 < γ) (hg : γ ≤ 1) (hr : 0 < r) (hr1 : r ≤ 1) (hm : 4*(m+3) ≤ 3*(n+2))
    (ha : 0 < a) (ha1 : a ≤ 1) (hn : 2 ≤ n) (hf : Boxed f B) (v : Gas n) :
    exp (-a*tripleSq v)*(weight 2 v*gap (thin r (m+3) f) v) ≤
      16/(a*r^γ)*(meanWeight γ v*gap f v) +
      1/a*average (fun w => (crowd n r m \ crowd n r (m+3)).indicator (fun w => eta (f w)) w) v := by
  classical
  let _ := gas_probability 1
  obtain ⟨d0,d1⟩ := decay_weight ha ha1 v
  have hrγ : 0 < r^γ := rpow_pos_of_pos hr _
  have hg1 := gap_nonneg hf v
  have hmw : 0 ≤ meanWeight γ v := by
    unfold meanWeight fourEnergy tripleEnergy Count; positivity
  have t1 : 0 ≤ 16/(a*r^γ)*(meanWeight γ v*gap f v) := by positivity
  let U := crowd n r m \ crowd n r (m+3)
  have hη (w : Gas n) : 0 ≤ U.indicator (fun w => eta (f w)) w :=
    indicator_nonneg (fun w _ => eta_nonneg (hf.bound w).1) w
  have t2 : 0 ≤ 1/a*average (fun w => U.indicator (fun w => eta (f w)) w) v :=
    mul_nonneg (by positivity) (integral_nonneg fun y => hη _)
  have hbt := thin_box (r:=r) (m:=m+3) hf
  rw [← mul_assoc]
  by_cases h1 : ∀ y, redraw v y ∉ crowd n r (m+3)
  · -- no state of the orbit is crowded
    have e : gap (thin r (m+3) f) v = gap f v := by
      unfold gap; congr 1; funext y; exact ite_eq_right (h1 y)
    rw [e]
    have hw : r^γ/16 ≤ meanWeight γ v := by
      obtain ⟨y,hy⟩ := redraw_self hn v
      have hv := h1 y
      rw [hy] at hv
      exact weight_outside hγ hg hr hr1 hm hv
    have h3 : exp (-a*tripleSq v)*weight 2 v ≤ 16/(a*r^γ)*meanWeight γ v := by
      refine d1.trans ?_
      have := mul_le_mul_of_nonneg_left hw (show 0 ≤ 16/(a*r^γ) by positivity)
      refine le_trans (le_of_eq ?_) this
      field_simp
    have := mul_le_mul_of_nonneg_right h3 hg1
    linarith
  push Not at h1
  obtain ⟨y₀,hy₀⟩ := h1
  have hm2 (y : Gas 1) : redraw v y ∈ crowd n r m := crowd_redraw v y₀ y hy₀
  have hgap : gap (thin r (m+3) f) v ≤ average (fun w => U.indicator (fun w => eta (f w)) w) v := by
    have ho := orbit_box hbt v
    have h2 : gap (thin r (m+3) f) v ≤ ∫ y, eta (thin r (m+3) f (redraw v y)) ∂πN 1 := by
      have j1 : Integrable (fun y => thin r (m+3) f (redraw v y)*log (thin r (m+3) f (redraw v y)) -
        thin r (m+3) f (redraw v y)) (πN 1) := ho.entropy.sub ho.integrable
      have e1 : (∫ y, eta (thin r (m+3) f (redraw v y)) ∂πN 1) =
          gap (thin r (m+3) f) v + eta (∫ y, thin r (m+3) f (redraw v y) ∂πN 1) := by
        unfold eta
        rw [integral_add j1 (integrable_const 1),integral_sub ho.entropy ho.integrable]
        unfold gap rawEntropy H
        simp only [integral_const,probReal_univ,smul_eq_mul,mul_one]
        ring
      rw [e1]
      linarith [eta_nonneg (ho.mean (μ:=πN 1)).1]
    refine h2.trans (le_of_eq (integral_congr_ae (ae_of_all _ fun y => ?_)))
    dsimp only
    unfold thin
    by_cases hy : redraw v y ∈ crowd n r (m+3)
    · rw [ite_eq_left hy,eta_one,indicator_of_notMem (show redraw v y ∉ U from fun h => h.2 hy)]
    · rw [ite_eq_right hy,indicator_of_mem (show redraw v y ∈ U from ⟨hm2 y,hy⟩)]
  have h3 := mul_le_mul d1 hgap (gap_nonneg hbt v) (by positivity)
  linarith

end KacRelaxation.Crowd
