-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.PeelMarginal
public import KacRelaxation.Proofs.PeelResidual
public import KacRelaxation.Proofs.PeelTail
public import KacRelaxation.Proofs.PeelSymmetry
public import KacRelaxation.Proofs.EntropyDual

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation.Tell

open Peel
open Sphere (Boxed)
open Tightening (eta)
variable {n : ℕ} {a B d : ℝ} {f : Gas n → ℝ} {T : Finset (Idx n)}

/-- Probability to tell a velocity. -/
def chance (a : ℝ) (v : V) : ℝ := 1 - exp (-a*‖v‖^2)

lemma chance_nonneg (ha : 0 ≤ a) (v : V) : 0 ≤ chance a v := by
  have : exp (-a*‖v‖^2) ≤ 1 := exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖v‖])
  unfold chance; linarith

lemma chance_le_one (a : ℝ) (v : V) : chance a v ≤ 1 := by
  unfold chance; linarith [exp_pos (-a*‖v‖^2)]

lemma chance_upper (a : ℝ) (v : V) : chance a v ≤ a*‖v‖^2 := by
  unfold chance; linarith [add_one_le_exp (-a*‖v‖^2)]

lemma chance_meas (a : ℝ) : Measurable (chance a) := by unfold chance; fun_prop

/-- Probability that exactly the particles in T are told. -/
def told (a : ℝ) (T : Finset (Idx n)) (v : Gas n) : ℝ :=
  (∏ i ∈ T, chance a (v i)) * ∏ i ∈ Tᶜ, exp (-a*‖v i‖^2)

lemma told_nonneg (ha : 0 ≤ a) (T : Finset (Idx n)) (v : Gas n) : 0 ≤ told a T v :=
  mul_nonneg (Finset.prod_nonneg fun _ _ => chance_nonneg ha _)
    (Finset.prod_nonneg fun _ _ => (exp_pos _).le)

lemma told_meas (a : ℝ) (T : Finset (Idx n)) : Measurable (told a T) := by
  unfold told chance; fun_prop

lemma told_sum (a : ℝ) (v : Gas n) : (∑ T, told a T v) = 1 := by
  have h := Finset.prod_add (fun i => chance a (v i)) (fun i => exp (-a*‖v i‖^2)) Finset.univ
  have h1 : (∏ i : Idx n, (chance a (v i) + exp (-a*‖v i‖^2))) = 1 :=
    Finset.prod_eq_one fun i _ => by unfold chance; ring
  rw [h1,Finset.powerset_univ] at h
  rw [h]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [told,Finset.compl_eq_univ_sdiff]

lemma told_le_one (ha : 0 ≤ a) (T : Finset (Idx n)) (v : Gas n) : told a T v ≤ 1 := by
  rw [← told_sum a v]
  exact Finset.single_le_sum (f:=fun T => told a T v) (fun T _ => told_nonneg ha T v)
    (Finset.mem_univ T)

/-- The weight as a function of the told velocities, on the sphere. -/
def toldData (a : ℝ) (T : Finset (Idx n)) (x : Data T) : ℝ :=
  (∏ i, chance a (x i)) * exp (-a*(3*Count n - observed x))

lemma toldData_eq (a : ℝ) (T : Finset (Idx n)) {v : Gas n} (hv : energy v = 3*Count n) :
    toldData a T (readout T v) = told a T v := by
  unfold toldData told
  congr 1
  · rw [Finset.univ_eq_attach]
    exact Finset.prod_attach T (fun i => chance a (v i))
  · rw [← exp_sum,observed_readout,← hv]
    congr 1
    rw [← Finset.mul_sum]
    congr 1
    unfold energy load
    rw [← Finset.sum_add_sum_compl T]
    ring

lemma toldData_meas (a : ℝ) (T : Finset (Idx n)) : Measurable (toldData a T) := by
  unfold toldData observed chance; fun_prop

/-- Few particles are told and they do not have much energy. -/
def good (T : Finset (Idx n)) (v : Gas n) : Prop := 16*T.card ≤ n+2 ∧ load T v ≤ Count n

open Classical in
def share (a : ℝ) (T : Finset (Idx n)) (v : Gas n) : ℝ := if good T v then told a T v else 0

lemma good_meas (T : Finset (Idx n)) : MeasurableSet {v : Gas n | good T v} := by
  by_cases h : 16*T.card ≤ n+2
  · have : {v : Gas n | good T v} = {v | load T v ≤ Count n} := by ext v; simp [good,h]
    rw [this]; exact measurableSet_le (load_meas T) measurable_const
  · have : {v : Gas n | good T v} = ∅ := by ext v; simp [good,h]
    rw [this]; exact MeasurableSet.empty

lemma share_meas (a : ℝ) (T : Finset (Idx n)) : Measurable (share a T) := by
  classical
  unfold share
  exact Measurable.ite (good_meas T) (told_meas a T) measurable_const

lemma share_nonneg (ha : 0 ≤ a) (T : Finset (Idx n)) (v : Gas n) : 0 ≤ share a T v := by
  unfold share; split
  · exact told_nonneg ha T v
  · exact le_rfl

lemma share_le (ha : 0 ≤ a) (T : Finset (Idx n)) (v : Gas n) : share a T v ≤ told a T v := by
  unfold share; split
  · exact le_rfl
  · exact told_nonneg ha T v

/-- Probability that too much is told. -/
def excessive (a : ℝ) (v : Gas n) : ℝ := 1 - ∑ T, share a T v

lemma tripleSq_eq (v : Gas n) : tripleSq v = ‖v 0‖^2+‖v 1‖^2+‖v 2‖^2 := rfl

/-- A triple stays untold with the probability exp(-a s). -/
lemma eligible_share (hn : 2 ≤ n) (ha : 0 ≤ a) (v : Gas n) :
    (∑ T, if eligible T then share a T v else 0) ≤ exp (-a*tripleSq v) := by
  let q := fun i : Idx n => if i = 0 ∨ i = 1 ∨ i = 2 then 0 else chance a (v i)
  let e := fun i : Idx n => exp (-a*‖v i‖^2)
  have h := Finset.prod_add q e Finset.univ
  obtain ⟨h01,h02,h12⟩ := distinct hn
  have hle : (∏ i, (q i+e i)) = exp (-a*tripleSq v) := by
    have : ∀ i : Idx n, q i+e i = if i ∈ ({0,1,2} : Finset (Idx n)) then e i else 1 := fun i => by
      unfold q
      by_cases hi : i = 0 ∨ i = 1 ∨ i = 2
      · rw [ite_eq_left hi,ite_eq_left (by simpa using hi),zero_add]
      · rw [ite_eq_right hi,ite_eq_right (by simpa using hi)]
        unfold chance e; ring
    simp only [this]
    rw [Finset.prod_ite_mem,Finset.univ_inter,Finset.prod_insert (by simp [h01,h02]),
      Finset.prod_insert (by simp [h12]),Finset.prod_singleton,tripleSq_eq]
    unfold e
    rw [← exp_add,← exp_add]
    congr 1; ring
  rw [← hle,h,Finset.powerset_univ]
  refine Finset.sum_le_sum fun T _ => ?_
  have hq0 (i : Idx n) : 0 ≤ q i := by
    unfold q; split
    · exact le_rfl
    · exact chance_nonneg ha _
  split
  · rename_i hT
    refine (share_le ha T v).trans (le_of_eq ?_)
    unfold told
    rw [← Finset.compl_eq_univ_sdiff]
    congr 1
    refine Finset.prod_congr rfl fun i hi => ?_
    unfold q
    rw [ite_eq_right]
    rintro (rfl | rfl | rfl)
    · exact hT.1 hi
    · exact hT.2.1 hi
    · exact hT.2.2 hi
  · exact mul_nonneg (Finset.prod_nonneg fun i _ => hq0 i) (Finset.prod_nonneg fun _ _ => (exp_pos _).le)

/-- Sums over all sets are bounded by sums over the sets outside of one triple. -/
lemma sum_eligible {b : Finset (Idx n) → ℝ} (h0 : ∀ T, 0 ≤ b T)
    (hp : ∀ (e : Equiv.Perm (Idx n)) T, b (e.finsetCongr T) = b T)
    (hz : ∀ T, ¬ 16*T.card ≤ n+2 → b T = 0) :
    (∑ T, b T) ≤ 2*∑ T, if eligible T then b T else 0 := by
  let miss := fun i : Idx n => ∑ T : Finset (Idx n), if i ∈ T then b T else 0
  have he (i j : Idx n) : miss i = miss j := by
    let e := Equiv.swap i j
    unfold miss
    conv_rhs => rw [← Equiv.sum_comp e.finsetCongr]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [hp]
    have h : j ∈ e.finsetCongr T ↔ i ∈ T := by
      change j ∈ T.map e.toEmbedding ↔ i ∈ T
      simp [e]
    simp only [h]
  have hm (i : Idx n) : 16*miss i ≤ ∑ T, b T := by
    have h1 : (∑ j, miss j) = Count n*miss i := by
      simp only [fun j => he j i,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Count]
    have hn : 0 < Count n := by unfold Count; positivity
    apply (mul_le_mul_iff_right₀ hn).mp
    rw [mul_left_comm,← h1]
    unfold miss
    rw [Finset.sum_comm,Finset.mul_sum,Finset.mul_sum]
    refine Finset.sum_le_sum fun T _ => ?_
    rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,
      nsmul_eq_mul,← mul_assoc]
    by_cases hT : 16*T.card ≤ n+2
    · refine mul_le_mul_of_nonneg_right ?_ (h0 T)
      unfold Count; exact_mod_cast hT
    · rw [hz T hT,mul_zero,mul_zero]
  have hh : (∑ T, b T) ≤ (∑ T, if eligible T then b T else 0) + miss 0 + miss 1 + miss 2 := by
    unfold miss
    rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun T _ => ?_
    have := h0 T
    unfold eligible
    split_ifs <;> first | linarith | tauto
  have hpos : 0 ≤ ∑ T, b T := Finset.sum_nonneg fun T _ => h0 T
  linarith [hm 0,hm 1,hm 2]

lemma share_perm (e : Equiv.Perm (Idx n)) (T : Finset (Idx n)) (v : Gas n) :
    share a (e.finsetCongr T) v = share a T (v ∘ e) := by
  classical
  have hl : load (e.finsetCongr T) v = load T (v ∘ e) := by
    simp only [load,Equiv.finsetCongr_apply,Finset.sum_map,Function.comp_apply,Equiv.coe_toEmbedding]
  have hc : (e.finsetCongr T).card = T.card := by simp [Equiv.finsetCongr_apply]
  have hw : told a (e.finsetCongr T) v = told a T (v ∘ e) := by
    unfold told
    have : (e.finsetCongr T)ᶜ = e.finsetCongr Tᶜ := by
      ext i
      obtain ⟨j,rfl⟩ := e.surjective i
      simp [Equiv.finsetCongr_apply]
    rw [this]
    simp only [Equiv.finsetCongr_apply,Finset.prod_map,Function.comp_apply,Equiv.coe_toEmbedding]
  unfold share good
  rw [hl,hc,hw]

/-- Part of the entropy that belongs to the told set T. -/
def portion (a : ℝ) (f : Gas n → ℝ) (T : Finset (Idx n)) : ℝ :=
  ∫ v, share a T v * eta (f v) ∂πN n

lemma eta_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ eta x := by
  have := InformationTheory.klFun_nonneg hx
  unfold InformationTheory.klFun at this
  unfold eta; linarith

lemma eta_meas : Measurable eta := by unfold eta; fun_prop

lemma eta_int (hf : Boxed f B) : Integrable (fun v => eta (f v)) (πN n) := by
  let _ := gas_probability n
  unfold eta
  exact (hf.entropy.sub hf.integrable).add (integrable_const 1)

lemma share_int (ha : 0 ≤ a) (T : Finset (Idx n)) {g : Gas n → ℝ} (hg : Integrable g (πN n)) :
    Integrable (fun v => share a T v * g v) (πN n) :=
  weight_int hg (share_meas a T) (B:=1) (ae_of_all _ fun v => by
    rw [abs_of_nonneg (share_nonneg ha T v)]
    exact (share_le ha T v).trans (told_le_one ha T v))

/-- The same for a function that is not a density. -/
lemma eta_portions (ha : 0 ≤ a) (hf : Boxed f B) (hs : invariant f):
    (∫ v, eta (f v) ∂πN n) ≤ 2*(∑ T, if eligible T then portion a f T else 0) +
      ∫ v, excessive a v * eta (f v) ∂πN n := by
  let _ := gas_probability n
  have hη := eta_int hf
  have h2 : (∫ v, eta (f v) ∂πN n) = (∑ T, portion a f T) + ∫ v, excessive a v * eta (f v) ∂πN n := by
    have hi (T : Finset (Idx n)) := share_int ha T hη
    have hie : Integrable (fun v => excessive a v * eta (f v)) (πN n) := by
      unfold excessive
      simp only [sub_mul,one_mul,Finset.sum_mul]
      exact hη.sub (integrable_finsetSum _ fun T _ => hi T)
    unfold portion
    rw [← integral_finsetSum _ fun T _ => hi T,← integral_add (integrable_finsetSum _ fun T _ => hi T) hie]
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    dsimp only
    rw [← Finset.sum_mul,← add_mul]
    unfold excessive; ring
  rw [h2]
  refine add_le_add (sum_eligible (fun T => ?_) (fun e T => ?_) fun T hT => ?_) le_rfl
  · exact integral_nonneg fun v => mul_nonneg (share_nonneg ha T v) (eta_nonneg (hf.bound v).1)
  · unfold portion
    rw [← perm_int (g:=fun v => share a T v * eta (f v))
      ((share_meas a T).mul (eta_meas.comp hf.meas)) e]
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    dsimp only
    rw [share_perm,hs e v]
  · unfold portion
    have : ∀ v, share a T v = 0 := fun v => by
      unfold share good; rw [ite_eq_right fun h => hT h.1]
    simp only [this,zero_mul,integral_zero]

/-- The entropy is a sum over the told sets, and one fixed triple outside is enough. -/
lemma entropy_portions (ha : 0 ≤ a) (hf : Boxed f B) (hs : invariant f) (hd : Density (πN n) f) :
    H (πN n) f ≤ 2*(∑ T, if eligible T then portion a f T else 0) +
      ∫ v, excessive a v * eta (f v) ∂πN n := by
  let _ := gas_probability n
  have hη := eta_int hf
  have h1 : H (πN n) f = ∫ v, eta (f v) ∂πN n := by
    have i1 : Integrable (fun v => f v * log (f v) - f v) (πN n) := hf.entropy.sub hf.integrable
    unfold eta H
    rw [integral_add i1 (integrable_const 1),
      integral_sub hf.entropy hf.integrable,hd.mass]
    simp
  have h2 : (∫ v, eta (f v) ∂πN n) = (∑ T, portion a f T) + ∫ v, excessive a v * eta (f v) ∂πN n := by
    have hi (T : Finset (Idx n)) := share_int ha T hη
    have hie : Integrable (fun v => excessive a v * eta (f v)) (πN n) := by
      unfold excessive
      simp only [sub_mul,one_mul,Finset.sum_mul]
      exact hη.sub (integrable_finsetSum _ fun T _ => hi T)
    unfold portion
    rw [← integral_finsetSum _ fun T _ => hi T,← integral_add (integrable_finsetSum _ fun T _ => hi T) hie]
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    dsimp only
    rw [← Finset.sum_mul,← add_mul]
    unfold excessive; ring
  rw [h1,h2]
  refine add_le_add (sum_eligible (fun T => ?_) (fun e T => ?_) fun T hT => ?_) le_rfl
  · exact integral_nonneg fun v => mul_nonneg (share_nonneg ha T v) (eta_nonneg (hf.bound v).1)
  · unfold portion
    rw [← perm_int (g:=fun v => share a T v * eta (f v))
      ((share_meas a T).mul (eta_meas.comp hf.meas)) e]
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    dsimp only
    rw [share_perm,hs e v]
  · unfold portion
    have : ∀ v, share a T v = 0 := fun v => by
      unfold share good; rw [ite_eq_right fun h => hT h.1]
    simp only [this,zero_mul,integral_zero]

end KacRelaxation.Tell
