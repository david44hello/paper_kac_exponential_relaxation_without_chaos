-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.TellWeight
public import KacRelaxation.Proofs.FastEvolve

@[expose] public section
noncomputable section
open Real Set MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KacRelaxation.Tell

open Fast
variable {n : ℕ} {a l σ D : ℝ} {G : Gas n → ℝ≥0∞} {B : ℝ≥0∞} {S T : Finset (Idx n)}

open Classical in
/-- One factor in the choice of the told particles. A slow particle can be told only if it is in S. -/
def factor (a l σ : ℝ) (S T : Finset (Idx n)) (x : Gas n) (i : Idx n) : ℝ :=
  if l < ‖x i‖^2 then (if i ∈ T then chance a (x i) else 1 - chance a (x i))
  else if i ∈ S then (if i ∈ T then chance a (x i)/σ else 1 - chance a (x i)/σ)
  else (if i ∈ T then 0 else 1)

def choose (a l σ : ℝ) (S T : Finset (Idx n)) (x : Gas n) : ℝ := ∏ i, factor a l σ S T x i

def coin (σ : ℝ) (S : Finset (Idx n)) : ℝ := σ^S.card*(1-σ)^Sᶜ.card

lemma factor_nonneg (ha : 0 ≤ a) (hσ : 0 < σ) (h : a*l ≤ σ) (x : Gas n) (i : Idx n) :
    0 ≤ factor a l σ S T x i := by
  classical
  have h0 := chance_nonneg ha (x i)
  have h1 := chance_le_one a (x i)
  unfold factor
  split_ifs with h2 h3 h4 h5
  · exact h0
  · linarith
  · positivity
  · have h6 : chance a (x i) ≤ σ := (chance_upper a (x i)).trans
      ((mul_le_mul_of_nonneg_left (not_lt.mp h2) ha).trans h)
    have : chance a (x i)/σ ≤ 1 := (div_le_one hσ).mpr h6
    linarith
  · exact le_rfl
  · exact zero_le_one

lemma choose_nonneg (ha : 0 ≤ a) (hσ : 0 < σ) (h : a*l ≤ σ) (S T : Finset (Idx n)) (x : Gas n) :
    0 ≤ choose a l σ S T x := Finset.prod_nonneg fun i _ => factor_nonneg ha hσ h x i

lemma coin_nonneg (hσ : 0 ≤ σ) (hσ1 : σ ≤ 1) (S : Finset (Idx n)) : 0 ≤ coin σ S :=
  mul_nonneg (pow_nonneg hσ _) (pow_nonneg (by linarith) _)

lemma factor_meas (a l σ : ℝ) (S T : Finset (Idx n)) (i : Idx n) :
    Measurable (fun x => factor a l σ S T x i) := by
  classical
  have h1 : Measurable (fun x : Gas n => chance a (x i)) :=
    (chance_meas a).comp (measurable_pi_apply i)
  have h2 : MeasurableSet {x : Gas n | l < ‖x i‖^2} := measurableSet_lt measurable_const (by fun_prop)
  unfold factor
  refine Measurable.ite h2 ?_ ?_
  · by_cases hT : i ∈ T
    · simp only [hT,ite_true]; exact h1
    · simp only [hT,ite_false]; exact measurable_const.sub h1
  · by_cases hS : i ∈ S
    · by_cases hT : i ∈ T
      · simp only [hS,hT,ite_true]; exact h1.div_const σ
      · simp only [hS,hT,ite_true,ite_false]; exact measurable_const.sub (h1.div_const σ)
    · simp only [hS,ite_false]; exact measurable_const

lemma choose_meas (a l σ : ℝ) (S T : Finset (Idx n)) : Measurable (choose a l σ S T) :=
  Finset.measurable_prod _ fun i _ => factor_meas a l σ S T i

/-- For given S the probabilities add up to 1. -/
lemma choose_sum (a l σ : ℝ) (S : Finset (Idx n)) (x : Gas n) : (∑ T, choose a l σ S T x) = 1 := by
  classical
  let p := fun i => factor a l σ S {i} x i
  let q := fun i => factor a l σ S ∅ x i
  have h := Finset.prod_add p q Finset.univ
  have h1 : (∏ i, (p i+q i)) = 1 := Finset.prod_eq_one fun i _ => by
    unfold p q factor
    simp only [Finset.mem_singleton,Finset.notMem_empty,ite_true,ite_false]
    split_ifs <;> ring
  rw [h1,Finset.powerset_univ] at h
  rw [h]
  refine Finset.sum_congr rfl fun T _ => ?_
  unfold choose
  rw [← Finset.prod_mul_prod_compl T,Finset.compl_eq_univ_sdiff]
  congr 1
  · refine Finset.prod_congr rfl fun i hi => ?_
    unfold p factor
    simp only [hi,Finset.mem_singleton,ite_true]
  · refine Finset.prod_congr rfl fun i hi => ?_
    have hi' : i ∉ T := (Finset.mem_sdiff.mp hi).2
    unfold q factor
    simp only [hi',Finset.notMem_empty,ite_false]

/-- The mean over the random set S gives the original probabilities. -/
lemma coin_choose (hσ : 0 < σ) (T : Finset (Idx n)) (x : Gas n) :
    (∑ S, coin σ S * choose a l σ S T x) = told a T x := by
  classical
  let p := fun i => σ*factor a l σ {i} T x i
  let q := fun i => (1-σ)*factor a l σ ∅ T x i
  have h := Finset.prod_add p q Finset.univ
  have h1 : (∏ i, (p i+q i)) = told a T x := by
    unfold told
    rw [← Finset.prod_mul_prod_compl T]
    congr 1
    · refine Finset.prod_congr rfl fun i hi => ?_
      unfold p q factor
      simp only [Finset.mem_singleton,Finset.notMem_empty,ite_true,ite_false,hi]
      split_ifs
      · ring
      · field_simp; ring
    · refine Finset.prod_congr rfl fun i hi => ?_
      have hi' : i ∉ T := Finset.mem_compl.mp hi
      have he : exp (-a*‖x i‖^2) = 1 - chance a (x i) := by unfold chance; ring
      rw [he]
      unfold p q factor
      simp only [Finset.mem_singleton,Finset.notMem_empty,ite_true,ite_false,hi']
      split_ifs
      · ring
      · field_simp; ring
  rw [h1,Finset.powerset_univ] at h
  rw [h]
  refine Finset.sum_congr rfl fun S _ => ?_
  unfold choose coin p q
  rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib,Finset.prod_const,Finset.prod_const,
    ← Finset.prod_mul_prod_compl S (fun i => factor a l σ S T x i),← Finset.compl_eq_univ_sdiff]
  have e1 : (∏ i ∈ S, factor a l σ {i} T x i) = ∏ i ∈ S, factor a l σ S T x i :=
    Finset.prod_congr rfl fun i hi => by unfold factor; simp only [hi,Finset.mem_singleton,ite_true]
  have e2 : (∏ i ∈ Sᶜ, factor a l σ ∅ T x i) = ∏ i ∈ Sᶜ, factor a l σ S T x i :=
    Finset.prod_congr rfl fun i hi => by
      have hi' : i ∉ S := Finset.mem_compl.mp hi
      unfold factor; simp only [hi',Finset.notMem_empty,ite_false]
  rw [e1,e2]; ring

/-- A function of the told velocities. -/
def Local (T : Finset (Idx n)) (θ : Gas n → ℝ) : Prop :=
  ∀ x y : Gas n, (∀ i ∈ T, x i = y i) → θ x = θ y

/-- The told velocities are known from the fast data and the velocities in S. -/
lemma choose_sees {θ : Gas n → ℝ} (hθ : Local T θ) (φ : ℝ → ℝ) :
    ∀ x y : Gas n, (∀ i, l < ‖x i‖^2 ∨ l < ‖y i‖^2 ∨ i ∈ S → x i = y i) →
      choose a l σ S T x * φ (θ x) = choose a l σ S T y * φ (θ y) := by
  classical
  intro x y h
  have hf (i : Idx n) : factor a l σ S T x i = factor a l σ S T y i := by
    unfold factor
    by_cases h1 : l < ‖x i‖^2
    · rw [h i (Or.inl h1)]
    by_cases h2 : l < ‖y i‖^2
    · rw [h i (Or.inr (Or.inl h2))]
    by_cases h3 : i ∈ S
    · rw [h i (Or.inr (Or.inr h3))]
    simp only [h1,h2,h3,ite_false]
  have hc : choose a l σ S T x = choose a l σ S T y := Finset.prod_congr rfl fun i _ => hf i
  rw [hc]
  by_cases h0 : choose a l σ S T x = 0
  · rw [← hc,h0,zero_mul,zero_mul]
  have : θ x = θ y := hθ x y fun i hi => by
    by_contra hne
    have h1 : ¬ l < ‖x i‖^2 := fun h1 => hne (h i (Or.inl h1))
    have h3 : i ∉ S := fun h3 => hne (h i (Or.inr (Or.inr h3)))
    refine h0 (Finset.prod_eq_zero (Finset.mem_univ i) ?_)
    unfold factor
    simp only [h1,h3,hi,ite_false,ite_true]
  rw [this]

/-- The dual inequality for the told data with a fixed set S. -/
theorem couple_test (ha : 0 ≤ a) (hσ : 0 < σ) (hal : a*l ≤ σ) (hl : 0 < l) (hG : Measurable G)
    (hB : B ≠ ∞) (hGB : ∀ x, G x ≤ B) (S : Finset (Idx n)) {θ : Finset (Idx n) → Gas n → ℝ}
    (hθm : ∀ T, Measurable (θ T)) (hθ : ∀ T, Local T (θ T)) {M : ℝ} (hM : ∀ T x, |θ T x| ≤ M)
    (hfin : (∫⁻ x, rel (hide l S G x) 1 ∂free n) ≠ ∞) :
    (∑ T, ∫ x, choose a l σ S T x * θ T x * (G x).toReal ∂free n) -
      (∑ T, ∫ x, choose a l σ S T x * (exp (θ T x) - 1) ∂free n) ≤
      (∫⁻ x, rel (hide l S G x) 1 ∂free n).toReal := by
  let g := hide l S G
  have hg : Measurable g := hide_meas S hl hG
  have hgB (x) : g x ≤ B := hide_le S hl hGB x
  have hGf (x) : G x ≠ ∞ := ne_top_of_le_ne_top hB (hGB x)
  have hgf (x) : g x ≠ ∞ := ne_top_of_le_ne_top hB (hgB x)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM ∅ 0)
  have hc0 (T : Finset (Idx n)) (x : Gas n) := choose_nonneg ha hσ hal S T x
  have hc1 (T : Finset (Idx n)) (x : Gas n) : choose a l σ S T x ≤ 1 := by
    rw [← choose_sum a l σ S x]
    exact Finset.single_le_sum (f:=fun T => choose a l σ S T x) (fun T _ => hc0 T x) (Finset.mem_univ T)
  have hcm (T : Finset (Idx n)) := choose_meas a l σ S T
  have key (T : Finset (Idx n)) :
      Integrable (fun x => choose a l σ S T x * θ T x * (g x).toReal) (free n) ∧
      (∫ x, choose a l σ S T x * θ T x * (G x).toReal ∂free n) =
        ∫ x, choose a l σ S T x * θ T x * (g x).toReal ∂free n := by
    let ψ := fun x => choose a l σ S T x * θ T x
    have hψ : Measurable ψ := (hcm T).mul (hθm T)
    have hψM (x) : |ψ x| ≤ M := by
      change |choose a l σ S T x * θ T x| ≤ M
      rw [abs_mul,abs_of_nonneg (hc0 T x)]
      calc _ ≤ 1*M := mul_le_mul (hc1 T x) (hM T x) (abs_nonneg _) zero_le_one
        _ = M := one_mul M
    have hs (χ : ℝ → ℝ≥0∞) : Sees l S (fun x => χ (ψ x)) := fun x y h => by
      have : ψ x = ψ y := choose_sees (hθ T) id x y h
      change χ (ψ x) = χ (ψ y)
      rw [this]
    have fin (F : Gas n → ℝ≥0∞) (hF : ∀ x, F x ≤ B) :
        (∫⁻ x, F x * ENNReal.ofReal |ψ x| ∂free n) ≠ ∞ := by
      refine ne_top_of_le_ne_top (b:=B*ENNReal.ofReal M) (ENNReal.mul_ne_top hB ENNReal.ofReal_ne_top) ?_
      exact (lintegral_mono fun x => mul_le_mul' (hF x)
        (ENNReal.ofReal_le_ofReal (hψM x))).trans_eq (by simp)
    obtain ⟨_,e1⟩ := real_split hG hGf hψ (fin G hGB)
    obtain ⟨i2,e2⟩ := real_split hg hgf hψ (fin g hgB)
    have t1 : (∫⁻ x, G x * ENNReal.ofReal (ψ x) ∂free n) = ∫⁻ x, g x * ENNReal.ofReal (ψ x) ∂free n :=
      hide_mean hl hG hψ.ennreal_ofReal (hs ENNReal.ofReal)
    have t2 : (∫⁻ x, G x * ENNReal.ofReal (-ψ x) ∂free n) =
        ∫⁻ x, g x * ENNReal.ofReal (-ψ x) ∂free n :=
      hide_mean hl hG hψ.neg.ennreal_ofReal (hs fun y => ENNReal.ofReal (-y))
    have c (F : Gas n → ℝ≥0∞) : (fun x => ψ x * (F x).toReal) = fun x => (F x).toReal*ψ x := by
      funext x; ring
    change Integrable (fun x => ψ x * (g x).toReal) (free n) ∧
      (∫ x, ψ x * (G x).toReal ∂free n) = ∫ x, ψ x * (g x).toReal ∂free n
    rw [c g,c G,e1,e2,t1,t2]
    exact ⟨i2,rfl⟩
  have ie (T : Finset (Idx n)) : Integrable (fun x => choose a l σ S T x * (exp (θ T x) - 1)) (free n) := by
    refine (integrable_const (exp M+1)).mono' ((hcm T).mul
      ((measurable_exp.comp (hθm T)).sub_const 1)).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hc0 T x)]
    have h1 : |exp (θ T x) - 1| ≤ exp M+1 := by
      have := exp_le_exp.mpr ((le_abs_self _).trans (hM T x))
      have h2 := exp_pos (θ T x)
      have h3 := exp_pos M
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    calc _ ≤ 1*(exp M+1) := mul_le_mul (hc1 T x) h1 (abs_nonneg _) zero_le_one
      _ = _ := one_mul _
  have hrel : (∫⁻ x, rel (g x) 1 ∂free n) = ∫⁻ x, ENNReal.ofReal (cost (g x).toReal 1) ∂free n :=
    lintegral_congr fun x => by rw [rel_of fun h => absurd h one_ne_zero,ENNReal.toReal_one]
  have hc (x) : 0 ≤ cost (g x).toReal 1 :=
    cost_nonneg ENNReal.toReal_nonneg zero_le_one fun h => absurd h one_ne_zero
  have hcostm : Measurable (fun x => cost (g x).toReal 1) := by
    have := hg.ennreal_toReal
    unfold cost
    exact (((this.mul (measurable_log.comp this)).sub (this.mul_const _)).sub this).add_const 1
  have hci : Integrable (fun x => cost (g x).toReal 1) (free n) := by
    refine ⟨hcostm.aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hc),← hrel]
    exact hfin.lt_top
  have hR : (∫⁻ x, rel (g x) 1 ∂free n).toReal = ∫ x, cost (g x).toReal 1 ∂free n := by
    rw [hrel,← ofReal_integral_eq_lintegral_ofReal hci (ae_of_all _ hc),
      ENNReal.toReal_ofReal (integral_nonneg hc)]
  rw [hR]
  simp only [fun T => (key T).2]
  rw [← integral_finsetSum _ fun T _ => (key T).1,← integral_finsetSum _ fun T _ => ie T,
    ← integral_sub (integrable_finsetSum _ fun T _ => (key T).1) (integrable_finsetSum _ fun T _ => ie T)]
  refine integral_mono ((integrable_finsetSum _ fun T _ => (key T).1).sub
    (integrable_finsetSum _ fun T _ => ie T)) hci fun x => ?_
  dsimp only [Pi.sub_apply]
  rw [← Finset.sum_sub_distrib]
  calc _ ≤ ∑ T, choose a l σ S T x * cost (g x).toReal 1 := by
        refine Finset.sum_le_sum fun T _ => ?_
        have := cost_young (a:=(g x).toReal) (b:=1) ENNReal.toReal_nonneg zero_le_one
          (fun h => absurd h one_ne_zero) (θ T x)
        have h2 := mul_le_mul_of_nonneg_left (show θ T x*(g x).toReal - (exp (θ T x) - 1) ≤
          cost (g x).toReal 1 by linarith) (hc0 T x)
        linarith
    _ = _ := by rw [← Finset.sum_mul,choose_sum,one_mul]

end KacRelaxation.Tell
