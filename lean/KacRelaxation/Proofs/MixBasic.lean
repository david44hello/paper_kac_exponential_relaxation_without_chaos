-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Mixture
public import KacRelaxation.Proofs.UniformWalk

@[expose] public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace KacRelaxation

namespace Temp

theorem weights (p : Temp) :
    0 < p.A ∧ 0 < p.d ∧ 0 ≤ p.B ∧ p.B ≤ 1 ∧ p.A + p.d ≤ 2 := by
  have ha : 0 < p.a := by linarith [p.cold]
  have hT : 0 < p.T := by linarith [p.large]
  have hsa : 0 < √p.a := Real.sqrt_pos.2 ha
  have hsT : 0 < √p.T := Real.sqrt_pos.2 hT
  have ha2 : 0 < 2 * p.a := by positivity
  have hT2 : 0 < 2 * p.T := by positivity
  have hsa' : 2 / 3 ≤ √p.a := by
    by_contra! h
    have hprod := mul_pos (sub_pos.mpr h)
      (add_pos (by norm_num : (0 : ℝ) < 2 / 3) hsa)
    nlinarith [Real.sq_sqrt ha.le, p.cold]
  have hsT' : 1 ≤ √p.T := by
    by_contra! h
    have hprod := mul_pos (sub_pos.mpr h)
      (add_pos (by norm_num : (0 : ℝ) < 1) hsT)
    nlinarith [Real.sq_sqrt hT.le, p.large]
  have hA : p.A ≤ 3 / 2 := by
    unfold A
    apply (div_le_iff₀ hsa).2
    linarith [p.hot]
  have hd : p.d ≤ 1 / 2 := by
    unfold d
    apply (div_le_iff₀ hsT).2
    linarith [p.small]
  refine ⟨?_, ?_, ?_, ?_, by linarith⟩
  · unfold A
    exact div_pos (by linarith [p.small]) hsa
  · unfold d
    exact div_pos p.hot hsT
  · unfold B
    apply sub_nonneg.mpr
    exact one_div_le_one_div_of_le ha2 (by linarith [p.cool, p.large])
  · unfold B
    have h : 1 / (2 * p.a) ≤ 1 := by
      apply (div_le_iff₀ ha2).2
      linarith [p.cold]
    exact (sub_le_self _ (one_div_pos.mpr hT2).le).trans h

theorem w_bounds (p : Temp) (x : ℝ) :
    0 < p.d ∧ p.d ≤ p.w x ∧ p.w x ≤ 2 ∧ 0 ≤ p.posterior x ∧ p.posterior x ≤ 1 := by
  obtain ⟨hA, hd, hB, _, hsum⟩ := p.weights
  have hlo : p.d ≤ p.w x := by
    unfold w
    exact le_add_of_nonneg_left (mul_nonneg hA.le (Real.exp_pos _).le)
  have hw : 0 < p.w x := hd.trans_le hlo
  have he : exp (-p.B * x^2) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hB) (sq_nonneg x)
  refine ⟨hd, hlo, ?_, ?_, ?_⟩
  · unfold w
    have hm := mul_le_mul_of_nonneg_left he hA.le
    linarith
  · unfold posterior
    exact div_nonneg hd.le hw.le
  · unfold posterior
    apply (div_le_iff₀ hw).2
    simpa only [one_mul] using hlo

private theorem raw_bounds (p : Temp) {n : ℕ} (v : Walk n) :
    p.d ^ (n + 2) ≤ p.raw v ∧ p.raw v ≤ (2 : ℝ) ^ (n + 2) := by
  have hd := p.weights.2.1
  have hlo : ∀ i : Idx n, p.d ≤ p.w (v i) :=
    fun i => (p.w_bounds (v i)).2.1
  have hhi : ∀ i : Idx n, p.w (v i) ≤ 2 :=
    fun i => (p.w_bounds (v i)).2.2.1
  have hprod (f g : Idx n → ℝ) (hf : ∀ i, 0 ≤ f i)
      (hfg : ∀ i, f i ≤ g i) (s : Finset (Idx n)) :
      0 ≤ (∏ i ∈ s, f i) ∧ (∏ i ∈ s, f i) ≤ ∏ i ∈ s, g i := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.prod_insert hi]
      exact ⟨mul_nonneg (hf i) ih.1,
        mul_le_mul (hfg i) ih.2 ih.1 ((hf i).trans (hfg i))⟩
  unfold raw
  constructor
  · calc
      p.d ^ (n + 2) = ∏ _i : Idx n, p.d := by simp [Idx]
      _ ≤ ∏ i, p.w (v i) :=
        (hprod (fun _ => p.d) (fun i => p.w (v i))
          (fun _ => hd.le) hlo Finset.univ).2
  · calc
      (∏ i, p.w (v i)) ≤ ∏ _i : Idx n, (2 : ℝ) :=
        (hprod (fun i => p.w (v i)) (fun _ => 2)
          (fun i => hd.le.trans (hlo i)) hhi Finset.univ).2
      _ = (2 : ℝ) ^ (n + 2) := by simp [Idx]

theorem mix_density (p : Temp) (n : ℕ) :
    0 < p.Z n ∧ Density (σ n) (p.F n) ∧ Symmetric (σ n) (p.F n) := by
  letI := walk_probability n
  have hm : Measurable (fun v : Walk n => p.raw v) := by
    apply Continuous.measurable
    unfold raw w
    fun_prop
  have hd : 0 < p.d ^ (n + 2) := pow_pos p.weights.2.1 _
  have hlo : ∀ v : Walk n, p.d ^ (n + 2) ≤ p.raw v :=
    fun v => (p.raw_bounds v).1
  have hr : ∀ v : Walk n, 0 ≤ p.raw v :=
    fun v => hd.le.trans (hlo v)
  have hc : Integrable (fun _ : Walk n => (2 : ℝ) ^ (n + 2)) (σ n) :=
    integrable_const _
  have hi : Integrable (fun v : Walk n => p.raw v) (σ n) := by
    refine hc.mono' hm.aestronglyMeasurable ?_
    refine Eventually.of_forall fun v => ?_
    rw [Real.norm_of_nonneg (hr v)]
    exact (p.raw_bounds v).2
  have hz : 0 < p.Z n := by
    apply hd.trans_le
    unfold Z
    calc
      p.d ^ (n + 2) = ∫ _v : Walk n, p.d ^ (n + 2) ∂σ n := by
        simp [integral_const]
      _ ≤ ∫ v : Walk n, p.raw v ∂σ n :=
        integral_mono (integrable_const _) hi hlo
  refine ⟨hz, ⟨?_, ?_, ?_⟩, ?_⟩
  · unfold F
    exact hm.div_const (p.Z n)
  · refine Eventually.of_forall fun v => ?_
    unfold F
    exact div_nonneg (hr v) hz.le
  · unfold F
    simp only [div_eq_mul_inv, integral_mul_const]
    exact mul_inv_cancel₀ hz.ne'
  · intro e
    refine Eventually.of_forall fun v => ?_
    unfold F raw
    exact congrArg (fun r : ℝ => r / p.Z n)
      (Equiv.prod_comp e (fun i => p.w (v i)))

theorem mix_cap (p : Temp) (hlim : p.ZLimit) :
    ∀ᶠ n : ℕ in atTop, Capped (σ n) (p.F n) 2 := by
  have hT : 0 < p.T := by linarith [p.large]
  have hα : p.α ≤ 1 / 2 := by
    unfold α
    exact sub_le_self _ (by positivity)
  have hlt : (-1 : ℝ) < -p.α := by linarith
  unfold ZLimit at hlim
  have hev : ∀ᶠ n : ℕ in atTop, (-1 : ℝ) < log (p.Z n) / Count n :=
    hlim.eventually (Ioi_mem_nhds hlt)
  filter_upwards [hev] with n hn
  have hN : 0 < Count n := by
    unfold Count
    positivity
  have hlog : -Count n ≤ log (p.Z n) := by
    linarith [(lt_div_iff₀ hN).mp hn]
  have hz := (p.mix_density n).1
  have htwo : (2 : ℝ) ≤ exp 1 := by
    linarith [Real.add_one_le_exp (1 : ℝ)]
  unfold Capped
  refine Eventually.of_forall fun v => ?_
  have hraw : p.raw v ≤ exp (Count n) := by
    calc
      p.raw v ≤ (2 : ℝ) ^ (n + 2) := (p.raw_bounds v).2
      _ ≤ exp 1 ^ (n + 2) :=
        pow_le_pow_left₀ (by norm_num) htwo _
      _ = exp (Count n) := by
        rw [← Real.exp_nat_mul, mul_one]
  unfold F
  apply (div_le_iff₀ hz).2
  calc
    p.raw v ≤ exp (Count n) := hraw
    _ ≤ exp (2 * Count n + log (p.Z n)) :=
      Real.exp_le_exp.mpr (by linarith)
    _ = exp (2 * Count n) * p.Z n := by
      rw [Real.exp_add, Real.exp_log hz]

end Temp

end KacRelaxation
