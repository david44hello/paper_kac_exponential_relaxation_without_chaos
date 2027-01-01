-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.LimitPair

@[expose] public section
noncomputable section
open Real Set MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KacRelaxation.Fast

lemma pi_near (μ : Measure V) [IsProbabilityMeasure μ] {k : ℕ} {δ : ℝ} (c : V × ℝ) :
    pw (tag μ) k (near δ c) =
      (Measure.pi fun _ : Fin k => μ) {x | ‖∑ i, x i - c.1‖ < δ ∧ |∑ i, ‖x i‖^2 - c.2| < δ} := by
  have hφ : Measurable ((near δ c).indicator (1 : V × ℝ → ℝ≥0∞)) :=
    measurable_one.indicator (near_meas δ c)
  have h1 := avg_sum (I:=Fin k) μ hφ Finset.univ 0 (fun _ => 0)
  have hs (y : Fin k → V) : (∑ i, mark (y i)) = (∑ i, y i,∑ i, ‖y i‖^2) := by
    exact Prod.ext (by rw [Prod.fst_sum]; rfl) (by rw [Prod.snd_sum]; rfl)
  have hm : Measurable (fun y : Fin k → V => (near δ c).indicator (1 : V × ℝ → ℝ≥0∞)
      (0+∑ i, mark (y i))) := hφ.comp ((Finset.measurable_fun_sum _ fun j _ =>
        mark_meas.comp (measurable_pi_apply j)).const_add 0)
  rw [avg_univ hm,Finset.card_univ,Fintype.card_fin] at h1
  simp only [zero_add] at h1
  rw [← lintegral_indicator_one (near_meas δ c),← h1]
  have hset : MeasurableSet {x : Fin k → V | ‖∑ i, x i - c.1‖ < δ ∧ |∑ i, ‖x i‖^2 - c.2| < δ} := by
    have a1 : Measurable (fun x : Fin k → V => ‖∑ i, x i - c.1‖) := by fun_prop
    have a2 : Measurable (fun x : Fin k → V => |∑ i, ‖x i‖^2 - c.2|) :=
      ((Finset.measurable_fun_sum _ fun i _ => by fun_prop).sub_const _).abs
    exact (measurableSet_lt a1 measurable_const).inter (measurableSet_lt a2 measurable_const)
  rw [← lintegral_indicator_one hset]
  refine lintegral_congr fun y => ?_
  rw [hs]
  by_cases hy : ‖∑ i, y i - c.1‖ < δ ∧ |∑ i, ‖y i‖^2 - c.2| < δ
  · rw [indicator_of_mem (show (∑ i, y i,∑ i, ‖y i‖^2) ∈ near δ c from hy),
      indicator_of_mem (show y ∈ {x : Fin k → V | ‖∑ i, x i - c.1‖ < δ ∧
        |∑ i, ‖x i‖^2 - c.2| < δ} from hy)]
    rfl
  · rw [indicator_of_notMem (show (∑ i, y i,∑ i, ‖y i‖^2) ∉ near δ c from hy),
      indicator_of_notMem (show y ∉ {x : Fin k → V | ‖∑ i, x i - c.1‖ < δ ∧
        |∑ i, ‖x i‖^2 - c.2| < δ} from hy)]

lemma pw_add (μ : Measure (V × ℝ)) [IsProbabilityMeasure μ] (a b : ℕ) : pw μ (a+b) = pw μ a ∗ pw μ b := by
  induction a with
  | zero =>
    rw [zero_add]
    exact (Measure.dirac_zero_conv _).symm
  | succ a ih =>
    rw [show a+1+b = (a+b)+1 by ring]
    change μ ∗ pw μ (a+b) = (μ ∗ pw μ a) ∗ pw μ b
    rw [ih,Measure.conv_assoc]

lemma pw_pair (μ : Measure V) [IsProbabilityMeasure μ] (k : ℕ) : pw (pairLaw μ) k = pw (tag μ) (k+k) := by
  have _ : IsProbabilityMeasure (tag μ) := tag_probability _
  rw [pw_add,pw_cpow,pw_cpow]
  exact cpow_conv k

lemma tag_le {μ ν : Measure V} {q : ℝ≥0∞} (h : μ ≤ q • ν) : tag μ ≤ q • tag ν := by
  unfold tag
  exact (Measure.map_mono h mark_meas).trans_eq (Measure.map_smul _ mark_meas.aemeasurable)

/-- The upper bound for one law of a velocity that is comparable to the normal law. -/
lemma upper_one (hd : normal = volume.withDensity fun v => ENNReal.ofReal (bell v))
    (μ : Measure V) [IsProbabilityMeasure μ] {q : ℝ} (hq : 0 < q) (hμ : μ ≤ ENNReal.ofReal q • normal)
    (hl : normal.restrict (slow 8) ≤ μ) : ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 3 ≤ k →
    ∀ (a : V) (e δ : ℝ), 0 < δ →
    (Measure.pi fun _ : Fin k => μ) {x | ‖∑ i, x i - a‖ < δ ∧ |∑ i, ‖x i‖^2 - e| < δ} ≤
      ENNReal.ofReal (C*δ^4/(k:ℝ)^2) := by
  have _ : IsProbabilityMeasure (tag μ) := tag_probability _
  have _ : IsProbabilityMeasure (tag normal) := tag_probability _
  have _ : IsProbabilityMeasure (pairLaw μ) := by unfold pairLaw; infer_instance
  obtain ⟨A,hA,hup⟩ := pair_upper hd
  obtain ⟨p,hp,hp1,hlow⟩ := pair_lower hd
  have hU : pairLaw μ ≤ ENNReal.ofReal (q*q*A) • volume := by
    refine (cconv_mul (tag_le hμ) (tag_le hμ)).trans ?_
    refine (smul_mono_measure _ hup).trans_eq ?_
    rw [← mul_smul,← ENNReal.ofReal_mul hq.le,← ENNReal.ofReal_mul (by positivity)]
  obtain ⟨C,hC,hs⟩ := spread_pow (by positivity) hU hp hp1 (hlow μ inferInstance hl)
  refine ⟨9*C,by positivity,fun k hk a e δ hδ => ?_⟩
  have h := pi_near μ (k:=k) (δ:=δ) (a,e)
  simp only at h
  rw [← h]
  obtain ⟨i,hi⟩ : ∃ i : ℕ, k = (i+1)+(i+1) ∨ k = ((i+1)+(i+1))+1 := ⟨k/2-1,by omega⟩
  have hb := hs δ hδ i
  rw [pw_pair] at hb
  have hfin : ENNReal.ofReal (C*δ^4/((i:ℝ)+1)^2) ≤ ENNReal.ofReal (9*C*δ^4/(k:ℝ)^2) := by
    refine ENNReal.ofReal_le_ofReal ?_
    have hk3 : (k:ℝ) ≤ 3*((i:ℝ)+1) := by
      have : k ≤ 3*(i+1) := by omega
      exact_mod_cast this
    have hk0 : (0:ℝ) < k := by
      have : 0 < k := by omega
      exact_mod_cast this
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : (k:ℝ)^2 ≤ 9*((i:ℝ)+1)^2 := by nlinarith
    calc C*δ^4*(k:ℝ)^2 ≤ C*δ^4*(9*((i:ℝ)+1)^2) := mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by ring
  rcases hi with rfl | rfl
  · exact (hb _).trans hfin
  · have := hb.conv (tag μ) (a,e)
    rw [measure_univ,mul_one] at this
    exact this.trans hfin

/-- The upper bounds of local limit type, for the normal law and for the law of a slow velocity. -/
theorem limit_upper (hd : normal = volume.withDensity fun v => ENNReal.ofReal (bell v)) :
    ∀ μ : Measure V, (μ = normal ∨ μ = slowLaw 8) → ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 3 ≤ k →
    ∀ (a : V) (e δ : ℝ), 0 < δ →
    (Measure.pi fun _ : Fin k => μ) {x | ‖∑ i, x i - a‖ < δ ∧ |∑ i, ‖x i‖^2 - e| < δ} ≤
      ENNReal.ofReal (C*δ^4/(k:ℝ)^2) := by
  rintro μ (rfl | rfl)
  · exact upper_one hd normal one_pos (by rw [ENNReal.ofReal_one,one_smul]) Measure.restrict_le_self
  · have _ := slow_probability (show (0:ℝ) < 8 by norm_num)
    have hz : normal (slow 8) ≠ 0 := slow_normal (by norm_num)
    have hz' : normal (slow 8) ≠ ∞ := measure_ne_top _ _
    have e : slowLaw 8 = (normal (slow 8))⁻¹ • normal.restrict (slow 8) := rfl
    refine upper_one hd (slowLaw 8) (q:=((normal (slow 8))⁻¹).toReal)
      (ENNReal.toReal_pos (ENNReal.inv_ne_zero.mpr hz') (ENNReal.inv_ne_top.mpr hz)) ?_ ?_
    · rw [ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr hz),e]
      refine Measure.le_iff.mpr fun s _ => ?_
      rw [smul_apply,smul_apply]
      exact mul_le_mul' le_rfl (Measure.restrict_le_self s)
    · rw [e]
      refine Measure.le_iff.mpr fun s _ => ?_
      rw [smul_apply,smul_eq_mul]
      exact le_mul_of_one_le_left zero_le (ENNReal.one_le_inv.mpr prob_le_one)

end KacRelaxation.Fast
