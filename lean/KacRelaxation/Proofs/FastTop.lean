-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.FastProduction

@[expose] public section
noncomputable section
open Real Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation.Fast

variable {n : ℕ} {l : ℝ} {G : Gas n → ℝ≥0∞}

/-- All particles are slow. -/
def allSlow (n : ℕ) (l : ℝ) : Set (Gas n) := {x | ∀ i, ‖x i‖^2 ≤ l}

lemma allSlow_meas (n : ℕ) (l : ℝ) : MeasurableSet (allSlow n l) := by
  have : allSlow n l = ⋂ i, {x | ‖x i‖^2 ≤ l} := by ext x; simp [allSlow]
  rw [this]
  exact MeasurableSet.iInter fun i => measurableSet_le (by fun_prop) measurable_const

lemma allSlow_tendsto (n : ℕ) : Tendsto (fun l => free n (allSlow n l)) atTop (𝓝 1) := by
  have hmono : Monotone (allSlow n) := fun a b hab x hx i => (hx i).trans hab
  have hu : (⋃ l, allSlow n l) = univ := by
    refine eq_univ_of_forall fun x => mem_iUnion.mpr ⟨energy x,fun i => ?_⟩
    exact Finset.single_le_sum (f:=fun k => ‖x k‖^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have := tendsto_measure_iUnion_atTop (μ:=free n) hmono
  rwa [hu,measure_univ] at this

/-- Above the largest possible energy the data tell only that nobody is fast. -/
lemma info_top (hl : 0 < l) (hN : 4*Count n ≤ l) (hG : Measurable G) (hE : Contained G)
    (hm : (∫⁻ x, G x ∂free n) = 1) (hp : free n (allSlow n l) ≠ 0) :
    info l G ≤ ENNReal.ofReal (-log (free n (allSlow n l)).toReal) := by
  let S := allSlow n l
  have hS : MeasurableSet S := allSlow_meas n l
  have h0 (x : Gas n) (hx : x ∉ S) : seen l G x = 0 := by
    by_contra h
    have h1 := hide_load hE ∅ h
    obtain ⟨i,hi⟩ : ∃ i, l < ‖x i‖^2 := by
      by_contra hn
      push Not at hn
      exact hx hn
    have h2 : ‖x i‖^2 ≤ fastLoad l x := by
      have := Finset.single_le_sum (f:=fun k => if l < ‖x k‖^2 then ‖x k‖^2 else 0)
        (fun k _ => by split <;> positivity) (Finset.mem_univ i)
      rwa [ite_eq_left hi] at this
    linarith
  let m := seen l G 0
  have h1 (x : Gas n) (hx : x ∈ S) : seen l G x = m := hide_sees l ∅ G x 0 fun i hi => by
    rcases hi with hi | hi | hi
    · exact absurd hi (not_lt.mpr (hx i))
    · simp only [Pi.zero_apply,norm_zero] at hi
      norm_num at hi
      exact absurd hi (not_lt.mpr hl.le)
    · exact absurd hi (Finset.notMem_empty i)
  let p := (free n S).toReal
  have hpf : free n S ≠ ∞ := measure_ne_top _ _
  have hp0 : 0 < p := ENNReal.toReal_pos hp hpf
  have hmass : m * free n S = 1 := by
    have e := hide_mean hl hG (measurable_const (a:=(1:ℝ≥0∞))) (I:=∅) fun _ _ _ => rfl
    simp only [mul_one] at e
    rw [hm] at e
    rw [e,← lintegral_indicator_const hS m]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx]; exact (h1 x hx).symm
    · rw [indicator_of_notMem hx]; exact (h0 x hx).symm
  have hmr : m.toReal = p⁻¹ := by
    have := congrArg ENNReal.toReal hmass
    rw [ENNReal.toReal_mul,ENNReal.toReal_one] at this
    exact eq_inv_of_mul_eq_one_left this
  have hr1 : rel m 1 = ENNReal.ofReal (-p⁻¹*log p - p⁻¹ + 1) := by
    rw [rel_of fun h => absurd h one_ne_zero,hmr]
    unfold cost
    rw [ENNReal.toReal_one,log_one,log_inv]
    congr 1; ring
  have hr2 : rel 0 1 = 1 := rel_zero ENNReal.one_ne_top
  have hq : (0:ℝ) ≤ -p⁻¹*log p - p⁻¹ + 1 := by
    have := cost_nonneg (a:=p⁻¹) (b:=1) (by positivity) zero_le_one fun h => absurd h one_ne_zero
    unfold cost at this
    rw [log_one,log_inv] at this
    linarith
  have hp1 : p ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
  have hc : free n Sᶜ = ENNReal.ofReal (1-p) := by
    rw [measure_compl hS hpf,measure_univ,ENNReal.ofReal_sub _ hp0.le,ENNReal.ofReal_one,
      ENNReal.ofReal_toReal hpf]
  have hint : info l G = rel m 1 * free n S + 1 * free n Sᶜ := by
    unfold info
    rw [← lintegral_indicator_const hS,← lintegral_indicator_const hS.compl,
      ← lintegral_add_left (measurable_const.indicator hS)]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ S
    · rw [h1 x hx,indicator_of_mem hx,indicator_of_notMem (not_not.mpr hx),add_zero]
    · rw [h0 x hx,indicator_of_notMem hx,indicator_of_mem (show x ∈ Sᶜ from hx),zero_add,hr2]
  rw [hint,hr1,hc,one_mul]
  nth_rewrite 1 [← ENNReal.ofReal_toReal hpf]
  rw [← ENNReal.ofReal_mul hq,
    ← ENNReal.ofReal_add (by positivity) (by linarith)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  change (-p⁻¹*log p - p⁻¹ + 1)*p + (1-p) = -log p
  field_simp
  ring

/-- For high levels the information is small, uniformly. -/
theorem top_small (n : ℕ) : ∃ η : ℝ → ℝ, Tendsto η atTop (𝓝 0) ∧ ∀ᶠ l in atTop,
    ∀ G : Gas n → ℝ≥0∞, Measurable G → Contained G → (∫⁻ x, G x ∂free n) = 1 →
      (info l G).toReal ≤ η l := by
  refine ⟨fun l => -log (free n (allSlow n l)).toReal,?_,?_⟩
  · have h1 : Tendsto (fun l => (free n (allSlow n l)).toReal) atTop (𝓝 1) := by
      have := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp (allSlow_tendsto n)
      simpa [Function.comp_def] using this
    have h2 := ((continuousAt_log one_ne_zero).tendsto.comp h1).neg
    simpa [Function.comp_def] using h2
  · filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop (4*Count n),
      (allSlow_tendsto n).eventually (lt_mem_nhds zero_lt_one)] with l h1 h2 h3 G hG hE hm
    have hp1 : (free n (allSlow n l)).toReal ≤ 1 :=
      ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
    exact ENNReal.toReal_le_of_le_ofReal
      (neg_nonneg.mpr (log_nonpos ENNReal.toReal_nonneg hp1)) (info_top h1 h2 hG hE hm h3.ne')

end KacRelaxation.Fast
