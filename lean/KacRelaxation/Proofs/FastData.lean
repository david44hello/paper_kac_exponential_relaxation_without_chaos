-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.FastProduct
public import KacRelaxation.Proofs.GasReference

@[expose] public section
noncomputable section
open Real Set MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KacRelaxation.Fast

variable {n : ℕ} {l L : ℝ} {ν : Measure V} {G : Gas n → ℝ≥0∞} {B : ℝ≥0∞}

abbrev normal : Measure V := stdGaussian V
def slow (l : ℝ) : Set V := {x | ‖x‖^2 ≤ l}

lemma slow_meas (l : ℝ) : MeasurableSet (slow l) :=
  measurableSet_le (by fun_prop) measurable_const

/-- The velocity law of a particle that is known to be slow. -/
def slowLaw (l : ℝ) : Measure V := normal[|slow l]

/-- Read a fast velocity and replace a slow one. -/
def pick (l : ℝ) (a b : V) : V := if l < ‖a‖^2 then a else b
def mix (l : ℝ) (a b : Gas n) : Gas n := fun i => pick l (a i) (b i)

lemma pick_meas (l : ℝ) : Measurable (fun p : V × V => pick l p.1 p.2) :=
  Measurable.ite (measurableSet_lt measurable_const (by fun_prop)) measurable_fst measurable_snd

lemma mix_meas (l : ℝ) : Measurable (fun p : Gas n × Gas n => mix l p.1 p.2) :=
by
  have h (i : Idx n) : Measurable (fun p : Gas n × Gas n => pick l (p.1 i) (p.2 i)) := by
    have h1 : Measurable (fun p : Gas n × Gas n => p.1 i) := by fun_prop
    have h2 : Measurable (fun p : Gas n × Gas n => p.2 i) := by fun_prop
    have h3 : Measurable (fun p : Gas n × Gas n => l < ‖p.1 i‖^2) := by fun_prop
    unfold pick
    exact Measurable.ite (measurableSet_setOfPred.mpr h3) h1 h2
  exact Measurable.of_eval h

lemma mix_right (l : ℝ) (a : Gas n) : Measurable (mix l a) := by
  have h (i : Idx n) : Measurable (fun b : Gas n => pick l (a i) (b i)) := by
    unfold pick
    by_cases ha : l < ‖a i‖^2
    · simp only [ha,ite_true]; exact measurable_const
    · simp only [ha,ite_false]; fun_prop
  exact Measurable.of_eval h

/-- The law ν looks like the normal law on slow velocities. -/
def Agrees (l : ℝ) (ν : Measure V) : Prop := ν.restrict (slow l) = ν (slow l) • slowLaw l

lemma pick_law [IsProbabilityMeasure ν] [IsProbabilityMeasure (slowLaw l)] (h : Agrees l ν) :
    (ν.prod (slowLaw l)).map (fun p => pick l p.1 p.2) = ν := by
  refine Measure.ext fun s hs => ?_
  have hS := slow_meas l
  rw [Measure.map_apply (pick_meas l) hs,Measure.prod_apply (pick_meas l hs)]
  have h1 : (fun a : V => slowLaw l (Prod.mk a ⁻¹' ((fun p : V × V => pick l p.1 p.2) ⁻¹' s))) =
      fun a => (slow l).indicator (fun _ => slowLaw l s) a + ((slow l)ᶜ ∩ s).indicator 1 a := by
    funext a
    by_cases ha : l < ‖a‖^2
    · have h1 : a ∉ slow l := not_le.mpr ha
      have h2 : (Prod.mk a ⁻¹' ((fun p : V × V => pick l p.1 p.2) ⁻¹' s)) = {_b : V | a ∈ s} := by
        ext b; simp [pick,ha]
      rw [h2,indicator_of_notMem h1,zero_add]
      by_cases has : a ∈ s
      · rw [indicator_of_mem (show a ∈ (slow l)ᶜ ∩ s from ⟨h1,has⟩)]; simp [has]
      · rw [indicator_of_notMem (show a ∉ (slow l)ᶜ ∩ s from fun h => has h.2)]; simp [has]
    · have h1 : a ∈ slow l := not_lt.mp ha
      have h2 : (Prod.mk a ⁻¹' ((fun p : V × V => pick l p.1 p.2) ⁻¹' s)) = s := by
        ext b; simp [pick,ha]
      rw [h2,indicator_of_mem h1,indicator_of_notMem (show a ∉ (slow l)ᶜ ∩ s from fun h => h.1 h1),add_zero]
  rw [h1,lintegral_add_left (measurable_const.indicator hS),lintegral_indicator hS,
    setLIntegral_const,lintegral_indicator_one (hS.compl.inter hs)]
  have h2 := congrArg (fun m : Measure V => m s) h
  simp only [Measure.restrict_apply hs,smul_apply,smul_eq_mul] at h2
  rw [mul_comm,← h2,inter_comm (slow l)ᶜ s,← sdiff_eq]
  exact measure_inter_add_sdiff s hS

/-- Mixing the coordinates one by one keeps the product law. -/
theorem mix_law [IsProbabilityMeasure ν] [IsProbabilityMeasure (slowLaw l)] (h : Agrees l ν) :
    ((Measure.pi fun _ : Idx n => ν).prod (Measure.pi fun _ : Idx n => slowLaw l)).map
      (fun p => mix l p.1 p.2) = Measure.pi fun _ : Idx n => ν := by
  have h1 := measurePreserving_arrowProdEquivProdArrow V V (Idx n) (fun _ => ν)
    (fun _ => slowLaw l)
  have h2 : MeasurePreserving (fun p : V × V => pick l p.1 p.2) (ν.prod (slowLaw l)) ν :=
    ⟨pick_meas l,pick_law h⟩
  have h3 := measurePreserving_pi (fun _ : Idx n => ν.prod (slowLaw l)) (fun _ : Idx n => ν)
    (fun _ => h2)
  have h4 := h3.comp h1.symm
  exact h4.map_eq

lemma mix_int [IsProbabilityMeasure ν] [IsProbabilityMeasure (slowLaw l)] (h : Agrees l ν)
    {Φ : Gas n → ℝ≥0∞} (hΦ : Measurable Φ) :
    (∫⁻ x, Φ x ∂Measure.pi fun _ : Idx n => ν) =
      ∫⁻ a, ∫⁻ b, Φ (mix l a b) ∂(Measure.pi fun _ : Idx n => slowLaw l)
        ∂Measure.pi fun _ : Idx n => ν := by
  conv_lhs => rw [← mix_law (n:=n) h]
  rw [lintegral_map hΦ (mix_meas l)]
  exact lintegral_prod _ (hΦ.comp (mix_meas l)).aemeasurable

/-- Conditional mean of a density, given the fast data and the velocities in I. -/
def hide (l : ℝ) (I : Finset (Idx n)) (G : Gas n → ℝ≥0∞) (x : Gas n) : ℝ≥0∞ :=
  avg (fun _ => slowLaw l) Iᶜ (fun y => G (mix l x y)) x

lemma normal_open : normal.IsOpenPosMeasure := by
  let _ : (gaussianReal 0 1).IsOpenPosMeasure :=
    (gaussianReal_absolutelyContinuous' 0 one_ne_zero).isOpenPosMeasure
  unfold normal
  rw [← map_pi_eq_stdGaussian]
  exact Continuous.isOpenPosMeasure_map (PiLp.continuous_toLp 2 _)
    (WithLp.toLp_surjective 2)

lemma slow_normal (hl : 0 < l) : normal (slow l) ≠ 0 := by
  let _ := normal_open
  have ho : IsOpen {x : V | ‖x‖^2 < l} := isOpen_lt (by fun_prop) continuous_const
  have hne : {x : V | ‖x‖^2 < l}.Nonempty := ⟨0,by simpa using hl⟩
  exact (lt_of_lt_of_le (ho.measure_pos _ hne)
    (measure_mono fun x (hx : ‖x‖^2 < l) => hx.le)).ne'

lemma slow_probability (hl : 0 < l) : IsProbabilityMeasure (slowLaw l) :=
  cond_isProbabilityMeasure (slow_normal hl)

lemma agrees_normal (hl : 0 < l) : Agrees l normal := by
  unfold Agrees slowLaw ProbabilityTheory.cond
  rw [smul_smul,ENNReal.mul_inv_cancel (slow_normal hl) (measure_ne_top _ _),one_smul]

lemma agrees_slow (hl : 0 < l) (h : l ≤ L) : Agrees l (slowLaw L) := by
  have hsub : slow l ⊆ slow L := fun x hx => le_trans (show ‖x‖^2 ≤ l from hx) h
  have hL := slow_normal (hl.trans_le h)
  have h1 : (slowLaw L).restrict (slow l) = (normal (slow L))⁻¹ • normal.restrict (slow l) := by
    unfold slowLaw ProbabilityTheory.cond
    rw [Measure.restrict_smul,Measure.restrict_restrict (slow_meas l),inter_eq_left.mpr hsub]
  have h2 : slowLaw L (slow l) = (normal (slow L))⁻¹ * normal (slow l) := by
    have := congrArg (fun m : Measure V => m univ) h1
    simpa using this
  unfold Agrees
  rw [h1,h2,mul_smul,← agrees_normal hl]

lemma slow_ae (hl : 0 < l) : ∀ᵐ x ∂slowLaw l, ‖x‖^2 ≤ l :=
  (ae_cond_mem (slow_meas l))

lemma slow_ae_all (hl : 0 < l) :
    ∀ᵐ b ∂Measure.pi (fun _ : Idx n => slowLaw l), ∀ i, ‖b i‖^2 ≤ l := by
  let _ := slow_probability hl
  rw [ae_all_iff]
  intro i
  exact (Measure.tendsto_eval_ae_ae (μ:=fun _ : Idx n => slowLaw l) (i:=i)).eventually (slow_ae hl)

lemma hide_meas (I : Finset (Idx n)) (hl : 0 < l) (hG : Measurable G) :
    Measurable (hide l I G) := by
  let _ := slow_probability hl
  unfold hide avg lmarginal
  have h0 : Measurable (fun p : Gas n × (↥Iᶜ → V) => Function.updateFinset p.1 Iᶜ p.2) := by
    refine Measurable.of_eval fun i => ?_
    by_cases hi : i ∈ Iᶜ
    · have he : (fun p : Gas n × (↥Iᶜ → V) => Function.updateFinset p.1 Iᶜ p.2 i) =
          fun p => p.2 ⟨i,hi⟩ := by funext p; simp only [Function.updateFinset,hi,dite_true]
      rw [he]; fun_prop
    · have he : (fun p : Gas n × (↥Iᶜ → V) => Function.updateFinset p.1 Iᶜ p.2 i) =
          fun p => p.1 i := by funext p; simp only [Function.updateFinset,hi,dite_false]
      rw [he]; fun_prop
  have h1 : Measurable (fun p : Gas n × (↥Iᶜ → V) => (p.1,Function.updateFinset p.1 Iᶜ p.2)) :=
    measurable_fst.prodMk h0
  have h := hG.comp ((mix_meas l).comp h1)
  exact h.lintegral_prod_right'

lemma hide_le (I : Finset (Idx n)) (hl : 0 < l) (hG : ∀ x, G x ≤ B) (x : Gas n) :
    hide l I G x ≤ B := by
  let _ := slow_probability hl
  exact avg_le (μ:=fun _ : Idx n => slowLaw l) _ (fun _ => hG _) x

/-- In mixed coordinates the conditional mean is a plain average. -/
lemma hide_mix (I : Finset (Idx n)) (a : Gas n) {b : Gas n} (hb : ∀ i, ‖b i‖^2 ≤ l) :
    hide l I G (mix l a b) = avg (fun _ => slowLaw l) Iᶜ (fun y => G (mix l a y)) b := by
  unfold hide avg lmarginal
  refine lintegral_congr fun z => ?_
  change G _ = G _
  congr 1
  funext i
  have hp (y : V) : pick l (pick l (a i) (b i)) y = pick l (a i) y := by
    unfold pick
    by_cases ha : l < ‖a i‖^2
    · simp [ha]
    · simp [ha,hb i]
  change pick l (pick l (a i) (b i)) _ = pick l (a i) _
  rw [hp]
  by_cases hi : i ∈ Iᶜ
  · simp [Function.updateFinset,hi]
  · simp only [Function.updateFinset,hi,dite_false]
    change pick l (a i) (pick l (a i) (b i)) = pick l (a i) (b i)
    unfold pick
    by_cases ha : l < ‖a i‖^2 <;> simp [ha]

end KacRelaxation.Fast
