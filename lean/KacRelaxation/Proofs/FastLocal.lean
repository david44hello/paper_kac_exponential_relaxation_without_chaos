-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.FastShell

@[expose] public section
noncomputable section
open Real Set MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KacRelaxation.Fast

variable {n : ℕ} {l δ : ℝ} {K : ℝ≥0∞}

/-- Local limit bounds, a step of the paper (proof of Lemma 5.9), proved in LimitLower (local_limit). The laws are the
normal law and the normal law of a velocity with energy at most 8. The pair of the sum of the velocities
and the sum of the energies of k independent copies has a density of at most C/k², and for the normal law with k = N
the density at (0,3N) is at least c/N². -/
structure LocalLimit : Prop where
  upper : ∀ μ : Measure V, (μ = normal ∨ μ = slowLaw 8) → ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 3 ≤ k →
    ∀ (a : V) (e δ : ℝ), 0 < δ →
    (Measure.pi fun _ : Fin k => μ) {x | ‖∑ i, x i - a‖ < δ ∧ |∑ i, ‖x i‖^2 - e| < δ} ≤
      ENNReal.ofReal (C*δ^4/(k:ℝ)^2)
  lower : ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
    ENNReal.ofReal (c*δ^4/(Count n)^2) ≤ free n (shell n δ)

/-- Velocity and energy of a particle. -/
def mark (v : V) : V × ℝ := (v,‖v‖^2)
lemma mark_meas : Measurable mark := by unfold mark; fun_prop

def tag (μ : Measure V) : Measure (V × ℝ) := μ.map mark

lemma tag_probability (μ : Measure V) [IsProbabilityMeasure μ] : IsProbabilityMeasure (tag μ) :=
  ⟨by rw [tag,Measure.map_apply mark_meas MeasurableSet.univ,preimage_univ,measure_univ]⟩

def near (δ : ℝ) (c : V × ℝ) : Set (V × ℝ) := {p | ‖p.1 - c.1‖ < δ ∧ |p.2 - c.2| < δ}

lemma near_meas (δ : ℝ) (c : V × ℝ) : MeasurableSet (near δ c) := by
  have h1 : Measurable (fun p : V × ℝ => ‖p.1 - c.1‖) := by fun_prop
  have h2 : Measurable (fun p : V × ℝ => |p.2 - c.2|) := (measurable_snd.sub_const _).abs
  exact (measurableSet_lt h1 measurable_const).inter (measurableSet_lt h2 measurable_const)

/-- No box of the size δ has a larger mass than K. -/
def Conc (δ : ℝ) (ρ : Measure (V × ℝ)) (K : ℝ≥0∞) : Prop := ∀ c, ρ (near δ c) ≤ K

lemma near_shift (c x y : V × ℝ) : x+y ∈ near δ c ↔ y ∈ near δ (c-x) := by
  change ‖x.1+y.1-c.1‖ < δ ∧ |x.2+y.2-c.2| < δ ↔ ‖y.1-(c.1-x.1)‖ < δ ∧ |y.2-(c.2-x.2)| < δ
  have e1 : x.1+y.1-c.1 = y.1-(c.1-x.1) := by abel
  have e2 : x.2+y.2-c.2 = y.2-(c.2-x.2) := by ring
  rw [e1,e2]

variable {μ ν ρ ρ₁ ρ₂ : Measure (V × ℝ)}

lemma conv_near [SFinite ρ] (c : V × ℝ) :
    (μ ∗ ρ) (near δ c) = ∫⁻ x, ρ (near δ (c-x)) ∂μ := by
  rw [← lintegral_indicator_one (near_meas δ c),
    Measure.lintegral_conv (measurable_one.indicator (near_meas δ c))]
  refine lintegral_congr fun x => ?_
  rw [← lintegral_indicator_one (near_meas δ (c-x))]
  refine lintegral_congr fun y => ?_
  by_cases h : x+y ∈ near δ c
  · rw [indicator_of_mem h,indicator_of_mem ((near_shift c x y).mp h)]; rfl
  · rw [indicator_of_notMem h,indicator_of_notMem fun h' => h ((near_shift c x y).mpr h')]

lemma Conc.conv [SFinite ρ] (h : Conc δ ρ K) (μ : Measure (V × ℝ)) :
    Conc δ (μ ∗ ρ) (K*μ univ) := fun c => by
  rw [conv_near]
  exact (lintegral_mono fun x => h _).trans_eq (lintegral_const _)

lemma conv_left [SFinite μ] [SFinite ν] [SFinite ρ] : μ ∗ (ν ∗ ρ) = ν ∗ (μ ∗ ρ) := by
  rw [← Measure.conv_assoc,Measure.conv_comm μ ν,Measure.conv_assoc]

/-- Law of the sum of k independent copies. -/
def pw (μ : Measure (V × ℝ)) : ℕ → Measure (V × ℝ)
  | 0 => Measure.dirac 0
  | k+1 => μ ∗ pw μ k

instance pw_finite [IsFiniteMeasure μ] (k : ℕ) : IsFiniteMeasure (pw μ k) := by
  induction k with
  | zero => unfold pw; infer_instance
  | succ k ih => unfold pw; infer_instance

lemma pw_univ [IsProbabilityMeasure μ] (k : ℕ) : pw μ k univ = 1 := by
  have : IsProbabilityMeasure (pw μ k) := by
    induction k with
    | zero => unfold pw; infer_instance
    | succ k ih => unfold pw; infer_instance
  exact measure_univ

/-- A partial average of a function of the sum of the marks. -/
lemma avg_sum {I : Type} [Fintype I] [DecidableEq I] (μ : Measure V) [IsProbabilityMeasure μ]
    {φ : V × ℝ → ℝ≥0∞} (hφ : Measurable φ) (S : Finset I) (c : V × ℝ) (x : I → V) :
    avg (fun _ => μ) S (fun y => φ (c + ∑ i ∈ S, mark (y i))) x =
      ∫⁻ s, φ (c+s) ∂pw (tag μ) S.card := by
  have : IsFiniteMeasure (tag μ) := by unfold tag; infer_instance
  induction S using Finset.induction_on generalizing c x with
  | empty =>
    have hm : Measurable (fun s => φ (c+s)) := hφ.comp (measurable_const_add c)
    rw [avg,lmarginal_empty,Finset.card_empty]
    unfold pw
    rw [lintegral_dirac' _ hm,Finset.sum_empty]
  | insert i S hi ih =>
    have hms : Measurable (fun y : I → V => ∑ j ∈ insert i S, mark (y j)) :=
      Finset.measurable_fun_sum _ fun j _ => mark_meas.comp (measurable_pi_apply j)
    have hf : Measurable (fun y : I → V => φ (c + ∑ j ∈ insert i S, mark (y j))) :=
      hφ.comp (hms.const_add c)
    have hm : Measurable (fun s => φ (c+s)) := hφ.comp (measurable_const_add c)
    rw [avg,lmarginal_insert _ hf hi,Finset.card_insert_of_notMem hi]
    unfold pw
    rw [Measure.lintegral_conv hm]
    have hin : Measurable (fun t => ∫⁻ s, φ (c+(t+s)) ∂pw (tag μ) S.card) := by
      have : Measurable (fun p : (V × ℝ) × (V × ℝ) => φ (c+(p.1+p.2))) :=
        hφ.comp ((measurable_fst.add measurable_snd).const_add c)
      exact this.lintegral_prod_right'
    change _ = ∫⁻ t, (∫⁻ s, φ (c+(t+s)) ∂pw (tag μ) S.card) ∂(μ.map mark)
    rw [lintegral_map hin mark_meas]
    refine lintegral_congr fun t => ?_
    have h1 := ih (c+mark t) (Function.update x i t)
    simp only [add_assoc] at h1
    rw [← h1]
    refine lintegral_congr fun z => ?_
    change φ _ = φ _
    rw [Finset.sum_insert hi]
    congr 3
    simp only [Function.updateFinset,hi,dite_false,Function.update_self]

lemma pw_conc (μ : Measure V) [IsProbabilityMeasure μ] {C : ℝ} {k : ℕ} (hδ : 0 < δ)
    (h : ∀ (a : V) (e δ : ℝ), 0 < δ →
      (Measure.pi fun _ : Fin k => μ) {x | ‖∑ i, x i - a‖ < δ ∧ |∑ i, ‖x i‖^2 - e| < δ} ≤
        ENNReal.ofReal (C*δ^4/(k:ℝ)^2)) :
    Conc δ (pw (tag μ) k) (ENNReal.ofReal (C*δ^4/(k:ℝ)^2)) := fun c => by
  refine le_trans (le_of_eq ?_) (h c.1 c.2 δ hδ)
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

lemma average_step {p a s : ℝ} (ha : 0 < a) (hp : 4*a ≤ p) (hs : 1 ≤ s) :
    p/(s+1)^2 + (1-p)/s^2 ≤ 1/(s+a)^2 := by
  have h1 : 1/s^2 - 2*a/s^3 ≤ 1/(s+a)^2 := by
    rw [div_sub_div _ _ (by positivity) (by positivity),div_le_div_iff₀ (by positivity) (by positivity)]
    have : (1*s^3-s^2*(2*a))*(s+a)^2 = s^5 - s^2*(3*a^2*s+2*a^3) := by ring
    rw [this]
    have h2 : 0 ≤ s^2*(3*a^2*s+2*a^3) := by positivity
    nlinarith
  have h2 : p/(s+1)^2 + (1-p)/s^2 = 1/s^2 - p*((2*s+1)/(s^2*(s+1)^2)) := by
    field_simp; ring
  have h3 : 2*a/s^3 ≤ p*((2*s+1)/(s^2*(s+1)^2)) := by
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    have h4 : (s+1)^2 ≤ 2*(s*(2*s+1)) := by nlinarith
    have h5 : 2*a*(s+1)^2 ≤ p*(s*(2*s+1)) := by
      have := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 2*a by positivity)
      have h6 := mul_le_mul_of_nonneg_right hp (show 0 ≤ s*(2*s+1) by positivity)
      linarith
    have := mul_le_mul_of_nonneg_left h5 (sq_nonneg s)
    linarith
  linarith

/-- A slow velocity below any level is, with a fixed probability, one below the level 8. -/
lemma slow_split (hl : 8 ≤ l) : ∃ (p : ℝ) (κ : Measure (V × ℝ)), IsFiniteMeasure κ ∧
    (normal (slow 8)).toReal ≤ p ∧ p ≤ 1 ∧ κ univ = ENNReal.ofReal (1-p) ∧
    tag (slowLaw l) = ENNReal.ofReal p • tag (slowLaw 8) + κ := by
  let _ := slow_probability (show (0:ℝ) < l by linarith)
  have hS := slow_meas 8
  let p := (slowLaw l (slow 8)).toReal
  have hp1 : slowLaw l (slow 8) ≤ 1 := prob_le_one
  have hpe : ENNReal.ofReal p = slowLaw l (slow 8) := ENNReal.ofReal_toReal (measure_ne_top _ _)
  refine ⟨p,((slowLaw l).restrict (slow 8)ᶜ).map mark,inferInstance,?_,?_,?_,?_⟩
  · refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
    have hsub : slow 8 ⊆ slow l := fun x hx => le_trans (show ‖x‖^2 ≤ 8 from hx) hl
    unfold slowLaw
    rw [cond_apply (slow_meas l),inter_eq_right.mpr hsub]
    exact le_mul_of_one_le_left zero_le (ENNReal.one_le_inv.mpr prob_le_one)
  · exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hp1)
  · rw [Measure.map_apply mark_meas MeasurableSet.univ,preimage_univ,Measure.restrict_apply_univ,
      measure_compl hS (measure_ne_top _ _),measure_univ,← hpe,
      ENNReal.ofReal_sub _ ENNReal.toReal_nonneg,ENNReal.ofReal_one]
  · unfold tag
    rw [hpe,← Measure.map_smul _ mark_meas.aemeasurable]
    have := agrees_slow (show (0:ℝ) < 8 by norm_num) hl
    unfold Agrees at this
    rw [← this,← Measure.map_add _ _ mark_meas,Measure.restrict_add_restrict_compl hS]

lemma conv_le {c : ℝ≥0∞} [SFinite ρ] (h : μ ≤ c • ν) : μ ∗ ρ ≤ c • (ν ∗ ρ) := by
  refine Measure.le_iff.mpr fun s hs => ?_
  have hm : Measurable (s.indicator (1 : V × ℝ → ℝ≥0∞)) := measurable_one.indicator hs
  rw [smul_apply,smul_eq_mul,← lintegral_indicator_one hs,← lintegral_indicator_one hs,
    Measure.lintegral_conv hm,Measure.lintegral_conv hm]
  refine (lintegral_mono' h le_rfl).trans_eq ?_
  rw [lintegral_smul_measure,smul_eq_mul]

lemma smul_mono_measure (c : ℝ≥0∞) (h : μ ≤ ν) : c • μ ≤ c • ν :=
  Measure.le_iff.mpr fun s _ => mul_le_mul' (le_refl c) (h s)

/-- The bound for many slow velocities, uniform in the level. -/
theorem local_uniform (h : LocalLimit) : ∃ C : ℝ, 0 < C ∧ ∀ l : ℝ, 8 ≤ l → ∀ m : ℕ, 3 ≤ m →
    ∀ δ : ℝ, 0 < δ → Conc δ (pw (tag (slowLaw l)) m) (ENNReal.ofReal (C*δ^4/(m:ℝ)^2)) := by
  obtain ⟨C₁,hC₁,h1⟩ := h.upper normal (Or.inl rfl)
  obtain ⟨C₂,hC₂,h2⟩ := h.upper (slowLaw 8) (Or.inr rfl)
  let p₀ := (normal (slow 8)).toReal
  have hp₀ : 0 < p₀ := ENNReal.toReal_pos (slow_normal (by norm_num)) (measure_ne_top _ _)
  have hp₀1 : p₀ ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
  let a := p₀/4
  have ha : 0 < a := by positivity
  have ha1 : a ≤ 1 := by unfold a; linarith
  refine ⟨(p₀⁻¹)^3*(4*(C₁+C₂))/a^2,by positivity,fun l hl m hm δ hδ => ?_⟩
  let _ := slow_probability (show (0:ℝ) < l by linarith)
  let _ := slow_probability (show (0:ℝ) < 8 by norm_num)
  let P := tag normal
  let S := tag (slowLaw l)
  let T := tag (slowLaw 8)
  have _ : IsProbabilityMeasure P := tag_probability _
  have _ : IsProbabilityMeasure S := tag_probability _
  have _ : IsProbabilityMeasure T := tag_probability _
  obtain ⟨p,κ,hκ,hpp,hp1,hκ1,hS⟩ := slow_split hl
  let M := 4*(C₁+C₂)*δ^4
  have hM : 0 < M := by positivity
  have c1 : Conc δ (pw P 3) (ENNReal.ofReal (C₁*δ^4/((3:ℕ):ℝ)^2)) :=
    pw_conc normal hδ (h1 3 le_rfl)
  have hδ4 : 0 < δ^4 := by positivity
  have main (k : ℕ) : ∀ j : ℕ, Conc δ (pw P 3 ∗ (pw T j ∗ pw S k))
      (ENNReal.ofReal (M/((j:ℝ)+3+a*k)^2)) := by
    induction k with
    | zero =>
      intro j
      have e : pw T j ∗ pw S 0 = pw T j := Measure.conv_dirac_zero _
      rw [e]
      rcases le_or_gt 3 j with hj | hj
      · have c2 : Conc δ (pw T j) (ENNReal.ofReal (C₂*δ^4/(j:ℝ)^2)) :=
          pw_conc (slowLaw 8) hδ (h2 j hj)
        intro c
        refine (c2.conv (pw P 3) c).trans ?_
        rw [pw_univ,mul_one]
        refine ENNReal.ofReal_le_ofReal ?_
        have hj' : (3:ℝ) ≤ j := by exact_mod_cast hj
        rw [Nat.cast_zero,mul_zero,add_zero,div_le_div_iff₀ (by positivity) (by positivity)]
        have a1 : ((j:ℝ)+3)^2 ≤ 4*(j:ℝ)^2 := by nlinarith
        have a2 := mul_le_mul_of_nonneg_left a1 (show 0 ≤ C₂*δ^4 by positivity)
        have a3 : 0 ≤ 4*C₁*δ^4*(j:ℝ)^2 := by positivity
        unfold M
        linarith
      · rw [Measure.conv_comm]
        intro c
        refine (c1.conv (pw T j) c).trans ?_
        rw [pw_univ,mul_one]
        refine ENNReal.ofReal_le_ofReal ?_
        have hj' : (j:ℝ) ≤ 2 := by exact_mod_cast Nat.lt_succ_iff.mp hj
        have hj0 : (0:ℝ) ≤ j := j.cast_nonneg
        rw [Nat.cast_zero,mul_zero,add_zero,div_le_div_iff₀ (by positivity) (by positivity)]
        have a1 : ((j:ℝ)+3)^2 ≤ 36 := by nlinarith
        have a2 := mul_le_mul_of_nonneg_left a1 (show 0 ≤ C₁*δ^4 by positivity)
        have a3 : 0 ≤ 36*C₂*δ^4 := by positivity
        unfold M
        push_cast
        linarith
    | succ k ih =>
      intro j
      have e : pw P 3 ∗ (pw T j ∗ pw S (k+1)) = ENNReal.ofReal p • (pw P 3 ∗ (pw T (j+1) ∗ pw S k)) +
          κ ∗ (pw P 3 ∗ (pw T j ∗ pw S k)) := by
        have e1 : pw S (k+1) = ENNReal.ofReal p • (T ∗ pw S k) + κ ∗ pw S k := by
          change S ∗ pw S k = _
          have : S = ENNReal.ofReal p • T + κ := hS
          nth_rewrite 1 [this]
          rw [Measure.add_conv,Measure.conv_smul_left]
        have e2 : pw T (j+1) ∗ pw S k = pw T j ∗ (T ∗ pw S k) := by
          change (T ∗ pw T j) ∗ pw S k = _
          rw [Measure.conv_assoc,conv_left]
        rw [e1,e2,Measure.conv_add,Measure.conv_smul_right,Measure.conv_add,
          Measure.conv_smul_right,conv_left (μ:=pw T j) (ν:=κ),conv_left (μ:=pw P 3) (ν:=κ)]
      intro c
      rw [e,add_apply,smul_apply,smul_eq_mul]
      refine (add_le_add (mul_le_mul' le_rfl (ih (j+1) c)) ((ih j).conv κ c)).trans ?_
      have hp0 : 0 ≤ p := hp₀.le.trans hpp
      rw [hκ1,← ENNReal.ofReal_mul hp0,← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (by positivity) (mul_nonneg (by positivity) (by linarith))]
      refine ENNReal.ofReal_le_ofReal ?_
      let s := (j:ℝ)+3+a*k
      have hs : 1 ≤ s := by
        have : 0 ≤ (j:ℝ)+a*k := by positivity
        unfold s; linarith
      have := mul_le_mul_of_nonneg_left (average_step ha (show 4*a ≤ p by unfold a; linarith) hs) hM.le
      have e3 : ((j+1:ℕ):ℝ)+3+a*k = s+1 := by push_cast; unfold s; ring
      have e4 : (j:ℝ)+3+a*((k+1:ℕ):ℝ) = s+a := by push_cast; unfold s; ring
      rw [e3,e4]
      change p*(M/(s+1)^2) + M/s^2*(1-p) ≤ _
      calc _ = M*(p/(s+1)^2 + (1-p)/s^2) := by ring
        _ ≤ _ := this
        _ = _ := by ring
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hm
  have hq : S ≤ ENNReal.ofReal p₀⁻¹ • P := by
    refine Measure.le_iff.mpr fun s hs => ?_
    change (slowLaw l).map mark s ≤ ENNReal.ofReal p₀⁻¹ * normal.map mark s
    rw [Measure.map_apply mark_meas hs,Measure.map_apply mark_meas hs]
    unfold slowLaw
    rw [cond_apply (slow_meas l),ENNReal.ofReal_inv_of_pos hp₀,
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
    have hsub : slow 8 ⊆ slow l := fun x hx => le_trans (show ‖x‖^2 ≤ 8 from hx) hl
    exact mul_le_mul' (ENNReal.inv_le_inv.mpr (measure_mono hsub)) (measure_mono inter_subset_right)
  let q := ENNReal.ofReal p₀⁻¹
  let R := pw S k
  have s1 : S ∗ R ≤ q • (P ∗ R) := conv_le hq
  have s2 : S ∗ (S ∗ R) ≤ (q*q) • (P ∗ (P ∗ R)) := by
    refine (conv_le hq).trans ?_
    rw [conv_left,mul_smul]
    refine smul_mono_measure q ?_
    exact (conv_le hq).trans_eq rfl
  have s3 : S ∗ (S ∗ (S ∗ R)) ≤ (q*(q*q)) • (P ∗ (P ∗ (P ∗ R))) := by
    refine (conv_le hq).trans ?_
    rw [mul_smul]
    refine smul_mono_measure q ?_
    rw [conv_left,conv_left (μ:=P) (ν:=S) (ρ:=R)]
    refine (conv_le hq).trans ?_
    rw [mul_smul]
    refine smul_mono_measure q ?_
    rw [conv_left (μ:=P) (ν:=S)]
    refine (conv_le hq).trans_eq ?_
    rfl
  intro c
  have e5 : pw S (3+k) = S ∗ (S ∗ (S ∗ R)) := by rw [Nat.add_comm]; rfl
  have e6 : P ∗ (P ∗ (P ∗ R)) = pw P 3 ∗ (pw T 0 ∗ R) := by
    have : pw T 0 ∗ R = R := Measure.dirac_zero_conv _
    rw [this]
    change _ = (P ∗ (P ∗ (P ∗ Measure.dirac 0))) ∗ R
    rw [Measure.conv_dirac_zero,Measure.conv_assoc,Measure.conv_assoc]
  change pw S (3+k) (near δ c) ≤ _
  rw [e5]
  refine (s3 (near δ c)).trans ?_
  rw [e6,smul_apply,smul_eq_mul]
  refine (mul_le_mul' le_rfl (main k 0 c)).trans ?_
  have hi : 0 ≤ p₀⁻¹ := by positivity
  unfold q
  rw [← ENNReal.ofReal_mul hi,← ENNReal.ofReal_mul hi,← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hk : (0:ℝ) ≤ k := k.cast_nonneg
  have a1 : a*(((3+k:ℕ):ℝ)) ≤ ((0:ℕ):ℝ)+3+a*k := by push_cast; linarith
  have a2 : (a*(((3+k:ℕ):ℝ)))^2 ≤ (((0:ℕ):ℝ)+3+a*k)^2 := pow_le_pow_left₀ (by positivity) a1 2
  have a3 : M/(((0:ℕ):ℝ)+3+a*k)^2 ≤ M/(a*(((3+k:ℕ):ℝ)))^2 :=
    div_le_div_of_nonneg_left hM.le (by positivity) a2
  refine (mul_le_mul_of_nonneg_left a3 (by positivity)).trans_eq ?_
  unfold M
  field_simp

end KacRelaxation.Fast
