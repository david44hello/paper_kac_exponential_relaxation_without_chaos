-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.CreateTime
public import KacRelaxation.Proofs.GasBounds
public import KacRelaxation.Proofs.GasPairAE

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation.Fast

open Create
variable {n : ℕ} {γ B d : ℝ} {b : Kernel} {F : ℝ → Gas n → ℝ}

/-- The generator does not see null sets. -/
lemma generator_ae (h : CollisionGeometry) {φ η : Gas n → ℝ} (he : φ =ᵐ[πN n] η) :
    gasGenerator γ b φ =ᵐ[πN n] gasGenerator γ b η := by
  let _ := angle_probability
  let _ := gas_probability n
  have hall : ∀ᵐ v ∂πN n, ∀ i j : Idx n, i ≠ j → ∀ᵐ u ∂angular,
      φ v = η v ∧ φ (changePair i j v u) = η (changePair i j v u) := by
    rw [ae_all_iff]; intro i
    rw [ae_all_iff]; intro j
    by_cases hij : i = j
    · exact ae_of_all _ fun v hv => absurd hij hv
    · exact (Measure.ae_ae_of_ae_prod (both_gas_states h hij he)).mono fun v hv _ => hv
  filter_upwards [hall] with v hv
  unfold gasGenerator
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => integral_congr_ae ?_
  filter_upwards [hv i j (Finset.mem_Ioi.mp hj).ne] with u hu
  rw [hu.1,hu.2]

/-- The generator is symmetric on bounded functions. -/
lemma generator_adjoint (h : Balance) (hb : Cutoff b) (hγ : 0 ≤ γ) {φ f : Gas n → ℝ}
    (hφ : Measurable φ) (hf : Measurable f) {M K : ℝ} (h1 : ∀ v, |φ v| ≤ M) (h2 : ∀ v, |f v| ≤ K) :
    (∫ v, gasGenerator γ b φ v * f v ∂πN n) = ∫ v, gasGenerator γ b f v * φ v ∂πN n := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (h1 0)
  have hK : 0 ≤ K := (abs_nonneg _).trans (h2 0)
  let e := fun v _w : Gas n => φ v * f v
  let p := fun v w : Gas n => φ w * f v
  let p' := fun v w : Gas n => f w * φ v
  have hφ1 : Measurable (fun q : Gas n × Gas n => φ q.1) := hφ.comp measurable_fst
  have hφ2 : Measurable (fun q : Gas n × Gas n => φ q.2) := hφ.comp measurable_snd
  have hf1 : Measurable (fun q : Gas n × Gas n => f q.1) := hf.comp measurable_fst
  have hf2 : Measurable (fun q : Gas n × Gas n => f q.2) := hf.comp measurable_snd
  have me : Measurable (Function.uncurry e) := hφ1.mul hf1
  have mp : Measurable (Function.uncurry p) := hφ2.mul hf1
  have mp' : Measurable (Function.uncurry p') := hf2.mul hφ1
  have be : ∃ B, ∀ v w, |e v w| ≤ B := ⟨M*K,fun v w => by
    change |φ v * f v| ≤ _; rw [abs_mul]; exact mul_le_mul (h1 _) (h2 _) (abs_nonneg _) hM⟩
  have bp : ∃ B, ∀ v w, |p v w| ≤ B := ⟨M*K,fun v w => by
    change |φ w * f v| ≤ _; rw [abs_mul]; exact mul_le_mul (h1 _) (h2 _) (abs_nonneg _) hM⟩
  have bp' : ∃ B, ∀ v w, |p' v w| ≤ B := ⟨K*M,fun v w => by
    change |f w * φ v| ≤ _; rw [abs_mul]; exact mul_le_mul (h2 _) (h1 _) (abs_nonneg _) hK⟩
  have bs {q : Gas n → Gas n → ℝ} (hq : ∃ B, ∀ v w, |q v w| ≤ B) :
      ∃ B, ∀ v w, |e v w - q v w| ≤ B := by
    obtain ⟨B₁,hB₁⟩ := be
    obtain ⟨B₂,hB₂⟩ := hq
    exact ⟨B₁+B₂,fun v w => (abs_sub _ _).trans (add_le_add (hB₁ v w) (hB₂ v w))⟩
  have s1 := gas_generator_sum hb hγ f φ (g:=fun v w => e v w - p v w) (me.sub mp) (bs bp)
    (ae_of_all _ fun v w => show φ v * f v - φ w * f v = (φ v - φ w) * f v by ring)
  have s2 := gas_generator_sum hb hγ φ f (g:=fun v w => e v w - p' v w) (me.sub mp') (bs bp')
    (ae_of_all _ fun v w => show φ v * f v - f w * φ v = (f v - f w) * φ v by ring)
  rw [s1,s2]
  congr 2
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
  have hij := (Finset.mem_Ioi.mp hj).ne
  have w (q : Gas n → Gas n → ℝ) (hq : Measurable (Function.uncurry q))
      (hq' : ∃ B, ∀ v w, |q v w| ≤ B) :
      (∫ r, weighted γ b i j (fun v w => e v w - q v w) r ∂(πN n).prod angular) =
      (∫ r, weighted γ b i j e r ∂(πN n).prod angular) -
        ∫ r, weighted γ b i j q r ∂(πN n).prod angular := by
    rw [← integral_sub (weighted_int hb hγ i j me be) (weighted_int hb hγ i j hq hq')]
    exact integral_congr_ae (ae_of_all _ fun r => by unfold weighted; ring)
  rw [w p mp bp,w p' mp' bp',weighted_swap h hb hγ hij mp bp]
  congr 1
  exact integral_congr_ae (ae_of_all _ fun r => by unfold weighted p p'; ring)

/-- The bounds of the initial density stay true. -/
lemma keep_bounds (h : CollisionGeometry) (hb : Cutoff b) (hγ : 0 ≤ γ) (hF : CutSolution γ b F)
    (hd : 0 < d) (hB : 0 ≤ B) (h0 : ∀ᵐ v ∂πN n, d ≤ F 0 v) (h1 : ∀ᵐ v ∂πN n, F 0 v ≤ B)
    (t : ℝ) (ht : 0 ≤ t) : (∀ᵐ v ∂πN n, d ≤ F t v) ∧ ∀ᵐ v ∂πN n, F t v ≤ B := by
  let _ := gas_probability n
  obtain ⟨q,hj⟩ := cut_jump h hγ hb n
  refine ⟨?_,jump_cap hj hF.1 hB h1 t ht⟩
  have f1 : TestFlow (πN n) (gasGain γ b q) q (fun _ _ => (1:ℝ)) := by
    intro φ hp
    refine ⟨continuousOn_const,fun t _ => ?_⟩
    have he : meanTest (πN n) (fun _ => (1:ℝ)) (gasGain γ b q φ) =
        meanTest (πN n) (fun _ => (1:ℝ)) φ := by
      simp only [meanTest,integral_mul_const,hj.stationary φ hp]
    rw [he,sub_self,mul_zero]
    exact hasDerivAt_const _ _
  have hm (t : ℝ) (φ : Gas n → ℝ) : meanTest (πN n) (fun v => F t v / d) φ =
      meanTest (πN n) (F t) φ / d := by
    unfold meanTest
    rw [← integral_div]
    exact integral_congr_ae (ae_of_all _ fun v => by dsimp only; ring)
  have f2 : TestFlow (πN n) (gasGain γ b q) q (fun t v => F t v / d) := by
    intro φ hp
    obtain ⟨c1,c2⟩ := gain_equation hj hF.1 hp
    simp only [hm]
    refine ⟨c1.div_const _,fun t ht => ?_⟩
    have := (c2 t ht).div_const d
    convert this using 1
    ring
  have hden : Density (πN n) (fun _ => (1:ℝ)) :=
    ⟨measurable_const,ae_of_all _ fun _ => zero_le_one,by simp⟩
  have := jump_order hj f1 f2 (fun _ _ => hden) (fun t ht => ⟨(hF.1.1 t ht).meas.div_const _,
    (density_integrable (hF.1.1 t ht)).div_const _,
    (hF.1.1 t ht).nonneg.mono fun v hv => div_nonneg hv hd.le⟩)
    (h0.mono fun v hv => (one_le_div hd).mpr hv) t ht
  exact this.mono fun v hv => (one_le_div hd).mp hv

/-- A solution in its bounds, in a version that is defined for each state, and its step in time. -/
theorem time_step (h : CollisionGeometry) (hb : Cutoff b) (hγ : 0 ≤ γ) (hF : CutSolution γ b F)
    (hd : 0 < d) (hdB : d ≤ B) (h0 : ∀ᵐ v ∂πN n, d ≤ F 0 v) (h1 : ∀ᵐ v ∂πN n, F 0 v ≤ B) :
    ∃ (f : ℝ → Gas n → ℝ) (R : ℝ), 0 ≤ R ∧ (∀ t, Measurable (f t)) ∧
      (∀ t v, d ≤ f t v ∧ f t v ≤ B) ∧ (∀ t, 0 ≤ t → f t =ᵐ[πN n] F t) ∧
      ∀ s t, 0 ≤ s → s ≤ t → (∀ᵐ v ∂πN n, |f t v - f s v| ≤ R*(t-s)) ∧
        ∀ᵐ v ∂πN n, |f t v - f s v - (t-s)*gasGenerator γ b (f t) v| ≤ R*(t-s)^2 := by
  let _ := gas_probability n
  have hB : 0 < B := hd.trans_le hdB
  obtain ⟨Q,hQ,hgen⟩ := generator_norm hb hγ n
  have hE : ∀ᵐ v ∂πN n, energy v = 3 * Count n := (gas_shell n).mono fun _ h => h.1
  let f := fun (t : ℝ) v => max d (min B (F (max t 0) v))
  have hfm (t : ℝ) : Measurable (f t) :=
    measurable_const.max (measurable_const.min (hF.1.1 _ (le_max_right _ _)).meas)
  have hfb (t : ℝ) (v : Gas n) : d ≤ f t v ∧ f t v ≤ B :=
    ⟨le_max_left _ _,max_le hdB (min_le_left _ _)⟩
  have hfa (t : ℝ) (v : Gas n) : |f t v| ≤ B := by
    rw [abs_of_nonneg (hd.le.trans (hfb t v).1)]; exact (hfb t v).2
  have hfF (t : ℝ) (ht : 0 ≤ t) : f t =ᵐ[πN n] F t := by
    obtain ⟨a1,a2⟩ := keep_bounds h hb hγ hF hd hB.le h0 h1 t ht
    filter_upwards [a1,a2] with v h1 h2
    change max d (min B (F (max t 0) v)) = _
    rw [max_eq_left ht,min_eq_right h2,max_eq_right h1]
  have hfi (t : ℝ) : Integrable (f t) (πN n) :=
    (integrable_const B).mono' (hfm t).aestronglyMeasurable (ae_of_all _ (hfa t))
  have hgm (t : ℝ) : Measurable (gasGenerator γ b (f t)) := gas_generator_meas hb.1 γ (hfm t)
  have hgb (t : ℝ) : ∀ᵐ v ∂πN n, |gasGenerator γ b (f t) v| ≤ Q*B :=
    hE.mono fun v hv => hgen _ _ hB.le (hfa t) v hv
  have hgi (t : ℝ) : Integrable (gasGenerator γ b (f t)) (πN n) :=
    (integrable_const (Q*B)).mono' (hgm t).aestronglyMeasurable (hgb t)
  -- the equation on sets
  have hset (S : Set (Gas n)) (hS : MeasurableSet S) (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) :
      IntervalIntegrable (fun r => ∫ v in S, gasGenerator γ b (f r) v ∂πN n) volume s t ∧
      (∫ v in S, f t v ∂πN n) - (∫ v in S, f s v ∂πN n) =
        ∫ r in s..t, ∫ v in S, gasGenerator γ b (f r) v ∂πN n := by
    let φ : Gas n → ℝ := S.indicator 1
    have hφ : Measurable φ := measurable_one.indicator hS
    have hφb (v : Gas n) : |φ v| ≤ 1 := by
      unfold φ
      by_cases hv : v ∈ S
      · rw [indicator_of_mem hv]; simp
      · rw [indicator_of_notMem hv]; simp
    have hφ1 (g : Gas n → ℝ) : (∫ v, φ v * g v ∂πN n) = ∫ v in S, g v ∂πN n := by
      rw [← integral_indicator hS]
      refine integral_congr_ae (ae_of_all _ fun v => ?_)
      change S.indicator 1 v * g v = S.indicator g v
      by_cases hv : v ∈ S
      · rw [indicator_of_mem hv,indicator_of_mem hv]; simp
      · rw [indicator_of_notMem hv,indicator_of_notMem hv,zero_mul]
    obtain ⟨i1,e1⟩ := master_step hF.1 hφ ⟨1,hφb⟩ hs hst
    have hr (r : ℝ) (hr : 0 ≤ r) : (∫ v, gasGenerator γ b φ v * F r v ∂πN n) =
        ∫ v in S, gasGenerator γ b (f r) v ∂πN n := by
      rw [← hφ1,integral_congr_ae ((hfF r hr).mono fun v hv => by
        change gasGenerator γ b φ v * F r v = gasGenerator γ b φ v * f r v
        rw [hv]),generator_adjoint (gas_balance h) hb hγ hφ (hfm r) hφb (hfa r)]
      exact integral_congr_ae (ae_of_all _ fun v => mul_comm _ _)
    have hv (r : ℝ) (hr : 0 ≤ r) : (∫ v, φ v * F r v ∂πN n) = ∫ v in S, f r v ∂πN n := by
      rw [← hφ1]
      exact integral_congr_ae ((hfF r hr).mono fun v hv => by dsimp only; rw [hv])
    rw [hv t (hs.trans hst),hv s hs] at e1
    have hcongr : ∀ r ∈ uIcc s t, (∫ v, gasGenerator γ b φ v * F r v ∂πN n) =
        ∫ v in S, gasGenerator γ b (f r) v ∂πN n := fun r hr' => by
      rw [uIcc_of_le hst] at hr'
      exact hr r (hs.trans hr'.1)
    refine ⟨i1.congr fun r hr' => hcongr r (uIoc_subset_uIcc hr'),?_⟩
    rw [e1]
    exact intervalIntegral.integral_congr hcongr
  have hsets {g : Gas n → ℝ} (hg : Integrable g (πN n)) {K : ℝ}
      (hK : ∀ S, MeasurableSet S → |∫ v in S, g v ∂πN n| ≤ K*(πN n).real S) :
      ∀ᵐ v ∂πN n, |g v| ≤ K := by
    have a1 : g ≤ᵐ[πN n] fun _ => K := ae_le_of_forall_setIntegral_le hg (integrable_const _)
      fun S hS _ => by
        rw [setIntegral_const,smul_eq_mul,mul_comm]
        exact (le_abs_self _).trans (hK S hS)
    have a2 : (fun v => -g v) ≤ᵐ[πN n] fun _ => K :=
      ae_le_of_forall_setIntegral_le hg.neg (integrable_const _) fun S hS _ => by
        rw [setIntegral_const,smul_eq_mul,mul_comm]
        change (∫ v in S, -g v ∂πN n) ≤ _
        rw [integral_neg]
        exact (neg_le_abs _).trans (hK S hS)
    filter_upwards [a1,a2] with v h1 h2
    exact abs_le.mpr ⟨by linarith,h1⟩
  have hsmall {g : Gas n → ℝ} {K : ℝ} (hg : ∀ᵐ v ∂πN n, |g v| ≤ K) (S : Set (Gas n)) :
      |∫ v in S, g v ∂πN n| ≤ K*(πN n).real S := by
    rw [← Real.norm_eq_abs]
    exact norm_setIntegral_le_of_norm_le_const_ae (measure_lt_top _ _)
      (ae_restrict_of_ae hg |>.mono fun v hv => by rwa [Real.norm_eq_abs])
  have lip (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) : ∀ᵐ v ∂πN n, |f t v - f s v| ≤ Q*B*(t-s) := by
    refine hsets (g:=fun v => f t v - f s v) ((hfi t).sub (hfi s)) fun S hS => ?_
    rw [integral_sub (hfi t).integrableOn (hfi s).integrableOn,(hset S hS s t hs hst).2]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a:=s) (b:=t)
      (C:=Q*B*(πN n).real S) (f:=fun r => ∫ v in S, gasGenerator γ b (f r) v ∂πN n)
      (fun r _ => by rw [Real.norm_eq_abs]; exact hsmall (hgb r) S)
    rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hst)] at h
    exact h.trans_eq (by ring)
  have hdiff (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) :
      ∀ᵐ v ∂πN n, |gasGenerator γ b (f s) v - gasGenerator γ b (f t) v| ≤ Q*(Q*B*(t-s)) := by
    let K := Q*B*(t-s)
    have hK : 0 ≤ K := mul_nonneg (by positivity) (sub_nonneg.mpr hst)
    let g := fun v => max (-K) (min K (f s v - f t v))
    have hgK (v : Gas n) : |g v| ≤ K :=
      abs_le.mpr ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩
    have hge : (fun v => f s v - f t v) =ᵐ[πN n] g := (lip s t hs hst).mono fun v hv => by
      rw [abs_sub_comm] at hv
      obtain ⟨h1,h2⟩ := abs_le.mp hv
      change _ = max (-K) (min K (f s v - f t v))
      rw [min_eq_right h2,max_eq_right h1]
    filter_upwards [hE,generator_ae (γ:=γ) (b:=b) h hge] with v hv h1
    rw [← generator_sub hb hγ (hfm s) (hfm t) (hfa s) (hfa t) hv,h1]
    exact hgen g K hK hgK v hv
  refine ⟨f,Q*B+Q*(Q*B),by positivity,hfm,hfb,hfF,fun s t hs hst => ⟨?_,?_⟩⟩
  · have hds : 0 ≤ t-s := sub_nonneg.mpr hst
    refine (lip s t hs hst).mono fun v hv => hv.trans ?_
    have : 0 ≤ Q*(Q*B)*(t-s) := by positivity
    linarith
  have hds : 0 ≤ t-s := sub_nonneg.mpr hst
  have hmain : ∀ᵐ v ∂πN n, |f t v - f s v - (t-s)*gasGenerator γ b (f t) v| ≤ Q*(Q*B)*(t-s)^2 := by
    refine hsets (g:=fun v => f t v - f s v - (t-s)*gasGenerator γ b (f t) v)
      (((hfi t).sub (hfi s)).sub ((hgi t).const_mul _)) fun S hS => ?_
    obtain ⟨i1,e1⟩ := hset S hS s t hs hst
    have e2 : (∫ v in S, (f t v - f s v - (t-s)*gasGenerator γ b (f t) v) ∂πN n) =
        ∫ r in s..t, ((∫ v in S, gasGenerator γ b (f r) v ∂πN n) -
          ∫ v in S, gasGenerator γ b (f t) v ∂πN n) := by
      rw [intervalIntegral.integral_sub i1 intervalIntegrable_const,← e1,
        intervalIntegral.integral_const,smul_eq_mul]
      have i2 : Integrable (fun v => f t v - f s v) ((πN n).restrict S) :=
        (hfi t).integrableOn.sub (hfi s).integrableOn
      have i3 : Integrable (fun v => (t-s)*gasGenerator γ b (f t) v) ((πN n).restrict S) :=
        (hgi t).integrableOn.const_mul _
      rw [integral_sub i2 i3,integral_sub (hfi t).integrableOn (hfi s).integrableOn,
        integral_const_mul]
    rw [e2]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a:=s) (b:=t)
      (C:=Q*(Q*B*(t-s))*(πN n).real S) (f:=fun r => (∫ v in S, gasGenerator γ b (f r) v ∂πN n) -
          ∫ v in S, gasGenerator γ b (f t) v ∂πN n) (fun r hr => by
        rw [uIoc_of_le hst] at hr
        rw [Real.norm_eq_abs,← integral_sub (hgi r).integrableOn (hgi t).integrableOn]
        refine hsmall ((hdiff r t (hs.trans hr.1.le) hr.2).mono fun v hv => hv.trans ?_) S
        have : Q*B*(t-r) ≤ Q*B*(t-s) := mul_le_mul_of_nonneg_left (by linarith [hr.1]) (by positivity)
        exact mul_le_mul_of_nonneg_left this hQ)
    rw [Real.norm_eq_abs,abs_of_nonneg hds] at h
    exact h.trans_eq (by ring)
  refine hmain.mono fun v hv => hv.trans ?_
  have : 0 ≤ Q*B*(t-s)^2 := by positivity
  linarith

end KacRelaxation.Fast
