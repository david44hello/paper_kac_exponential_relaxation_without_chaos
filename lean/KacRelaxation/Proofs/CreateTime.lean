-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.CutBound
public import KacRelaxation.Proofs.GasReference
public import KacRelaxation.Proofs.JumpOrder

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation.Create

/-- A function with this first-order upper bound grows no faster than the line. -/
lemma small_steps {u : ℝ → ℝ} {C R T : ℝ} (hT : 0 ≤ T)
    (h : ∀ s t, 0 ≤ s → s ≤ t → t ≤ T → u t ≤ u s + C*(t-s) + R*(t-s)^2) :
    u T ≤ u 0 + C*T := by
  have hk (k : ℕ) (hk : 0 < k) : u T ≤ u 0 + C*T + R*T^2/k := by
    have hk' : (0:ℝ) < k := by exact_mod_cast hk
    let d := T/k
    have hd : 0 ≤ d := by positivity
    have hi (i : ℕ) (hi : i ≤ k) : u (i*d) ≤ u 0 + i*(C*d+R*d^2) := by
      induction i with
      | zero => simp
      | succ i ih =>
        have hle : ((i+1 : ℕ) : ℝ)*d ≤ T := by
          have : ((i+1 : ℕ) : ℝ) ≤ k := by exact_mod_cast hi
          calc _ ≤ (k:ℝ)*d := mul_le_mul_of_nonneg_right this hd
            _ = T := by unfold d; field_simp
        have hs := h (i*d) ((i+1 : ℕ)*d) (by positivity)
          (mul_le_mul_of_nonneg_right (by push_cast; linarith) hd) hle
        have he : ((i+1 : ℕ) : ℝ)*d - i*d = d := by push_cast; ring
        rw [he] at hs
        have := ih (by omega)
        push_cast at hs ⊢
        linarith only [hs,this]
    have := hi k le_rfl
    have he : (k:ℝ)*d = T := by unfold d; field_simp
    rw [he] at this
    refine this.trans_eq ?_
    unfold d
    field_simp
    ring
  have hl : Tendsto (fun k : ℕ => u 0 + C*T + R*T^2/k) atTop (𝓝 (u 0 + C*T + 0)) :=
    tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat _)
  rw [add_zero] at hl
  exact ge_of_tendsto hl ((eventually_gt_atTop 0).mono hk)

variable {n : ℕ} {γ : ℝ} {b : Kernel} {F : ℝ → Gas n → ℝ}

lemma bounded_times {f φ : Gas n → ℝ} {M : ℝ} (hf : Density (πN n) f) (hφ : Measurable φ)
    (hb : ∀ᵐ v ∂πN n, |φ v| ≤ M) :
    Integrable (fun v => φ v * f v) (πN n) ∧ |∫ v, φ v * f v ∂πN n| ≤ M := by
  have hi := density_integrable hf
  have hd : ∀ᵐ v ∂πN n, ‖φ v * f v‖ ≤ M * f v := by
    filter_upwards [hb,hf.nonneg] with v hv hv'
    rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hv']
    exact mul_le_mul_of_nonneg_right hv hv'
  refine ⟨(hi.const_mul M).mono' (hφ.mul hf.meas).aestronglyMeasurable hd,?_⟩
  refine (norm_integral_le_of_norm_le (hi.const_mul M) hd).trans_eq ?_
  rw [integral_const_mul,hf.mass,mul_one]

/-- One bound for the generator on all bounded tests. -/
lemma generator_norm (hb : Cutoff b) (hγ : 0 ≤ γ) (n : ℕ) :
    ∃ Q, 0 ≤ Q ∧ ∀ (φ : Gas n → ℝ) (M : ℝ), 0 ≤ M → (∀ v, |φ v| ≤ M) →
      ∀ v, energy v = 3 * Count n → |gasGenerator γ b φ v| ≤ Q*M := by
  let _ := angle_probability
  obtain ⟨A,hA,ha⟩ := cut_rate_bound hb hγ n
  refine ⟨|(Count n - 1)⁻¹| * ∑ i : Idx n, ∑ _j ∈ Finset.Ioi i, 2*A, by positivity, ?_⟩
  intro φ M _ hp v hv
  rw [gasGenerator,abs_mul,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [← Real.norm_eq_abs]
  refine le_trans (norm_integral_le_of_norm_le_const (C := 2*A*M) ?_) (by simp)
  filter_upwards with u
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (ha i j v hv u).1]
  refine (mul_le_mul (ha i j v hv u).2
    ((abs_sub _ _).trans (add_le_add (hp _) (hp _))) (abs_nonneg _) hA.le).trans_eq (by ring)

lemma generator_sub (hb : Cutoff b) (hγ : 0 ≤ γ) {φ η : Gas n → ℝ} {M : ℝ}
    (hφ : Measurable φ) (hη : Measurable η) (h₁ : ∀ v, |φ v| ≤ M) (h₂ : ∀ v, |η v| ≤ M)
    {v : Gas n} (hv : energy v = 3 * Count n) :
    gasGenerator γ b (fun w => φ w - η w) v = gasGenerator γ b φ v - gasGenerator γ b η v := by
  let _ := angle_probability
  obtain ⟨A,hA,ha⟩ := cut_rate_bound hb hγ n
  have hi (g : Gas n → ℝ) (hg : Measurable g) (hM : ∀ v, |g v| ≤ M) (i j : Idx n) :
      Integrable (fun u => rate γ b (v i) (v j) u * (g (changePair i j v u) - g v)) angular := by
    have hm : Measurable (fun u : V => (v,u)) := measurable_const.prodMk measurable_id
    refine (integrable_const (μ := angular) (A*(M+M))).mono'
      ((((gas_rate_meas i j γ hb.1).comp hm).mul
        ((hg.comp ((gas_change_meas i j).comp hm)).sub measurable_const)).aestronglyMeasurable)
      (ae_of_all _ fun u => ?_)
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (ha i j v hv u).1]
    exact mul_le_mul (ha i j v hv u).2
      ((abs_sub _ _).trans (add_le_add (hM _) (hM _))) (abs_nonneg _) hA.le
  unfold gasGenerator
  rw [← mul_sub,← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← integral_sub (hi φ hφ h₁ i j) (hi η hη h₂ i j)]
  exact integral_congr_ae (ae_of_all _ fun u => by ring)

/-- Increment of the mean of a fixed test. -/
lemma master_step (hF : Master (πN n) (gasGenerator γ b) F) {φ : Gas n → ℝ} (hφ : Measurable φ)
    (hb : ∃ B : ℝ, ∀ v, |φ v| ≤ B) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    IntervalIntegrable (fun r => ∫ v, gasGenerator γ b φ v * F r v ∂πN n) volume s t ∧
    (∫ v, φ v * F t v ∂πN n) - (∫ v, φ v * F s v ∂πN n) =
      ∫ r in s..t, ∫ v, gasGenerator γ b φ v * F r v ∂πN n := by
  obtain ⟨i₁,h₁⟩ := hF.2 φ hφ hb s hs
  obtain ⟨i₂,h₂⟩ := hF.2 φ hφ hb t (hs.trans hst)
  refine ⟨i₁.symm.trans i₂,?_⟩
  rw [h₁,h₂,← intervalIntegral.integral_add_adjacent_intervals i₁ (i₁.symm.trans i₂)]
  ring

/-- A test that moves in time. Its drift is checked on the energy shell. -/
theorem moving_test (hb : Cutoff b) (hγ : 0 ≤ γ) (hF : Master (πN n) (gasGenerator γ b) F)
    {φ : ℝ → Gas n → ℝ} {M R C T : ℝ} (hT : 0 ≤ T) (hM : 0 ≤ M) (hR : 0 ≤ R)
    (hm : ∀ t, Measurable (φ t))
    (hbd : ∀ t, 0 ≤ t → t ≤ T → ∀ v, |φ t v| ≤ M)
    (hlip : ∀ s t, 0 ≤ s → s ≤ t → t ≤ T → ∀ v, |φ t v - φ s v| ≤ R*(t-s))
    (hstep : ∀ s t, 0 ≤ s → s ≤ t → t ≤ T → ∀ v, energy v = 3 * Count n →
      φ t v ≤ φ s v + (t-s)*(C - gasGenerator γ b (φ s) v) + R*(t-s)^2) :
    (∫ v, φ T v * F T v ∂πN n) ≤ (∫ v, φ 0 v * F 0 v ∂πN n) + C*T := by
  obtain ⟨Q,hQ,hgen⟩ := generator_norm hb hγ n
  have hE : ∀ᵐ v ∂πN n, energy v = 3 * Count n := (gas_shell n).mono fun _ h => h.1
  have hEm : MeasurableSet {v : Gas n | energy v = 3 * Count n} :=
    measurableSet_eq_fun (by unfold energy; fun_prop) measurable_const
  refine small_steps (u:=fun t => ∫ v, φ t v * F t v ∂πN n) hT
    (R:=Q*R + Q*(Q*M) + R) ?_
  intro s t hs hst ht
  have hsT := hst.trans ht
  have ht0 := hs.trans hst
  have hds : 0 ≤ t-s := by linarith
  let g := {v : Gas n | energy v = 3 * Count n}.indicator (gasGenerator γ b (φ s))
  have hgm : Measurable g := (gas_generator_meas hb.1 γ (hm s)).indicator hEm
  have hgb (v : Gas n) : |g v| ≤ Q*M := by
    by_cases h : v ∈ {v : Gas n | energy v = 3 * Count n}
    · rw [show g v = _ from indicator_of_mem h _]
      exact hgen _ _ hM (hbd s hs hsT) v h
    · rw [show g v = 0 from indicator_of_notMem h _,abs_zero]
      positivity
  have hge : g =ᵐ[πN n] gasGenerator γ b (φ s) := hE.mono fun v hv => indicator_of_mem hv _
  let G := ∫ v, gasGenerator γ b (φ s) v * F s v ∂πN n
  have hG : (∫ v, g v * F s v ∂πN n) = G :=
    integral_congr_ae (hge.mono fun v hv => by dsimp only; rw [hv])
  -- the generator at time t against the density at a time between s and t
  have hr (r : ℝ) (hr : r ∈ Icc s t) :
      (∫ v, gasGenerator γ b (φ t) v * F r v ∂πN n) ≤ G + (Q*R + Q*(Q*M))*(t-s) := by
    have hd := hF.1 r (hs.trans hr.1)
    have hd' : Measurable (fun v => φ t v - φ s v) := (hm t).sub (hm s)
    have b₁ : ∀ᵐ v ∂πN n, |gasGenerator γ b (fun w => φ t w - φ s w) v| ≤ Q*(R*(t-s)) :=
      hE.mono fun v hv => hgen _ _ (by positivity) (hlip s t hs hst ht) v hv
    obtain ⟨i₁,h₁⟩ := bounded_times hd (gas_generator_meas hb.1 γ hd') b₁
    obtain ⟨i₂,_⟩ := bounded_times hd hgm (ae_of_all _ hgb)
    have he : (∫ v, gasGenerator γ b (φ t) v * F r v ∂πN n) =
        (∫ v, gasGenerator γ b (fun w => φ t w - φ s w) v * F r v ∂πN n) +
          ∫ v, g v * F r v ∂πN n := by
      rw [← integral_add i₁ i₂]
      apply integral_congr_ae
      filter_upwards [hE,hge] with v hv hv'
      rw [generator_sub hb hγ (hm t) (hm s) (hbd t ht0 ht) (hbd s hs hsT) hv,hv']
      ring
    have hst' := (master_step hF hgm ⟨_,hgb⟩ hs hr.1).2
    have hsmall : (∫ x in s..r, ∫ v, gasGenerator γ b g v * F x v ∂πN n) ≤ Q*(Q*M)*(t-s) := by
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (a:=s) (b:=r) (C:=Q*(Q*M))
        (f:=fun x => ∫ v, gasGenerator γ b g v * F x v ∂πN n) (fun x hx => by
          rw [uIoc_of_le hr.1] at hx
          rw [Real.norm_eq_abs]
          exact (bounded_times (hF.1 x (hs.trans hx.1.le)) (gas_generator_meas hb.1 γ hgm)
            (hE.mono fun v hv => hgen _ _ (by positivity) hgb v hv)).2)
      rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hr.1)] at h
      exact (le_abs_self _).trans (h.trans (mul_le_mul_of_nonneg_left (by linarith [hr.2])
        (by positivity)))
    rw [he]
    linarith only [hst',hsmall,hG,(le_abs_self _).trans h₁]
  obtain ⟨hii,hmain⟩ := master_step hF (hm t) ⟨_,hbd t ht0 ht⟩ hs hst
  have hint : (∫ r in s..t, ∫ v, gasGenerator γ b (φ t) v * F r v ∂πN n) ≤
      (t-s)*(G + (Q*R + Q*(Q*M))*(t-s)) := by
    refine (intervalIntegral.integral_mono_on hst hii intervalIntegrable_const hr).trans_eq ?_
    rw [intervalIntegral.integral_const,smul_eq_mul]
  have hds' := hF.1 s hs
  obtain ⟨j₁,_⟩ := bounded_times hds' (hm t) (ae_of_all _ (hbd t ht0 ht))
  obtain ⟨j₂,_⟩ := bounded_times hds' (hm s) (ae_of_all _ (hbd s hs hsT))
  obtain ⟨j₃,_⟩ := bounded_times hds' (gas_generator_meas hb.1 γ (hm s))
    (hE.mono fun v hv => hgen _ _ hM (hbd s hs hsT) v hv)
  have hf := density_integrable hds'
  have hchange : (∫ v, φ t v * F s v ∂πN n) ≤
      (∫ v, φ s v * F s v ∂πN n) + ((t-s)*(C-G) + R*(t-s)^2) := by
    have hi₀ : Integrable (fun v => ((t-s)*C + R*(t-s)^2) * F s v -
        (t-s) * (gasGenerator γ b (φ s) v * F s v)) (πN n) :=
      (hf.const_mul _).sub (j₃.const_mul _)
    have hi : Integrable (fun v => φ s v * F s v + (((t-s)*C + R*(t-s)^2) * F s v -
        (t-s) * (gasGenerator γ b (φ s) v * F s v))) (πN n) := j₂.add hi₀
    refine (integral_mono_ae j₁ hi ?_).trans_eq ?_
    · filter_upwards [hE,hds'.nonneg] with v hv hv'
      linarith only [mul_le_mul_of_nonneg_right (hstep s t hs hst ht v hv) hv']
    · rw [integral_add j₂ hi₀,
        integral_sub (hf.const_mul _) (j₃.const_mul _),integral_const_mul,integral_const_mul,
        hds'.mass]
      ring
  linarith only [hmain,hint,hchange]

end KacRelaxation.Create
