-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.CreateResult

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation.Create

variable {n : ℕ} {c : ℝ} {γ : ℝ} {b : Kernel} {K τ₀ : ℝ → ℝ}

lemma shift_master {F : ℝ → Gas n → ℝ} (hF : Master (πN n) (gasGenerator γ b) F) {s : ℝ}
    (hs : 0 ≤ s) : Master (πN n) (gasGenerator γ b) (fun t => F (s+t)) := by
  refine ⟨fun t ht => hF.1 _ (add_nonneg hs ht),fun φ hφ hb t ht => ?_⟩
  obtain ⟨hi,he⟩ := master_step hF hφ hb hs (le_add_of_nonneg_right ht)
  have hi' := hi.comp_add_left s
  simp only [sub_self,add_sub_cancel_left] at hi'
  refine ⟨hi',?_⟩
  have hc := intervalIntegral.integral_comp_add_left (a:=0) (b:=t)
    (fun r => ∫ v, gasGenerator γ b φ v * F r v ∂πN n) s
  rw [add_zero] at hc
  change (∫ v, φ v * F (s+t) v ∂πN n) = (∫ v, φ v * F (s+0) v ∂πN n) +
    ∫ r in (0:ℝ)..t, ∫ v, gasGenerator γ b φ v * F (s+r) v ∂πN n
  rw [hc,add_zero]
  linarith only [he]

lemma power_wt {a r : ℝ} (hγ : 0 < γ) (ha : 0 ≤ a) (hr : 0 ≤ r) (v : V) :
    exp (a*r*‖v‖^γ) ≤ wt (γ/2) (lam (γ/2) a r) (‖v‖^2) := by
  have har : 0 ≤ a*r := mul_nonneg ha hr
  have hl := lam_nonneg (s:=γ/2) ha hr
  have h : (lam (γ/2) a r*‖v‖^2)^(γ/2) = a*r*‖v‖^γ := by
    rw [mul_rpow hl (sq_nonneg _),← norm_half hγ.le,lam,← rpow_mul har,
      one_div_mul_cancel (by linarith : γ/2 ≠ 0),rpow_one]
  rw [wt,exp_le_exp,← h]
  exact rpow_le_rpow (by positivity) (by linarith) (by linarith)

/-- Uniform exponential moments for all solutions with a bounded kernel. -/
theorem all_times (hγ : 0 < γ) (hg : γ ≤ 1) (hc : 0 < c) (hK : ∀ ε, 0 < ε → 0 ≤ K ε)
    (hτ : ∀ ε, 0 < ε → 0 < τ₀ ε) :
    ∃ a T C : ℝ, 0 < a ∧ 0 < T ∧ 0 < C ∧
      ∀ b, Cutoff b → Povzner γ b c K τ₀ → CutSymmetry γ b → ∀ (n : ℕ) (F : ℝ → Gas n → ℝ),
      CutSolution γ b F → ∀ t, 0 < t →
        (∫ v, exp (a * min t T * ‖v 0‖^γ) * F t v ∂πN n) ≤ C := by
  obtain ⟨a,T,C,ha,hT,hC,hT1,ha1,h⟩ := short_time hγ hg hc hK hτ
  refine ⟨a,T,C,ha,hT,hC,?_⟩
  intro b hb hp hsym n F hF t ht
  let r := min t T
  have hr : 0 ≤ r := le_min ht.le hT.le
  have hrt : r ≤ t := min_le_left ..
  have hm := shift_master hF.1 (sub_nonneg.mpr hrt)
  have hb' := h b hb hp n _ hm (fun u hu => hsym n F hF _ (add_nonneg (sub_nonneg.mpr hrt) hu))
    r hr (min_le_right ..)
  simp only [sub_add_cancel] at hb'
  refine le_trans ?_ hb'
  have hd := hF.1.1 t ht.le
  have har : 0 ≤ a*r := mul_nonneg ha.le hr
  have hi := (bounded_times hd ((weight_meas (γ/2) (lam (γ/2) a r)).comp (measurable_pi_apply 0))
    (weight_shell (by linarith) (lam_nonneg ha.le hr) n 0)).1
  refine integral_mono_of_nonneg (hd.nonneg.mono fun v hv => mul_nonneg (exp_pos _).le hv) hi
    (hd.nonneg.mono fun v hv => mul_le_mul_of_nonneg_right ?_ hv)
  exact power_wt hγ ha.le hr (v 0)

/-- Passage to a kernel without cut-off. The constants must not depend on the truncation. -/
theorem creation_limit (hγ : 0 < γ) (hg : γ ≤ 1) (hc : 0 < c) (hK : ∀ ε, 0 < ε → 0 ≤ K ε)
    (hτ : ∀ ε, 0 < ε → 0 < τ₀ ε) (hs : ∀ b, Cutoff b → CutSymmetry γ b)
    (hcut : Cutoff b → Povzner γ b c K τ₀)
    (htr : ∀ᶠ m : ℕ in atTop, Cutoff (truncate b m) ∧ Povzner γ (truncate b m) c K τ₀) :
    Creation γ b := by
  obtain ⟨a,T,C,ha,hT,hC,h⟩ := all_times hγ hg hc hK hτ
  refine ⟨a,T,C,ha,hT,hC,?_⟩
  intro n F hF _ t ht
  let g := fun v : Gas n => exp (a * min t T * ‖v 0‖^γ)
  have hr : 0 ≤ min t T := le_min ht.le hT.le
  have hgm : Measurable g := by unfold g; fun_prop
  let M := exp (1 + lam (γ/2) a (min t T) * (3*Count n))
  have hgb : ∀ᵐ v ∂πN n, |g v| ≤ M := by
    filter_upwards [weight_shell (s:=γ/2) (by linarith) (lam_nonneg (s:=γ/2) ha.le hr) n 0] with v hv
    rw [abs_of_pos (wt_pos ..)] at hv
    rw [show |g v| = g v from abs_of_pos (exp_pos _)]
    exact (power_wt hγ ha.le hr (v 0)).trans hv
  have hmain : Density (πN n) (F t) ∧ (∫ v, g v * F t v ∂πN n) ≤ C := by
    rcases hF with ⟨hb,hF⟩ | ⟨hd,_,G,hG,hl⟩
    · exact ⟨hF.1.1 t ht.le,h b hb (hcut hb) (hs b hb) n F hF t ht⟩
    refine ⟨hd t ht.le,?_⟩
    have hf := density_integrable (hd t ht.le)
    have hi := (bounded_times (hd t ht.le) hgm hgb).1
    have hlim : Tendsto (fun m => M * ∫ v, |G m t v - F t v| ∂πN n) atTop (𝓝 0) := by
      simpa using (hl t ht.le).const_mul M
    have hle : ∀ᶠ m : ℕ in atTop,
        (∫ v, g v * F t v ∂πN n) ≤ C + M * ∫ v, |G m t v - F t v| ∂πN n := by
      filter_upwards [htr] with m hm
      have hGd := (hG m).1.1.1 t ht.le
      have hgi := (bounded_times hGd hgm hgb).1
      have hbound := h _ hm.1 hm.2 (hs _ hm.1) n (G m) (hG m).1 t ht
      have hdi : Integrable (fun v => |G m t v - F t v|) (πN n) :=
        ((density_integrable hGd).sub hf).abs
      have := integral_mono_ae hi (hgi.add (hdi.const_mul M)) (by
        filter_upwards [hgb] with v hv
        have h1 := neg_le_abs (G m t v - F t v)
        have h2 := mul_le_mul_of_nonneg_right hv (abs_nonneg (G m t v - F t v))
        have h3 : 0 ≤ g v := (exp_pos _).le
        rw [abs_of_nonneg h3] at h2
        have h4 := mul_le_mul_of_nonneg_left h1 h3
        change g v * F t v ≤ g v * G m t v + M * |G m t v - F t v|
        linarith only [h2,h4])
      rw [integral_add' hgi (hdi.const_mul M),integral_const_mul] at this
      exact this.trans (add_le_add hbound le_rfl)
    have := ge_of_tendsto (tendsto_const_nhds.add hlim) hle
    rwa [add_zero] at this
  obtain ⟨hd,hle⟩ := hmain
  have hi := (bounded_times hd hgm hgb).1
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (hd.nonneg.mono fun v hv => mul_nonneg (exp_pos _).le hv)]
  exact ENNReal.ofReal_le_ofReal hle

/-- Theorem 4.12 for bounded kernels. This includes hard spheres. -/
theorem creation_cutoff (h : CollisionGeometry) (hγ : 0 < γ) (hg : γ ≤ 1) (hb : Cutoff b) :
    Creation γ b := by
  obtain ⟨c,K,hc,hK,hp⟩ := cut_povzner h hb hγ hg
  obtain ⟨A,hA,ha⟩ := hb.bound
  refine creation_limit hγ hg hc hK (fun _ _ => one_pos)
    (fun _ hb => cutoff_symmetry h hγ.le hb) (fun _ => hp) ?_
  filter_upwards [eventually_ge_atTop (Nat.ceil A)] with m hm
  have hAm : A ≤ m := (Nat.le_ceil A).trans (by exact_mod_cast hm)
  have he : ∀ θ ∈ Icc (0:ℝ) π, truncate b m θ = b θ := fun θ ht =>
    min_eq_left ((ha θ ht).trans hAm)
  have hsub {θ : ℝ} (ht : θ ∈ Ioc (0:ℝ) π) : θ ∈ Icc (0:ℝ) π := ⟨ht.1.le,ht.2⟩
  have hm0 : (0:ℝ) ≤ m := Nat.cast_nonneg _
  refine ⟨⟨⟨hb.1.1.min measurable_const,fun θ ht => (he θ ht).symm ▸ hb.1.2 θ ht⟩,?_,
    ⟨m,fun θ _ => min_le_right ..⟩⟩,?_⟩
  · obtain ⟨a,r,ha0,hap,hr,hl⟩ := hb.2.1
    exact ⟨a,r,ha0,hap,hr,fun θ ht => (hl θ ht).trans_eq (he θ ⟨ht.1.le,ht.2.trans hap⟩).symm⟩
  · intro ε hε τ h0 h1
    obtain ⟨J,h1,h2,h3⟩ := hp ε hε τ h0 h1
    refine ⟨J,h1,h2,fun e he' v w => ?_⟩
    have : pairMean γ (truncate b m) (wt (γ/2) τ) e v w = pairMean γ b (wt (γ/2) τ) e v w := by
      unfold pairMean rate
      simp only [he _ ⟨InnerProductGeometry.angle_nonneg ..,InnerProductGeometry.angle_le_pi ..⟩]
    rw [this]
    exact h3 e he' v w

end KacRelaxation.Create
