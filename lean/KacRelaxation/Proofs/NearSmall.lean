-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.NearResult
public import KacRelaxation.Proofs.PeelTail

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology InnerProductGeometry
open scoped ENNReal

namespace KacRelaxation.Near

open Create
variable {n : ℕ} {γ A a m ρ : ℝ} {b : Kernel} {F : ℝ → Gas n → ℝ} {i j : Idx n}

lemma power_exp {c p : ℝ} (hc : 0 < c) (hp : 0 ≤ p) :
    ∃ K : ℝ, 0 < K ∧ ∀ y : ℝ, 0 ≤ y → y^p ≤ K*exp (c*y) := by
  obtain ⟨k,hk⟩ := exists_nat_ge p
  have hf : (0:ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  refine ⟨1+k.factorial/c^k,by positivity,fun y hy => ?_⟩
  have hy' : 0 ≤ c*y := mul_nonneg hc.le hy
  have h1 : 1 ≤ exp (c*y) := one_le_exp hy'
  have h2 : 0 ≤ (k.factorial:ℝ)/c^k*exp (c*y) := by positivity
  rcases le_total y 1 with h | h
  · have := rpow_le_one hy h hp
    linarith
  · have a1 : y^p ≤ y^k := by
      rw [← rpow_natCast]; exact rpow_le_rpow_of_exponent_le h hk
    have a2 := pow_div_factorial_le_exp (c*y) hy' k
    rw [div_le_iff₀ hf,mul_pow] at a2
    have a3 : y^k ≤ k.factorial/c^k*exp (c*y) := by
      rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
      linarith
    linarith

lemma coordinate_bound {v : Gas n} (hv : energy v = 3*Count n) (j : Idx n) :
    ‖v j‖^2 ≤ 3*Count n := by
  rw [← hv]
  exact Finset.single_le_sum (f:=fun k => ‖v k‖^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)

lemma fourth_int {f : Gas n → ℝ} (hf : Density (πN n) f) (j : Idx n) :
    Integrable (fun v => ‖v j‖^4 * f v) (πN n) := by
  have hm : Measurable (fun v : Gas n => ‖v j‖^4) := by fun_prop
  refine (bounded_times (M:=(3*Count n)^2) hf hm ((gas_shell n).mono fun v hv => ?_)).1
  rw [abs_of_nonneg (by positivity)]
  have := pow_le_pow_left₀ (sq_nonneg _) (coordinate_bound hv.1 j) 2
  calc _ = (‖v j‖^2)^2 := by ring
    _ ≤ _ := this

/-- Fourth moments are bounded after a fixed time, whatever the bounded initial density is. -/
theorem fourth_moment (h : CollisionGeometry) (hγ : 0 < γ) (hg : γ ≤ 1) (hb : Cutoff b) :
    ∃ C T : ℝ, 0 < C ∧ 0 < T ∧ ∀ (n : ℕ) (F : ℝ → Gas n → ℝ), CutSolution γ b F →
      Bdd (πN n) (F 0) → ∀ t, T ≤ t → ∀ j : Idx n, (∫ v, ‖v j‖^4 * F t v ∂πN n) ≤ C := by
  obtain ⟨c,T,C,hc,hT,hC,hcr⟩ := gas_creation h γ b hγ hg (Or.inr hb)
  obtain ⟨K,hK,hKe⟩ := power_exp (p:=4/γ) (mul_pos hc hT) (by positivity)
  refine ⟨K*C,T,by positivity,hT,fun n F hF hB t ht j => ?_⟩
  have ht0 : 0 < t := hT.trans_le ht
  have hd := hF.1.1 t ht0.le
  have h1 := hcr n F (Or.inl ⟨hb,hF⟩) hB t ht0
  rw [min_eq_right ht] at h1
  have hx (v : Gas n) : ‖v 0‖^4 ≤ K*exp (c*T*‖v 0‖^γ) := by
    have := hKe (‖v 0‖^γ) (rpow_nonneg (norm_nonneg _) _)
    rw [← rpow_mul (norm_nonneg _),mul_div_cancel₀ _ hγ.ne'] at this
    calc ‖v 0‖^4 = ‖v 0‖^(4:ℝ) := by rw [← rpow_natCast]; norm_num
      _ ≤ _ := this
  have h2 : (∫ v, ‖v 0‖^4 * F t v ∂πN n) ≤ K*C := by
    refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp ?_
    rw [ofReal_integral_eq_lintegral_ofReal (fourth_int hd 0) (hd.nonneg.mono fun v hv =>
      mul_nonneg (by positivity) hv),ENNReal.ofReal_mul hK.le]
    refine le_trans ?_ (mul_le_mul' le_rfl h1)
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae (hd.nonneg.mono fun v hv => ?_)
    rw [← ENNReal.ofReal_mul hK.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have := mul_le_mul_of_nonneg_right (hx v) hv
    linarith
  have hs := cutoff_symmetry h hγ.le hb n F hF t ht0.le
  have h3 : (∫ v, ‖v j‖^4 * F t v ∂πN n) = ∫ v, ‖v 0‖^4 * F t v ∂πN n := by
    let e := Equiv.swap (0:Idx n) j
    have hm : Measurable (fun v : Gas n => ‖v j‖^4) := by fun_prop
    rw [← Peel.perm_int (g:=fun v => ‖v j‖^4 * F t v) (hm.mul hd.meas) e]
    refine integral_congr_ae ((hs e).mono fun v hv => ?_)
    dsimp only
    rw [hv]
    simp [e]
  rw [h3]; exact h2

/-- Two particles are rarely close after a long time, for all particle numbers and all bounded
symmetric initial densities. -/
theorem near_small (h : CollisionGeometry) (hγ : 0 < γ) (hg : γ ≤ 1) (hb : Cutoff b)
    {ε : ℝ} (hε : 0 < ε) : ∃ T ρ : ℝ, 0 < T ∧ 0 < ρ ∧ ρ ≤ 1 ∧ ∀ (n : ℕ) (F : ℝ → Gas n → ℝ),
      CutSolution γ b F → Bdd (πN n) (F 0) → ∀ t, T ≤ t →
        (∫ v, close ρ v * F t v ∂πN n) ≤ ε := by
  obtain ⟨C,T₁,hC,hT₁,h4⟩ := fourth_moment h hγ hg hb
  obtain ⟨A,hA0,hA⟩ := hb.bound
  obtain ⟨a,m,hl⟩ := hb.2.1
  have hlr := lowRate_pos hl
  let R := max 1 (√(48*C/ε))
  have hR : 1 ≤ R := le_max_left _ _
  have hR0 : 0 < R := by linarith
  have hR2 : 16*C/R^2 ≤ ε/3 := by
    have h1 : 48*C/ε ≤ R^2 := by
      have := pow_le_pow_left₀ (sqrt_nonneg _) (le_max_right 1 (√(48*C/ε))) 2
      rwa [sq_sqrt (by positivity)] at this
    rw [div_le_iff₀ hε] at h1
    rw [div_le_iff₀ (by positivity)]
    linarith
  let c := lowRate a m/R^2
  have hc : 0 < c := by positivity
  let ρ := min 1 ((ε*c/(12*A))^(1/γ))
  have hq : 0 < ε*c/(12*A) := by positivity
  have hρ : 0 < ρ := lt_min one_pos (rpow_pos_of_pos hq _)
  have hρ1 : ρ ≤ 1 := min_le_left _ _
  have hργ : 4*A*ρ^γ ≤ c*(ε/3) := by
    have h1 : ρ^γ ≤ ε*c/(12*A) := by
      have := rpow_le_rpow hρ.le (min_le_right 1 ((ε*c/(12*A))^(1/γ))) hγ.le
      rwa [← rpow_mul hq.le,one_div_mul_cancel hγ.ne',rpow_one] at this
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  let S := 3/(ε*c)
  refine ⟨T₁+S,ρ,by positivity,hρ,hρ1,fun n F hF hB t ht => ?_⟩
  let _ := gas_probability n
  have hN : 2 ≤ Count n := by unfold Count; push_cast; linarith [n.cast_nonneg (α:=ℝ)]
  let E := fun s => ∫ v, close ρ v * F s v ∂πN n
  let L := gasGenerator (n:=n) γ b (close ρ)
  have hcm := close_meas (n:=n) ρ
  have hca (v : Gas n) : |close ρ v| ≤ 1 := by
    rw [abs_of_nonneg (close_range ρ v).1]; exact (close_range ρ v).2
  obtain ⟨Q,hQ,hgen⟩ := generator_norm hb hγ.le n
  have hLm : Measurable L := gas_generator_meas hb.1 γ hcm
  have hLb : ∀ᵐ v ∂πN n, |L v| ≤ Q*1 :=
    (gas_shell n).mono fun v hv => hgen _ 1 zero_le_one hca v hv.1
  have hE0 (s : ℝ) (hs : 0 ≤ s) : 0 ≤ E s ∧ E s ≤ 1 := by
    have hd := hF.1.1 s hs
    obtain ⟨_,h2⟩ := bounded_times hd hcm (ae_of_all _ hca)
    exact ⟨integral_nonneg_of_ae (hd.nonneg.mono fun v hv => mul_nonneg (close_range ρ v).1 hv),
      (le_abs_self _).trans h2⟩
  have hstepE (s u : ℝ) (hs : 0 ≤ s) (hsu : s ≤ u) : |E u - E s| ≤ Q*(u-s) := by
    obtain ⟨_,h2⟩ := master_step hF.1 hcm ⟨1,hca⟩ hs hsu
    change E u - E s = _ at h2
    rw [h2]
    have h3 := intervalIntegral.norm_integral_le_of_norm_le_const (a:=s) (b:=u) (C:=Q)
      (f:=fun r => ∫ v, L v * F r v ∂πN n) (fun r hr => by
        rw [uIoc_of_le hsu] at hr
        have := (bounded_times (hF.1.1 r (hs.trans hr.1.le)) hLm hLb).2
        rwa [mul_one] at this)
    rwa [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hsu)] at h3
  -- the drift at a time after T₁
  have hdrift (r : ℝ) (hr : T₁ ≤ r) : (∫ v, L v * F r v ∂πN n) ≤ c*(2*(ε/3)) - c*E r := by
    have hr0 : 0 ≤ r := hT₁.le.trans hr
    have hd := hF.1.1 r hr0
    have hfi := density_integrable hd
    have i1 := (bounded_times hd hLm hLb).1
    have i2 := (bounded_times hd hcm (ae_of_all _ hca)).1
    have i3 : Integrable (fun v => fourth v * F r v) (πN n) := by
      have : (fun v : Gas n => fourth v * F r v) = fun v => ‖v 0‖^4 * F r v +
          (Count n)⁻¹*∑ j, ‖v j‖^4 * F r v := by
        funext v; unfold fourth; rw [add_mul,mul_assoc,Finset.sum_mul]
      rw [this]
      exact (fourth_int hd 0).add ((integrable_finsetSum _ fun j _ => fourth_int hd j).const_mul _)
    have e3 : (∫ v, fourth v * F r v ∂πN n) ≤ 2*C := by
      have : (fun v : Gas n => fourth v * F r v) = fun v => ‖v 0‖^4 * F r v +
          (Count n)⁻¹*∑ j, ‖v j‖^4 * F r v := by
        funext v; unfold fourth; rw [add_mul,mul_assoc,Finset.sum_mul]
      rw [this,integral_add (fourth_int hd 0) ((integrable_finsetSum _ fun j _ =>
        fourth_int hd j).const_mul _),integral_const_mul,integral_finsetSum _ fun j _ => fourth_int hd j]
      have a1 := h4 n F hF hB r hr
      have a2 : (∑ j : Idx n, ∫ v, ‖v j‖^4 * F r v ∂πN n) ≤ Count n*C := by
        refine (Finset.sum_le_sum fun j _ => a1 j).trans_eq ?_
        rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      have a3 : (Count n)⁻¹*(∑ j : Idx n, ∫ v, ‖v j‖^4 * F r v ∂πN n) ≤ C := by
        rw [inv_mul_eq_div,div_le_iff₀ (by linarith)]; linarith
      linarith [a1 0]
    have i4 : Integrable (fun v => 4*A*ρ^γ*F r v - c*(close ρ v * F r v) +
        c*(8/R^2)*(fourth v * F r v)) (πN n) :=
      ((hfi.const_mul _).sub (i2.const_mul c)).add (i3.const_mul _)
    refine (integral_mono_ae i1 i4 ?_).trans ?_
    · filter_upwards [gas_shell n,hd.nonneg] with v hv hv0
      have := mul_le_mul_of_nonneg_right (close_drift h hγ hg hA0.le hA hb.1 hl hρ hρ1 hR hv.1 hv.2) hv0
      refine this.trans_eq ?_
      change (4*A*ρ^γ - c*close ρ v + c*(8*fourth v/R^2))*F r v = _
      ring
    · have i5 : Integrable (fun v => 4*A*ρ^γ*F r v - c*(close ρ v * F r v)) (πN n) :=
        (hfi.const_mul _).sub (i2.const_mul c)
      rw [integral_add i5 (i3.const_mul _),
        integral_sub (hfi.const_mul _) (i2.const_mul c),integral_const_mul,integral_const_mul,
        integral_const_mul,hd.mass,mul_one]
      have a1 := mul_le_mul_of_nonneg_left e3 (show 0 ≤ c*(8/R^2) by positivity)
      have a2 := mul_le_mul_of_nonneg_left hR2 hc.le
      have a3 : c*(8/R^2)*(2*C) = c*(16*C/R^2) := by ring
      change _ - c*E r + _ ≤ _
      linarith
  have key := relax_steps (E:=E) (t₀:=T₁) (T:=t) (K:=2*(ε/3)) (c:=c) (R:=c*Q) (M:=1+ε) hc.le
    (by have : 0 < S := by positivity
        linarith) (fun s hs _ => by
      obtain ⟨h1,h2⟩ := hE0 s (hT₁.le.trans hs)
      rw [abs_le]; constructor <;> linarith) (fun s u hs hsu _ => by
      have hs0 := hT₁.le.trans hs
      obtain ⟨hii,h2⟩ := master_step hF.1 hcm ⟨1,hca⟩ hs0 hsu
      change E u - E s = _ at h2
      have h3 := intervalIntegral.integral_mono_on hsu hii intervalIntegrable_const
        (g:=fun _ => c*(2*(ε/3)) - c*E s + c*(Q*(u-s))) fun r hr => by
          refine (hdrift r (hs.trans hr.1)).trans ?_
          have a1 := hstepE s r hs0 hr.1
          have a2 := (abs_le.mp a1).1
          have a3 : Q*(r-s) ≤ Q*(u-s) := mul_le_mul_of_nonneg_left (by linarith [hr.2]) hQ
          have a4 := mul_le_mul_of_nonneg_left (show E s - Q*(u-s) ≤ E r by linarith) hc.le
          linarith
      rw [intervalIntegral.integral_const,smul_eq_mul] at h3
      change (∫ r in s..u, ∫ v, gasGenerator γ b (close ρ) v * F r v ∂πN n) ≤ _ at h3
      rw [← h2] at h3
      linarith)
  change E t ≤ ε
  have h5 : exp (-c*(t-T₁)) ≤ ε/3 := by
    have a1 : c*S = 3/ε := by unfold S; field_simp
    have a2 : 3/ε ≤ c*(t-T₁) := by
      rw [← a1]; exact mul_le_mul_of_nonneg_left (by linarith) hc.le
    have a3 : 3/ε ≤ exp (c*(t-T₁)) := by linarith [add_one_le_exp (c*(t-T₁))]
    have a4 : exp (-c*(t-T₁)) = (exp (c*(t-T₁)))⁻¹ := by rw [← exp_neg]; congr 1; ring
    rw [a4]
    calc _ ≤ (3/ε)⁻¹ := inv_anti₀ (by positivity) a3
      _ = _ := by rw [inv_div]
  obtain ⟨h6,h7⟩ := hE0 T₁ hT₁.le
  have h8 : exp (-c*(t-T₁))*(E T₁-2*(ε/3)) ≤ ε/3 := by
    have a1 := mul_le_mul_of_nonneg_left (show E T₁-2*(ε/3) ≤ 1 by linarith) (exp_pos (-c*(t-T₁))).le
    linarith
  linarith

end KacRelaxation.Near
