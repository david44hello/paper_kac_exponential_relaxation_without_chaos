-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.CreateShort
public import KacRelaxation.Proofs.PeelTail

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation.Create

variable {n m : ℕ} {s a B Θ t x c : ℝ} {γ : ℝ} {b : Kernel} {K τ₀ : ℝ → ℝ} {F : ℝ → Gas n → ℝ}

lemma coordinate_mean {f : Gas n → ℝ} (hf : Density (πN n) f) (hs : Symmetric (πN n) f)
    {g : V → ℝ} (hg : Measurable g) (i : Idx n) :
    (∫ v, g (v i) * f v ∂πN n) = ∫ v, g (v 0) * f v ∂πN n := by
  let e : Equiv.Perm (Idx n) := Equiv.swap 0 i
  have hm : Measurable (fun v : Gas n => g (v 0) * f v) :=
    (hg.comp (measurable_pi_apply 0)).mul hf.meas
  rw [← Peel.perm_int hm e]
  refine integral_congr_ae ((hs e).mono fun v hv => ?_)
  simp only [hv,Function.comp_apply]
  simp [e]

lemma weight_meas (s τ : ℝ) : Measurable (fun w : V => wt s τ (‖w‖^2)) := by unfold wt; fun_prop

lemma weight_shell (hs1 : s ≤ 1) {τ : ℝ} (hτ : 0 ≤ τ) (n : ℕ) (i : Idx n) :
    ∀ᵐ v ∂πN n, |wt s τ (‖v i‖^2)| ≤ exp (1+τ*(3*Count n)) := by
  filter_upwards [gas_shell n] with v hv
  have h : ‖v i‖^2 ≤ 3*Count n := by
    rw [← hv.1]
    exact Finset.single_le_sum (f:=fun j => ‖v j‖^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ _)
  have h' : (1+τ*‖v i‖^2)^s ≤ 1+τ*(3*Count n) :=
    (rpow_le_rpow_of_exponent_le (by linarith [mul_nonneg hτ (sq_nonneg ‖v i‖)]) hs1).trans
      (by rw [rpow_one]; linarith [mul_le_mul_of_nonneg_left h hτ])
  rw [abs_of_pos (wt_pos ..),wt]
  exact exp_le_exp.mpr h'

/-- The groups with a single particle give the exponential moment. -/
lemma moving_lower (hm : 1 ≤ m) {v : Gas n} (hv : energy v = 3 * Count n) (hBt : B*t ≤ 1) :
    (6*Count n)⁻¹ * ∑ i, wt s (lam s a t) (‖v i‖^2) ≤ movingTest m s a B t v := by
  have hN : 0 < Count n := by unfold Count; positivity
  have hz : 1/6 ≤ exp (-B*t)/2 := by
    have h1 : exp (-1:ℝ) ≤ exp (-B*t) := exp_le_exp.mpr (by linarith)
    have h2 : (1:ℝ)/3 ≤ exp (-1:ℝ) := by
      rw [exp_neg,one_div]
      exact inv_anti₀ (exp_pos _) (by linarith [exp_one_lt_d9])
    linarith
  rw [moving_eq m s a B t hv,level]
  let z := exp (-B*t)/2
  have hz0 : 0 ≤ z := le_trans (by norm_num) hz
  let e : Idx n ↪ Finset (Idx n) := ⟨fun i => {i},Finset.singleton_injective⟩
  have hsub := Finset.sum_le_sum_of_subset_of_nonneg
    (f:=fun D : Finset (Idx n) => coef m (Count n) z D.card * wt s (lam s a t) (Peel.load D v))
    (Finset.subset_univ (Finset.univ.map e))
    (fun D _ _ => mul_nonneg (coef_nonneg hN.le hz0 _) (wt_pos ..).le)
  refine le_trans ?_ hsub
  rw [Finset.sum_map,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hl : Peel.load (e i) v = ‖v i‖^2 := Finset.sum_singleton _ _
  have hc : coef m (Count n) z (e i).card = z/Count n := by
    have : (e i).card = 1 := Finset.card_singleton _
    rw [this,coef,ite_eq_left ⟨le_rfl,hm⟩]
    simp
  rw [hl,hc]
  refine mul_le_mul_of_nonneg_right ?_ (wt_pos ..).le
  rw [mul_inv,← one_div,div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right hz (inv_nonneg.mpr hN.le)

/-- Bound on a short interval of times. The initial density is only used through its mass. -/
theorem short_time (hγ : 0 < γ) (hg : γ ≤ 1) (hc : 0 < c) (hK : ∀ ε, 0 < ε → 0 ≤ K ε)
    (hτ : ∀ ε, 0 < ε → 0 < τ₀ ε) :
    ∃ a T C : ℝ, 0 < a ∧ 0 < T ∧ 0 < C ∧ T ≤ 1 ∧ a ≤ 1/100 ∧
      ∀ b, Cutoff b → Povzner γ b c K τ₀ → ∀ (n : ℕ) (F : ℝ → Gas n → ℝ),
      Master (πN n) (gasGenerator γ b) F → (∀ t, 0 ≤ t → Symmetric (πN n) (F t)) →
      ∀ t, 0 ≤ t → t ≤ T → (∫ v, wt (γ/2) (lam (γ/2) a t) (‖v 0‖^2) * F t v ∂πN n) ≤ C := by
  let ε := c/80
  have hε : 0 < ε := by unfold ε; positivity
  let k := K ε
  have hk : 0 ≤ k := hK ε hε
  let a := min (τ₀ ε) (min (c/4) (1/100))
  have ha : 0 < a := lt_min (hτ ε hε) (lt_min (by positivity) (by norm_num))
  have ha₁ : a ≤ τ₀ ε := min_le_left _ _
  have ha₂ : a ≤ c/4 := (min_le_right _ _).trans (min_le_left _ _)
  have ha₃ : a ≤ 1/100 := (min_le_right _ _).trans (min_le_right _ _)
  let B := 16*k+a+1
  have hB1 : 1 ≤ B := by unfold B; linarith
  have hB : 0 < B := by linarith
  let C₁ := 12*k + 2*ε*k*(6000000*exp 1*exp 1)
  have hC₁ : 0 ≤ C₁ := by unfold C₁; positivity
  have hs₀ : 0 < γ/2 := by linarith
  have hs₂ : γ/2 ≤ 1/2 := by linarith
  have hs1 : γ/2 ≤ 1 := by linarith
  refine ⟨a,1/B,6*(6+C₁)+exp 2,ha,by positivity,by positivity,
    (div_le_one hB).mpr hB1,ha₃,?_⟩
  intro b hb hp n F hF hsym t ht htT
  have hBt : B*t ≤ 1 := by rw [le_div_iff₀ hB] at htT; linarith
  have ht1 : t ≤ 1 := htT.trans ((div_le_one hB).mpr hB1)
  let τ := lam (γ/2) a t
  have hat : 0 ≤ τ := lam_nonneg ha.le ht
  have hat1 : τ ≤ 1/100 := (lam_le hs₀ hs1 ha.le (by linarith) ht ht1).trans ha₃
  have hd := hF.1 t ht
  let _ := gas_probability n
  rcases Nat.lt_or_ge n 2 with hn | hn
  · have hN : Count n ≤ 3 := by unfold Count; exact_mod_cast (show n+2 ≤ 3 by omega)
    have hN0 : 0 ≤ Count n := by unfold Count; positivity
    have h := (bounded_times hd ((weight_meas (γ/2) τ).comp (measurable_pi_apply 0))
      (weight_shell hs1 hat n 0)).2
    refine (le_abs_self _).trans (h.trans ?_)
    have : exp (1+τ*(3*Count n)) ≤ exp 2 := exp_le_exp.mpr (by
      have : τ*(3*Count n) ≤ (1/100)*(3*3) :=
        mul_le_mul hat1 (by linarith) (by linarith) (by norm_num)
      linarith)
    linarith
  let m := (n+2)/4
  have hm1 : 1 ≤ m := by unfold m; omega
  let N := Count n
  have hN : 0 < N := by unfold N Count; positivity
  let Θ := reach (γ/2) B (3*N) N
  have hΘ : 0 ≤ Θ := by unfold Θ reach; positivity
  let S := ∑ D : Finset (Idx n), coef m N (1/2) D.card
  have hS2 : S ≤ 2 := start_total m n
  have hw (D : Finset (Idx n)) : 0 ≤ coef m N (1/2) D.card := coef_nonneg hN.le (by norm_num) _
  have hS : 0 ≤ S := Finset.sum_nonneg fun D _ => hw D
  let φ := movingTest (n:=n) m (γ/2) a B
  let R := S*(Θ*exp (2*Θ)) + S*((Θ+Θ^2)*exp (2*Θ))
  have hR : 0 ≤ R := by unfold R; positivity
  have hon (t : ℝ) {v : Gas n} (hv : energy v = 3 * Count n) : φ t v =
      ∑ D : Finset (Idx n), coef m N (1/2) D.card *
        exp (height (γ/2) a B (Peel.load D v) D.card t) :=
    ite_eq_left hv
  have hoff (t : ℝ) {v : Gas n} (hv : ¬energy v = 3 * Count n) : φ t v = 0 := ite_eq_right hv
  have hstep₀ (r u : ℝ) (hr : 0 ≤ r) (hru : r ≤ u) (hu : u ≤ t) {v : Gas n}
      (hv : energy v = 3 * Count n) (D : Finset (Idx n)) := by
    have hcard : (D.card : ℝ) ≤ N := by
      unfold N Count
      exact_mod_cast (Finset.card_le_univ D).trans_eq (Fintype.card_fin _)
    have hb₀ := fun (r u : ℝ) (hr : 0 ≤ r) (hru : r ≤ u) (hu : u ≤ 1) =>
      height_step hs₀ hs₂ ha.le (by linarith) hB.le (Peel.load_nonneg D v)
        ((Peel.load_le D v).trans_eq hv) (Nat.cast_nonneg D.card) hcard hr hru hu
    have hu1 := hu.trans ht1
    exact exp_step (hb₀ 0 r le_rfl hr (hru.trans hu1)).1 (hb₀ r u hr hru hu1).1 (sub_nonneg.mpr hru)
      (by linarith) (hb₀ r u hr hru hu1).2.1 (hb₀ r u hr hru hu1).2.2
  have hmain := moving_test (φ:=φ) (M:=S*exp Θ) (R:=R) (C:=C₁) (T:=t) hb hγ.le hF ht
    (by positivity) hR (fun u => moving_meas m _ a B u) ?_ ?_ ?_
  · have h0 : (∫ v, φ 0 v * F 0 v ∂πN n) ≤ 6 := by
      have hb0 : ∀ᵐ v ∂πN n, |φ 0 v| ≤ 6 := by
        filter_upwards [gas_shell n] with v hv
        have hh (E k : ℝ) : height (γ/2) a B E k 0 = 1 := by
          unfold height lam
          rw [mul_zero,mul_zero,zero_rpow (one_div_pos.mpr hs₀).ne',zero_mul,add_zero,one_rpow,
            sub_zero]
        rw [hon 0 hv.1]
        simp only [hh]
        rw [← Finset.sum_mul]
        change |S*exp 1| ≤ 6
        rw [abs_of_nonneg (by positivity)]
        have := mul_le_mul hS2 (by linarith [exp_one_lt_d9] : exp 1 ≤ 3) (exp_pos 1).le zero_le_two
        linarith
      exact (le_abs_self _).trans
        (bounded_times (hF.1 0 le_rfl) (moving_meas m _ a B 0) hb0).2
    have hi (i : Idx n) : Integrable (fun v => wt (γ/2) τ (‖v i‖^2) * F t v) (πN n) :=
      (bounded_times hd
      ((weight_meas (γ/2) τ).comp (measurable_pi_apply i)) (weight_shell hs1 hat n i)).1
    have hφi := (bounded_times (M:=S*exp Θ) hd (moving_meas m (γ/2) a B t) (by
      filter_upwards [gas_shell n] with v hv
      change |φ t v| ≤ _
      rw [hon t hv.1,abs_of_nonneg (Finset.sum_nonneg fun D _ => mul_nonneg (hw D) (exp_pos _).le),
        Finset.sum_mul]
      exact Finset.sum_le_sum fun D _ => mul_le_mul_of_nonneg_left
        (hstep₀ 0 t le_rfl ht le_rfl hv.1 D).2.2 (hw D))).1
    have hlow : (6*N)⁻¹ * ∑ i, (∫ v, wt (γ/2) τ (‖v i‖^2) * F t v ∂πN n) ≤
        ∫ v, φ t v * F t v ∂πN n := by
      rw [← integral_finsetSum _ (fun i _ => hi i),← integral_const_mul]
      refine integral_mono_ae ((integrable_finsetSum _ (fun i _ => hi i)).const_mul _) hφi ?_
      filter_upwards [gas_shell n,hd.nonneg] with v hv hv'
      have := mul_le_mul_of_nonneg_right (moving_lower (s:=γ/2) (a:=a) hm1 hv.1 hBt) hv'
      rw [mul_assoc,Finset.sum_mul] at this
      exact this
    simp only [coordinate_mean hd (hsym t ht) (weight_meas (γ/2) τ),Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hlow
    have he : (6*N)⁻¹ * (((n+2 : ℕ):ℝ) * ∫ v, wt (γ/2) τ (‖v 0‖^2) * F t v ∂πN n) =
        (∫ v, wt (γ/2) τ (‖v 0‖^2) * F t v ∂πN n)/6 := by
      change (6*N)⁻¹ * (N * _) = _
      field_simp
    rw [he] at hlow
    have h3 : C₁*t ≤ C₁ := mul_le_of_le_one_right hC₁ ht1
    change (∫ v, wt (γ/2) τ (‖v 0‖^2) * F t v ∂πN n) ≤ _
    linarith [exp_pos (2:ℝ)]
  · intro u hu hut v
    by_cases hv : energy v = 3 * Count n
    · rw [hon u hv,abs_of_nonneg (Finset.sum_nonneg fun D _ => mul_nonneg (hw D) (exp_pos _).le),
        Finset.sum_mul]
      exact Finset.sum_le_sum fun D _ => mul_le_mul_of_nonneg_left
        (hstep₀ 0 u le_rfl hu hut hv D).2.2 (hw D)
    · rw [hoff u hv,abs_zero]; positivity
  · intro r u hr hru hut v
    have hd : 0 ≤ u-r := by linarith
    by_cases hv : energy v = 3 * Count n
    · rw [hon u hv,hon r hv,← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ D : Finset (Idx n), coef m N (1/2) D.card * (Θ*exp (2*Θ)*(u-r)) := by
          refine Finset.sum_le_sum fun D _ => ?_
          rw [← mul_sub,abs_mul,abs_of_nonneg (hw D)]
          exact mul_le_mul_of_nonneg_left (hstep₀ r u hr hru hut hv D).2.1 (hw D)
        _ = S*(Θ*exp (2*Θ))*(u-r) := by rw [← Finset.sum_mul]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hd
    · rw [hoff u hv,hoff r hv,sub_zero,abs_zero]; positivity
  · intro r u hr hru hut v hv
    have hd : 0 ≤ u-r := by linarith
    have hr1 : B*r ≤ 1 := (mul_le_mul_of_nonneg_left (hru.trans hut) hB.le).trans hBt
    have hdrift := moving_drift (c:=c) hb hγ hg hε.le hk ha.le ha₃
      (by unfold ε; linarith) (by unfold B; linarith) hB hn ha₁
      (fun τ h1 h2 => hp ε hε τ h1 h2) hr hr1 (hru.trans (hut.trans ht1)) hv
    change gasGenerator γ b (φ r) v + _ ≤ C₁ at hdrift
    have h2 : φ u v ≤ φ r v + (u-r)*(∑ D : Finset (Idx n), coef m N (1/2) D.card *
        (rise (γ/2) a B (Peel.load D v) D.card r *
          exp (height (γ/2) a B (Peel.load D v) D.card r))) + S*((Θ+Θ^2)*exp (2*Θ))*(u-r)^2 := by
      rw [hon u hv,hon r hv,Finset.mul_sum,Finset.sum_mul,Finset.sum_mul,
        ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun D _ => ?_
      have := mul_le_mul_of_nonneg_left (hstep₀ r u hr hru hut hv D).1 (hw D)
      refine this.trans_eq (by ring)
    have h3 := mul_le_mul_of_nonneg_left (le_sub_iff_add_le'.mpr hdrift) hd
    have h4 : S*((Θ+Θ^2)*exp (2*Θ))*(u-r)^2 ≤ R*(u-r)^2 :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (sq_nonneg _)
    linarith only [h2,h3,h4]

end KacRelaxation.Create
