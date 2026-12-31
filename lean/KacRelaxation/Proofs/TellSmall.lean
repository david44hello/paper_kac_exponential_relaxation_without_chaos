-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.TellLimit
public import KacRelaxation.Proofs.TellLaw

@[expose] public section
noncomputable section
open Real Set MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KacRelaxation.Tell

open Fast
variable {n : ℕ} {a l σ : ℝ} {S T : Finset (Idx n)}

/-- A large random set is very improbable for each state and each small told set. -/
lemma large_set (ha : 0 ≤ a) (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hal : a*l ≤ σ) (S T : Finset (Idx n)) (x : Gas n) :
    coin σ S*choose a l σ S T x ≤ σ^(S \ T).card*told a T x := by
  classical
  let e := fun i => if i ∈ T then chance a (x i) else exp (-a*‖x i‖^2)
  let g := fun i => if i ∈ S then σ*factor a l σ S T x i else (1-σ)*factor a l σ S T x i
  let q := fun i => if i ∈ S \ T then σ else 1
  have h1 : coin σ S*choose a l σ S T x = ∏ i, g i := by
    unfold coin choose
    rw [← Finset.prod_mul_prod_compl S g,← Finset.prod_mul_prod_compl S (fun i => factor a l σ S T x i)]
    have e1 : (∏ i ∈ S, g i) = σ^S.card*∏ i ∈ S, factor a l σ S T x i := by
      rw [← Finset.prod_const,← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i hi => by unfold g; rw [ite_eq_left hi]
    have e2 : (∏ i ∈ Sᶜ, g i) = (1-σ)^Sᶜ.card*∏ i ∈ Sᶜ, factor a l σ S T x i := by
      rw [← Finset.prod_const,← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i hi => by unfold g; rw [ite_eq_right (Finset.mem_compl.mp hi)]
    rw [e1,e2]; ring
  have h2 : σ^(S \ T).card*told a T x = ∏ i, q i*e i := by
    rw [Finset.prod_mul_distrib]
    congr 1
    · unfold q
      rw [Finset.prod_ite_mem,Finset.univ_inter,Finset.prod_const]
    · unfold told
      rw [← Finset.prod_mul_prod_compl T e]
      congr 1
      · exact Finset.prod_congr rfl fun i hi => by unfold e; rw [ite_eq_left hi]
      · exact Finset.prod_congr rfl fun i hi => by unfold e; rw [ite_eq_right (Finset.mem_compl.mp hi)]
  rw [h1,h2]
  refine Finset.prod_le_prod₀ (fun i _ => ?_) fun i _ => ?_
  · have := factor_nonneg (S:=S) (T:=T) ha hσ hal x i
    unfold g; split
    · positivity
    · exact mul_nonneg (by linarith) this
  have h0 := chance_nonneg ha (x i)
  have h3 := chance_le_one a (x i)
  have he : exp (-a*‖x i‖^2) = 1 - chance a (x i) := by unfold chance; ring
  unfold g q e factor
  rw [he]
  by_cases hf : l < ‖x i‖^2
  · by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> simp only [hf,hS,hT,Finset.mem_sdiff,ite_true,ite_false,
      true_and,and_false,not_true_eq_false,not_false_eq_true,false_and,one_mul] <;> nlinarith
  · have h4 : chance a (x i) ≤ σ := (chance_upper a (x i)).trans
      ((mul_le_mul_of_nonneg_left (not_lt.mp hf) ha).trans hal)
    have h5 : σ*(chance a (x i)/σ) = chance a (x i) := by field_simp
    by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> simp only [hf,hS,hT,Finset.mem_sdiff,ite_true,ite_false,
      true_and,and_false,not_true_eq_false,not_false_eq_true,false_and,one_mul,mul_sub,h5,mul_one,mul_zero] <;> nlinarith

/-- For small told sets at most one half of the weight is lost with the large random sets. -/
theorem half_told (ha : 0 ≤ a) (hσ : 0 < σ) (hσ1 : σ ≤ (1/2)^16) (hal : a*l ≤ σ)
    (hT : 16*T.card ≤ n+2) (x : Gas n) : told a T x - smallTold a l σ T x ≤ told a T x/2 := by
  classical
  have hσ2 : σ ≤ 1 := hσ1.trans (by norm_num)
  have ht := told_nonneg ha T x
  rw [← coin_choose (a:=a) (l:=l) hσ T x]
  unfold smallTold
  rw [← Finset.sum_sub_distrib]
  have h1 (S : Finset (Idx n)) : coin σ S*choose a l σ S T x -
      (if S.card ≤ (n+2)/4 then coin σ S*choose a l σ S T x else 0) ≤
        (1/2)^(3*(n+2))*told a T x := by
    by_cases hS : S.card ≤ (n+2)/4
    · rw [ite_eq_left hS,sub_self]; positivity
    · rw [ite_eq_right hS,sub_zero]
      refine (large_set ha hσ hσ2 hal S T x).trans (mul_le_mul_of_nonneg_right ?_ ht)
      have hc : 3*(n+2) ≤ 16*(S \ T).card := by
        have := Finset.le_card_sdiff T S
        omega
      calc σ^(S \ T).card ≤ ((1/2)^16)^(S \ T).card := pow_le_pow_left₀ hσ.le hσ1 _
        _ = (1/2)^(16*(S \ T).card) := (pow_mul _ _ _).symm
        _ ≤ _ := pow_le_pow_of_le_one (by norm_num) (by norm_num) hc
  refine (Finset.sum_le_sum fun S _ => h1 S).trans ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_finset,Fintype.card_fin,nsmul_eq_mul,coin_choose hσ]
  have h2 : ((2^(n+2):ℕ):ℝ)*(1/2)^(3*(n+2)) ≤ 1/2 := by
    push_cast
    have e : (2:ℝ)^(n+2)*(1/2)^(3*(n+2)) = (1/2)^(2*(n+2)) := by
      have e0 : ((1:ℝ)/2)^(3*(n+2)) = (1/2)^(n+2)*(1/2)^(2*(n+2)) := by
        rw [← pow_add]; congr 1; ring
      rw [e0,← mul_assoc,← mul_pow]; norm_num
    rw [e]
    calc ((1:ℝ)/2)^(2*(n+2)) ≤ (1/2)^1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = 1/2 := pow_one _
  have := mul_le_mul_of_nonneg_right h2 ht
  linarith

/-- Exponential moment of the quadratic error in the ratio of the two laws. -/
theorem error_moment (h : NormalTilt) : ∃ lam C : ℝ, 0 < lam ∧ 0 < C ∧ ∀ (n : ℕ) (a : ℝ), 0 ≤ a → a ≤ 1 →
    (∑ T : Finset (Idx n), ∫⁻ x in {x | good T x}, ENNReal.ofReal (told a T x*exp (lam*
      ((surplus a (Peel.readout T x)^2 + ‖∑ i, Peel.readout T x i‖^2)/Count n))) ∂free n) ≤ ENNReal.ofReal C := by
  obtain ⟨lam,C,hlam,hC,hmain⟩ := told_square h
  refine ⟨lam/4,4*C,by positivity,by positivity,fun n a ha ha1 => ?_⟩
  have hN : 0 < Count n := by unfold Count; positivity
  let t := 1+2*a
  have ht1 : 1 ≤ t := by unfold t; linarith
  have ht0 : 0 < t := by linarith
  have h3t : 0 < 3/t ∧ 3/t ≤ 3 := ⟨by positivity,by rw [div_le_iff₀ ht0]; linarith⟩
  obtain ⟨p1,p2,p3,p4⟩ := h a (by linarith)
  obtain ⟨_,z2,_,z4⟩ := h 0 (by norm_num)
  simp only [neg_zero,zero_mul,exp_zero,one_mul,mul_zero,add_zero,one_rpow,div_one,mul_one] at z2 z4
  -- the energy
  let w₀ := fun v : V => ‖v‖^2-3/t
  have hw₀b (v : V) : |w₀ v| ≤ ‖v‖^2+3 := abs_le.mpr ⟨by unfold w₀; linarith [sq_nonneg ‖v‖,h3t.2],
    by unfold w₀; linarith [h3t.1]⟩
  have hq₀ : (∫ v, chance a v*w₀ v ∂normal) = 3*(1-1/t) := by
    have i1 : Integrable (fun v : V => ‖v‖^2-3/t) normal := z2.sub (integrable_const _)
    have i2 : Integrable (fun v : V => exp (-a*‖v‖^2)*‖v‖^2 - 3/t*exp (-a*‖v‖^2)) normal :=
      p2.sub (p1.const_mul _)
    have e : (fun v : V => chance a v*w₀ v) = fun v => (‖v‖^2-3/t) -
        (exp (-a*‖v‖^2)*‖v‖^2 - 3/t*exp (-a*‖v‖^2)) := by
      funext v; unfold chance w₀; ring
    rw [e,integral_sub i1 i2,integral_sub z2 (integrable_const _),integral_sub p2 (p1.const_mul _),
      integral_const_mul,p3,p4,z4]
    simp only [integral_const,probReal_univ,smul_eq_mul,one_mul]
    change 3 - 3/t - (3/t*t^(-(3/2):ℝ) - 3/t*t^(-(3/2):ℝ)) = _
    ring
  -- a component of the momentum
  let w := fun (c : Fin 3) (v : V) => v c
  have hwb (c : Fin 3) (v : V) : |w c v| ≤ ‖v‖^2+3 := by
    have h1 : |w c v| ≤ ‖v‖ := by rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le v c
    nlinarith [sq_nonneg (‖v‖-1),sq_nonneg ‖v‖]
  have hwm (c : Fin 3) : Measurable (w c) := by unfold w; fun_prop
  have hq (c : Fin 3) : (∫ v, chance a v*w c v ∂normal) = 0 := by
    have hneg : (∫ v, chance a v*w c v ∂normal) = ∫ v, chance a (-v)*w c (-v) ∂normal := by
      have hm := stdGaussian_map (LinearIsometryEquiv.neg ℝ (E:=V))
      have hmm : Measurable (fun v : V => chance a v*w c v) := (chance_meas a).mul (hwm c)
      conv_lhs => rw [show normal = normal.map (LinearIsometryEquiv.neg ℝ (E:=V)) from hm.symm]
      rw [integral_map (by fun_prop) hmm.aestronglyMeasurable]
      rfl
    have h2 : (∫ v, chance a (-v)*w c (-v) ∂normal) = -∫ v, chance a v*w c v ∂normal := by
      rw [← integral_neg]
      refine integral_congr_ae (ae_of_all _ fun v => ?_)
      dsimp only
      have h3 : chance a (-v) = chance a v := by unfold chance; rw [norm_neg]
      have h4 : w c (-v) = -w c v := rfl
      rw [h3,h4]; ring
    linarith
  let Gd := fun T : Finset (Idx n) => {x : Gas n | good T x}
  have hGm (T : Finset (Idx n)) : MeasurableSet (Gd T) := good_meas T
  -- bounds on the good set
  have hmom (T : Finset (Idx n)) (x : Gas n) (hx : x ∈ Gd T) : ‖∑ i ∈ T, x i‖ ≤ Count n := by
    obtain ⟨h1,h2⟩ := hx
    have h3 := Peel.momentum_bound (Peel.readout T x)
    rw [Peel.observed_readout] at h3
    have h4 : (∑ i, Peel.readout T x i) = ∑ i ∈ T, x i := by
      rw [Finset.univ_eq_attach]; exact Finset.sum_attach T (fun i => x i)
    rw [h4] at h3
    have h5 : 16*(T.card:ℝ) ≤ Count n := by unfold Count; exact_mod_cast h1
    have h6 := mul_le_mul (show (T.card:ℝ) ≤ Count n by linarith [Nat.cast_nonneg (α:=ℝ) T.card]) h2
      (Peel.load_nonneg T x) hN.le
    exact abs_le_of_sq_le_sq' (by nlinarith) hN.le |>.2
  have b0 := hmain n a ha w₀ (by unfold w₀; fun_prop) hw₀b _ hq₀ Gd hGm fun T x hx => by
    obtain ⟨h1,h2⟩ := hx
    have h5 : 16*(T.card:ℝ) ≤ Count n := by unfold Count; exact_mod_cast h1
    have h6 : (∑ i ∈ T, w₀ (x i)) = Peel.load T x - T.card*(3/t) := by
      unfold w₀ Peel.load; rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul]
    rw [h6]
    have h7 := Peel.load_nonneg T x
    have h8 : 0 ≤ (T.card:ℝ) := Nat.cast_nonneg _
    have h9 : 0 ≤ 1/t ∧ 1/t ≤ 1 := ⟨by positivity,by rw [div_le_iff₀ ht0]; linarith⟩
    have h10 : 0 ≤ (T.card:ℝ)*(3/t) ∧ (T.card:ℝ)*(3/t) ≤ T.card*3 :=
      ⟨mul_nonneg h8 h3t.1.le,mul_le_mul_of_nonneg_left h3t.2 h8⟩
    have h11 : 0 ≤ 3*(1-1/t)*Count n ∧ 3*(1-1/t)*Count n ≤ 3*Count n :=
      ⟨mul_nonneg (by linarith) hN.le,mul_le_mul_of_nonneg_right (by linarith) hN.le⟩
    exact abs_le.mpr ⟨by linarith [h10.2,h11.2],by linarith [h10.1,h11.1]⟩
  have bc (c : Fin 3) := hmain n a ha (w c) (hwm c) (hwb c) 0 (hq c) Gd hGm fun T x hx => by
    rw [zero_mul,sub_zero]
    have h1 : (∑ i ∈ T, w c (x i)) = (∑ i ∈ T, x i) c := by
      unfold w; simp
    rw [h1]
    have h2 : |(∑ i ∈ T, x i) c| ≤ ‖∑ i ∈ T, x i‖ := by
      rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le _ c
    linarith [hmom T x hx]
  -- four terms
  have four (A₀ A₁ A₂ A₃ : ℝ) (h0 : 0 ≤ A₀) (h1 : 0 ≤ A₁) (h2 : 0 ≤ A₂) (h3 : 0 ≤ A₃) :
      exp ((A₀+A₁+A₂+A₃)/4) ≤ exp A₀+exp A₁+exp A₂+exp A₃ := by
    let M := max (max A₀ A₁) (max A₂ A₃)
    have hM : (A₀+A₁+A₂+A₃)/4 ≤ M := by
      have a0 : A₀ ≤ M := (le_max_left _ _).trans (le_max_left _ _)
      have a1 : A₁ ≤ M := (le_max_right _ _).trans (le_max_left _ _)
      have a2 : A₂ ≤ M := (le_max_left _ _).trans (le_max_right _ _)
      have a3 : A₃ ≤ M := (le_max_right _ _).trans (le_max_right _ _)
      linarith
    refine (exp_le_exp.mpr hM).trans ?_
    have := exp_pos A₀; have := exp_pos A₁; have := exp_pos A₂; have := exp_pos A₃
    unfold M
    rcases max_choice (max A₀ A₁) (max A₂ A₃) with h | h <;> rw [h]
    · rcases max_choice A₀ A₁ with h' | h' <;> rw [h'] <;> linarith
    · rcases max_choice A₂ A₃ with h' | h' <;> rw [h'] <;> linarith
  let Q₀ := fun (T : Finset (Idx n)) (x : Gas n) =>
    told a T x*exp (lam*((∑ i ∈ T, w₀ (x i)) - 3*(1-1/t)*Count n)^2/Count n)
  let Q := fun (c : Fin 3) (T : Finset (Idx n)) (x : Gas n) =>
    told a T x*exp (lam*((∑ i ∈ T, w c (x i)) - 0*Count n)^2/Count n)
  have hpt (T : Finset (Idx n)) (x : Gas n) : told a T x*exp (lam/4*
      ((surplus a (Peel.readout T x)^2 + ‖∑ i, Peel.readout T x i‖^2)/Count n)) ≤
        Q₀ T x + Q 0 T x + Q 1 T x + Q 2 T x := by
    have e1 : surplus a (Peel.readout T x) = (∑ i ∈ T, w₀ (x i)) - 3*(1-1/t)*Count n := by
      unfold surplus w₀
      rw [Peel.observed_readout,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul]
      unfold Peel.load t; ring
    have e2 : ‖∑ i, Peel.readout T x i‖^2 = (∑ i ∈ T, w 0 (x i))^2+(∑ i ∈ T, w 1 (x i))^2+
        (∑ i ∈ T, w 2 (x i))^2 := by
      have h4 : (∑ i, Peel.readout T x i) = ∑ i ∈ T, x i := by
        rw [Finset.univ_eq_attach]; exact Finset.sum_attach T (fun i => x i)
      rw [h4,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three]
      unfold w; simp
    have h5 := four (lam*((∑ i ∈ T, w₀ (x i)) - 3*(1-1/t)*Count n)^2/Count n)
      (lam*((∑ i ∈ T, w 0 (x i)) - 0*Count n)^2/Count n) (lam*((∑ i ∈ T, w 1 (x i)) - 0*Count n)^2/Count n)
      (lam*((∑ i ∈ T, w 2 (x i)) - 0*Count n)^2/Count n) (by positivity) (by positivity) (by positivity)
      (by positivity)
    have h6 := mul_le_mul_of_nonneg_left h5 (told_nonneg ha T x)
    refine le_trans (le_of_eq ?_) (h6.trans (le_of_eq (by unfold Q₀ Q; ring)))
    congr 2
    rw [e1,e2]; ring
  have m0 (T : Finset (Idx n)) : Measurable (Q₀ T) := by
    have := told_meas a T; unfold Q₀ w₀; fun_prop
  have mc (c : Fin 3) (T : Finset (Idx n)) : Measurable (Q c T) := by
    have := told_meas a T
    have h2 : Measurable (fun x : Gas n => ∑ i ∈ T, w c (x i)) :=
      Finset.measurable_fun_sum _ fun i _ => (hwm c).comp (measurable_pi_apply i)
    unfold Q; fun_prop
  have q0 (T : Finset (Idx n)) (x : Gas n) : 0 ≤ Q₀ T x := mul_nonneg (told_nonneg ha T x) (exp_pos _).le
  have qc (c : Fin 3) (T : Finset (Idx n)) (x : Gas n) : 0 ≤ Q c T x :=
    mul_nonneg (told_nonneg ha T x) (exp_pos _).le
  calc _ ≤ ∑ T, ((∫⁻ x in Gd T, ENNReal.ofReal (Q₀ T x) ∂free n) + (∫⁻ x in Gd T, ENNReal.ofReal (Q 0 T x) ∂free n) +
        (∫⁻ x in Gd T, ENNReal.ofReal (Q 1 T x) ∂free n) + ∫⁻ x in Gd T, ENNReal.ofReal (Q 2 T x) ∂free n) := by
        refine Finset.sum_le_sum fun T _ => ?_
        have n0 := (m0 T).ennreal_ofReal
        have n1 := (mc 0 T).ennreal_ofReal
        have n2 := (mc 1 T).ennreal_ofReal
        have n01 : Measurable (fun x => ENNReal.ofReal (Q₀ T x) + ENNReal.ofReal (Q 0 T x)) := n0.add n1
        have n012 : Measurable (fun x => ENNReal.ofReal (Q₀ T x) + ENNReal.ofReal (Q 0 T x) +
          ENNReal.ofReal (Q 1 T x)) := n01.add n2
        rw [← lintegral_add_left n0,← lintegral_add_left n01,← lintegral_add_left n012]
        refine lintegral_mono fun x => ?_
        rw [← ENNReal.ofReal_add (q0 T x) (qc 0 T x),
          ← ENNReal.ofReal_add (add_nonneg (q0 T x) (qc 0 T x)) (qc 1 T x),
          ← ENNReal.ofReal_add (add_nonneg (add_nonneg (q0 T x) (qc 0 T x)) (qc 1 T x)) (qc 2 T x)]
        exact ENNReal.ofReal_le_ofReal (hpt T x)
    _ ≤ ENNReal.ofReal C + ENNReal.ofReal C + ENNReal.ofReal C + ENNReal.ofReal C := by
        rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib]
        exact add_le_add (add_le_add (add_le_add b0 (bc 0)) (bc 1)) (bc 2)
    _ = _ := by
        rw [← ENNReal.ofReal_add hC.le hC.le,← ENNReal.ofReal_add (by positivity) hC.le,
          ← ENNReal.ofReal_add (by positivity) hC.le]
        congr 1; ring

end KacRelaxation.Tell
