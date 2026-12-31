-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.FastLocal

@[expose] public section
noncomputable section
open Real Set MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KacRelaxation.Fast

variable {n : ℕ} {l δ : ℝ} {K : ℝ≥0∞}

lemma mark_sum (y : Gas n) : (∑ i, mark (y i)) = (∑ i, y i,energy y) :=
  Prod.ext (by rw [Prod.fst_sum]; rfl) (by rw [Prod.snd_sum]; rfl)

lemma ref_near (y : Gas n) : ref n δ y =
    (free n (shell n δ))⁻¹ * (near δ (0,3*Count n)).indicator 1 (∑ i, mark (y i)) := by
  rw [mark_sum]
  unfold ref
  by_cases h : y ∈ shell n δ
  · have h' : (∑ i, y i,energy y) ∈ near δ ((0:V),3*Count n) := by
      change ‖∑ i, y i - 0‖ < δ ∧ _
      rw [sub_zero]; exact h
    rw [indicator_of_mem h,indicator_of_mem h',Pi.one_apply,mul_one]
  · have h' : (∑ i, y i,energy y) ∉ near δ ((0:V),3*Count n) := by
      change ¬(‖∑ i, y i - 0‖ < δ ∧ _)
      rw [sub_zero]; exact h
    rw [indicator_of_notMem h,indicator_of_notMem h',mul_zero]

/-- The slow particles that are not known. -/
def hidden (l : ℝ) (J : Finset (Idx n)) (x : Gas n) : Finset (Idx n) :=
  Jᶜ.filter fun i => ¬ l < ‖x i‖^2

lemma hide_ref (hl : 0 < l) (J : Finset (Idx n)) (x : Gas n)
    (h : Conc δ (pw (tag (slowLaw l)) (hidden l J x).card) K) :
    hide l J (ref n δ) x ≤ (free n (shell n δ))⁻¹ * K := by
  let _ := slow_probability hl
  let W := hidden l J x
  let r := (free n (shell n δ))⁻¹
  let A := near δ ((0:V),3*Count n)
  let φ : V × ℝ → ℝ≥0∞ := A.indicator 1
  have hφ : Measurable φ := measurable_one.indicator (near_meas δ _)
  let c := ∑ i ∈ Wᶜ, mark (x i)
  let f := fun y : Gas n => r*φ (c + ∑ i ∈ W, mark (y i))
  let μ := fun _ : Idx n => slowLaw l
  have hms : Measurable (fun y : Gas n => φ (c + ∑ i ∈ W, mark (y i))) :=
    hφ.comp ((Finset.measurable_fun_sum _ fun j _ =>
      mark_meas.comp (measurable_pi_apply j)).const_add c)
  have hf : Measurable f := measurable_const.mul hms
  have h1 : hide l J (ref n δ) x = avg μ Jᶜ f x := by
    refine lintegral_congr fun z => ?_
    change ref n δ _ = r*φ _
    rw [ref_near]
    congr 2
    rw [← Finset.sum_compl_add_sum W]
    congr 1
    · refine Finset.sum_congr rfl fun i hi => ?_
      congr 1
      change pick l (x i) _ = x i
      by_cases hx : l < ‖x i‖^2
      · exact pick_fast hx _
      rw [pick_slow hx]
      have hiJ : i ∉ Jᶜ := fun hJ => Finset.mem_compl.mp hi (Finset.mem_filter.mpr ⟨hJ,hx⟩)
      simp only [Function.updateFinset,hiJ,dite_false]
    · refine Finset.sum_congr rfl fun i hi => ?_
      congr 1
      exact pick_slow (Finset.mem_filter.mp hi).2 _
  have hsub : W ⊆ Jᶜ := Finset.filter_subset _ _
  rw [h1,← Finset.sdiff_union_of_subset hsub,← avg_merge hf Finset.sdiff_disjoint]
  refine avg_le _ (fun y => ?_) x
  have h2 : avg μ W f y = r*avg μ W (fun y => φ (c + ∑ i ∈ W, mark (y i))) y :=
    lintegral_const_mul _ (hms.comp measurable_updateFinset)
  rw [h2]
  refine mul_le_mul' le_rfl ?_
  rw [avg_sum (slowLaw l) hφ W c y]
  have hA : MeasurableSet (near δ (((0:V),3*Count n)-c)) := near_meas δ _
  refine le_trans (le_of_eq ?_) (h (((0:V),3*Count n)-c))
  rw [← lintegral_indicator_one hA]
  refine lintegral_congr fun s => ?_
  change A.indicator 1 (c+s) = _
  by_cases hs : c+s ∈ A
  · rw [indicator_of_mem hs,indicator_of_mem ((near_shift _ _ _).mp hs)]; rfl
  · rw [indicator_of_notMem hs,indicator_of_notMem fun h' => hs ((near_shift _ _ _).mpr h')]

/-- At least one quarter of the particles are slow and not known. -/
lemma hidden_card (hl : 48 ≤ l) (hn : 18 ≤ n) (J : Finset (Idx n)) (hJ : 2*J.card ≤ n+8)
    (x : Gas n) (hx : fastLoad l x ≤ 4*Count n) : Count n/4 ≤ (hidden l J x).card := by
  have hl0 : 0 < l := by linarith
  have hN : 20 ≤ Count n := by
    have : (18:ℝ) ≤ n := by exact_mod_cast hn
    unfold Count; push_cast; linarith
  let U := Finset.univ.filter fun i : Idx n => l < ‖x i‖^2
  have hU : (U.card : ℝ) ≤ Count n/12 := by
    have h1 : (∑ i ∈ U, ‖x i‖^2) ≤ 4*Count n := by
      refine le_trans (le_of_eq ?_) hx
      unfold fastLoad U
      rw [Finset.sum_filter]
    have h2 := few_above hl0 x U (fun i hi => (Finset.mem_filter.mp hi).2.le) h1
    refine h2.trans ?_
    rw [div_le_div_iff₀ hl0 (by norm_num)]
    nlinarith
  have hcover : (Finset.univ : Finset (Idx n)) ⊆ (J ∪ U) ∪ hidden l J x := fun i _ => by
    by_cases h1 : i ∈ J
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ h1)
    by_cases h2 : l < ‖x i‖^2
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ i,h2⟩))
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr h1,h2⟩)
  have h3 := (Finset.card_le_card hcover).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_right (Finset.card_union_le J U) _))
  rw [Finset.card_univ,Fintype.card_fin] at h3
  have h4 : Count n ≤ J.card + U.card + (hidden l J x).card := by unfold Count; exact_mod_cast h3
  have h5 : 2*(J.card:ℝ) ≤ Count n+6 := by
    have : 2*(J.card:ℝ) ≤ (n:ℝ)+8 := by exact_mod_cast hJ
    unfold Count; push_cast; linarith
  linarith

/-- The reference density has bounded conditional means as long as at least about one half of the
velocities is not known, with a constant that depends neither on the level nor on n. -/
theorem reference_bounded (h : LocalLimit) : ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ n : ℕ, 18 ≤ n →
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → free n (shell n δ) ≠ 0 ∧
      ∀ l : ℝ, 48 ≤ l → ∀ J : Finset (Idx n), 2*J.card ≤ n+8 → ∀ x,
        hide l J (ref n δ) x ≤ ENNReal.ofReal C₀ := by
  obtain ⟨C,hC,hU⟩ := local_uniform h
  obtain ⟨c,hc,hL⟩ := h.lower
  refine ⟨16*C/c+1,by have : 0 ≤ 16*C/c := by positivity
                      linarith,fun n hn => ?_⟩
  obtain ⟨δ₀,hδ₀,hL⟩ := hL n
  refine ⟨min δ₀ 1,by positivity,fun δ hδ hδ' => ?_⟩
  have hN : 20 ≤ Count n := by
    have : (18:ℝ) ≤ n := by exact_mod_cast hn
    unfold Count; push_cast; linarith
  have hlow := hL δ hδ (hδ'.trans (min_le_left _ _))
  have hq : 0 < c*δ^4/(Count n)^2 := by positivity
  refine ⟨((ENNReal.ofReal_pos.mpr hq).trans_le hlow).ne',fun l hl J hJ x => ?_⟩
  have hl0 : 0 < l := by linarith
  have hcont : Contained (ref n δ) := fun y hy => shell_energy (hδ'.trans (min_le_right _ _)) (ref_ne hy)
  by_cases h0 : hide l J (ref n δ) x = 0
  · rw [h0]; exact zero_le
  have hcard := hidden_card hl hn J hJ x (hide_load hcont J h0)
  have h3 : 3 ≤ (hidden l J x).card := by
    have : (3:ℝ) ≤ (hidden l J x).card := by linarith
    exact_mod_cast this
  refine (hide_ref hl0 J x (hU l (by linarith) _ h3 δ hδ)).trans ?_
  have hinv : (free n (shell n δ))⁻¹ ≤ ENNReal.ofReal ((c*δ^4/(Count n)^2)⁻¹) := by
    rw [ENNReal.ofReal_inv_of_pos hq]
    exact ENNReal.inv_le_inv.mpr hlow
  refine (mul_le_mul' hinv le_rfl).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hW : (Count n/4)^2 ≤ ((hidden l J x).card:ℝ)^2 :=
    pow_le_pow_left₀ (by positivity) hcard 2
  have h4 : C*δ^4/((hidden l J x).card:ℝ)^2 ≤ C*δ^4/(Count n/4)^2 :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) hW
  refine (mul_le_mul_of_nonneg_left h4 (by positivity)).trans ?_
  have hN0 : 0 < Count n := by linarith
  have e : (c*δ^4/(Count n)^2)⁻¹*(C*δ^4/(Count n/4)^2) = 16*C/c := by field_simp; ring
  rw [e]
  linarith

end KacRelaxation.Fast
