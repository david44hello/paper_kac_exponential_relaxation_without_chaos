-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.FastBudget
public import KacRelaxation.Proofs.FastBalance
public import KacRelaxation.Proofs.FastRates

@[expose] public section
noncomputable section
open Real Set MeasureTheory ProbabilityTheory InnerProductGeometry
open scoped ENNReal

namespace KacRelaxation.Fast

variable {n : ℕ} {l L γ A D : ℝ} {b : Kernel} {G : Gas n → ℝ≥0∞} {B : ℝ≥0∞} {i j : Idx n}

/-- Energy of a slow velocity. -/
def calm (l : ℝ) (j : Idx n) (x : Gas n) : ℝ≥0∞ := if ‖x j‖^2 ≤ l then ENNReal.ofReal (‖x j‖^2) else 0

lemma norm_meas (j : Idx n) : Measurable (fun x : Gas n => ‖x j‖^2) := by fun_prop

lemma calm_meas (l : ℝ) (j : Idx n) : Measurable (calm l j) :=
  Measurable.ite (measurableSet_le (norm_meas j) measurable_const) (norm_meas j).ennreal_ofReal
    measurable_const

lemma calm_le (l : ℝ) (j : Idx n) (x : Gas n) : calm l j x ≤ ENNReal.ofReal l := by
  unfold calm
  split
  next h => exact ENNReal.ofReal_le_ofReal h
  · exact zero_le

lemma calm_load (x : Gas n) (J : Finset (Idx n)) :
    (∑ j ∈ J, calm l j x) ≤ ENNReal.ofReal (energy x) := by
  have h (j : Idx n) : calm l j x ≤ ENNReal.ofReal (‖x j‖^2) := by
    unfold calm; split
    · exact le_rfl
    · exact zero_le
  refine (Finset.sum_le_sum fun j _ => h j).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => sq_nonneg _]
  exact ENNReal.ofReal_le_ofReal (Finset.sum_le_univ_sum_of_nonneg fun j => sq_nonneg _)

/-- Slow velocities have a bounded mean energy, uniformly in the level. -/
lemma slow_energy : ∃ K : ℝ, 0 < K ∧ ∀ l : ℝ, 1 ≤ l →
    (∫⁻ z, ENNReal.ofReal (‖z‖^2) ∂slowLaw l) ≤ ENNReal.ofReal K := by
  have hm := IsGaussian.memLp_two_id (μ:=normal)
  have hi : Integrable (fun z : V => ‖z‖^2) normal := by
    have := hm.integrable_norm_pow (by norm_num)
    simpa using this
  let M := ∫⁻ z, ENNReal.ofReal (‖z‖^2) ∂normal
  have hM : M ≠ ∞ := by
    unfold M
    rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun z => sq_nonneg _)]
    exact ENNReal.ofReal_ne_top
  have h1 := slow_normal (l:=1) one_pos
  let K₀ := (normal (slow 1))⁻¹ * M
  have hK₀ : K₀ ≠ ∞ := ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr h1) hM
  refine ⟨K₀.toReal+1,by positivity,fun l hl => ?_⟩
  have hsub : slow 1 ⊆ slow l := fun x hx => le_trans (show ‖x‖^2 ≤ 1 from hx) hl
  calc (∫⁻ z, ENNReal.ofReal (‖z‖^2) ∂slowLaw l) ≤
        (normal (slow l))⁻¹ * M := by
        unfold slowLaw ProbabilityTheory.cond
        rw [lintegral_smul_measure]
        exact mul_le_mul' le_rfl (lintegral_mono' Measure.restrict_le_self le_rfl)
    _ ≤ K₀ := mul_le_mul' (ENNReal.inv_le_inv.mpr (measure_mono hsub)) le_rfl
    _ = ENNReal.ofReal K₀.toReal := (ENNReal.ofReal_toReal hK₀).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith)

/-- The mean of the energy of one more slow particle. -/
lemma calm_mean {K : ℝ} (hl : 0 < l) (hK : (∫⁻ z, ENNReal.ofReal (‖z‖^2) ∂slowLaw l) ≤ ENNReal.ofReal K)
    (hij : j ≠ i) (x : Gas n) : hide l {i} (calm l j) x ≤ ENNReal.ofReal K := by
  let _ := slow_probability hl
  let μ := fun _ : Idx n => slowLaw l
  let f : Gas n → ℝ≥0∞ := fun y => ENNReal.ofReal (‖y j‖^2)
  have hf : Measurable f := (norm_meas j).ennreal_ofReal
  have hle (y : Gas n) : calm l j (mix l x y) ≤ f y := by
    unfold calm f
    by_cases hx : l < ‖x j‖^2
    · have : mix l x y j = x j := pick_fast hx _
      rw [this,ite_eq_right (not_le.mpr hx)]; exact zero_le
    · have : mix l x y j = y j := pick_slow hx _
      rw [this]; split
      · exact le_rfl
      · exact zero_le
  have hj : j ∈ ({i}ᶜ : Finset (Idx n)) := by simpa using hij
  refine (lmarginal_mono (μ:=μ) (s:={i}ᶜ) (fun y => hle y) x).trans ?_
  have hfree : Free ({i}ᶜ \ {j}) f := fun y z h => by
    change ENNReal.ofReal _ = ENNReal.ofReal _
    rw [h j (by simp)]
  have e0 : avg μ ({i}ᶜ \ {j}) f = f := by
    funext y
    change (∫⁻ z, f _ ∂_) = _
    simp only [hfree.fill]
    simp
  have d : Disjoint {j} ({i}ᶜ \ {j} : Finset (Idx n)) := by simp
  have u : {j} ∪ ({i}ᶜ \ {j}) = ({i}ᶜ : Finset (Idx n)) := by
    ext k
    by_cases hk : k = j <;> simp [hk,hij]
  change avg μ {i}ᶜ f x ≤ _
  rw [← u,← avg_merge hf d,e0,avg,lmarginal_singleton]
  simpa [f,μ] using hK

/-- A finer mean vanishes where a coarser mean does. -/
lemma hide_zero_sub (hl : 0 < l) (hG : Measurable G) {I J : Finset (Idx n)} (hIJ : I ⊆ J) :
    ∀ᵐ x ∂free n, hide l I G x = 0 → hide l J G x = 0 := by
  let N := {x | hide l I G x = 0}
  have hg : Measurable (hide l I G) := hide_meas I hl hG
  have hN : MeasurableSet N := measurableSet_eq_fun hg measurable_const
  let ψ : Gas n → ℝ≥0∞ := N.indicator 1
  have hψ : Measurable ψ := measurable_one.indicator hN
  have hs : Sees l I ψ := fun x y h => by
    have : hide l I G x = hide l I G y := hide_sees l I G x y h
    unfold ψ
    by_cases hx : x ∈ N
    · have hy : y ∈ N := this.symm.trans hx
      rw [indicator_of_mem hx,indicator_of_mem hy]; rfl
    · have hy : y ∉ N := fun hy => hx (this.trans hy)
      rw [indicator_of_notMem hx,indicator_of_notMem hy]
  have h1 := hide_mean hl hG hψ (hs.mono hIJ)
  have h2 := hide_mean hl hG hψ hs
  have h3 : (∫⁻ x, hide l I G x * ψ x ∂free n) = 0 := by
    have hm : Measurable (fun x => hide l I G x * ψ x) := hg.mul hψ
    rw [lintegral_eq_zero_iff hm]
    refine ae_of_all _ fun x => ?_
    change hide l I G x * N.indicator 1 x = 0
    by_cases hx : x ∈ N
    · rw [show hide l I G x = 0 from hx,zero_mul]
    · rw [indicator_of_notMem hx,mul_zero]
  have hm : Measurable (fun x => hide l J G x * ψ x) := (hide_meas J hl hG).mul hψ
  have h4 : (∫⁻ x, hide l J G x * ψ x ∂free n) = 0 := by rw [← h1,h2,h3]
  rw [lintegral_eq_zero_iff hm] at h4
  filter_upwards [h4] with x hx h0
  change hide l J G x * N.indicator 1 x = 0 at hx
  rwa [indicator_of_mem (show x ∈ N from h0),Pi.one_apply,mul_one] at hx

lemma calm_sees (l : ℝ) (j : Idx n) : Sees l {j} (calm l j) := fun x y h => by
  have := h j (Or.inr (Or.inr (Finset.mem_singleton_self j)))
  unfold calm
  rw [this]

/-- Two slow particles, one of them near the level. -/
theorem near_total {K : ℝ} (hl : 0 < l) (hK0 : 0 < K)
    (hK : (∫⁻ z, ENNReal.ofReal (‖z‖^2) ∂slowLaw l) ≤ ENNReal.ofReal K)
    (hG : Measurable G) (hB : B ≠ ∞) (hB1 : 1 ≤ B) (hGB : ∀ x, G x ≤ B) (hD : 0 ≤ D)
    (hb : Budget l G D) (hc : Contained G) :
    (∑ i, ∑ j ∈ Finset.univ.erase i, ∫⁻ x, band (l/2) l i x *
      (calm l j x * rel (hide l {i,j} G x) (seen l G x)) ∂free n) ≤
      ENNReal.ofReal (18*(5+K)*Count n*D) := by
  have hN : 0 < Count n := by unfold Count; positivity
  have hg : Measurable (seen l G) := hide_meas ∅ hl hG
  have hf (I : Finset (Idx n)) := hide_meas (G:=G) I hl hG
  have hfin (I : Finset (Idx n)) (x) : hide l I G x ≠ ∞ :=
    ne_top_of_le_ne_top hB (hide_le I hl hGB x)
  let R := fun (i : Idx n) x => rel (hide l {i} G x) (seen l G x)
  have hR (i : Idx n) : Measurable (R i) := cost_comp (hf {i}) hg
  have hRs (i : Idx n) : Sees l {i} (R i) := fun x y h => by
    have h1 := hide_sees l {i} G x y h
    have h2 := ((hide_sees l ∅ G).mono (Finset.empty_subset {i})) x y h
    change rel _ _ = rel _ _
    rw [h1,show seen l G x = seen l G y from h2]
  let P := fun (i j : Idx n) x => rel (hide l {i,j} G x) (hide l {i} G x)
  have hP (i j : Idx n) : Measurable (P i j) := cost_comp (hf _) (hf _)
  let w := fun (i : Idx n) x => band (l/2) l i x * R i x
  have hw (i : Idx n) : Measurable (w i) := (band_meas _ _ i).mul (hR i)
  have hws (i : Idx n) : Sees l {i} (w i) := fun x y h => by
    change _ * _ = _ * _
    rw [band_sees l (l/2) i x y h,hRs i x y h]
  -- the three parts
  let a₁ := fun (i j : Idx n) x => hide l {i,j} G x * (w i x / hide l {i} G x * calm l j x)
  let a₂ := fun (i j : Idx n) x => calm l j x * w i x
  let a₃ := fun (i j : Idx n) x => ENNReal.ofReal l * (band (l/2) l i x * P i j x)
  have ha₁ (i j : Idx n) : Measurable (a₁ i j) :=
    (hf _).mul (((hw i).div (hf {i})).mul (calm_meas l j))
  have ha₂ (i j : Idx n) : Measurable (a₂ i j) := (calm_meas l j).mul (hw i)
  have ha₃ (i j : Idx n) : Measurable (a₃ i j) :=
    measurable_const.mul ((band_meas _ _ i).mul (hP i j))
  have hpoint (i j : Idx n) : (∫⁻ x, band (l/2) l i x *
      (calm l j x * rel (hide l {i,j} G x) (seen l G x)) ∂free n) ≤
      9*((∫⁻ x, a₁ i j x ∂free n) + (∫⁻ x, a₂ i j x ∂free n) + ∫⁻ x, a₃ i j x ∂free n) := by
    have hs12 : Measurable (fun x => a₁ i j x + a₂ i j x) := (ha₁ i j).add (ha₂ i j)
    have hs : Measurable (fun x => a₁ i j x + a₂ i j x + a₃ i j x) := hs12.add (ha₃ i j)
    rw [← lintegral_add_left (ha₁ i j),← lintegral_add_left hs12,← lintegral_const_mul _ hs]
    refine lintegral_mono_ae ?_
    have z1 := hide_zero_sub hl hG (I:={i}) (J:={i,j}) (by simp)
    have z2 := hide_zero hl hG {i}
    filter_upwards [z1,z2] with x h1 h2
    have h3 := rel_product (hfin _ x) (hfin _ x) (hfin ∅ x) h1 h2
    refine (mul_le_mul' le_rfl (mul_le_mul' le_rfl h3)).trans ?_
    have h4 : band (l/2) l i x * (calm l j x * P i j x) ≤ a₃ i j x := by
      change _ ≤ ENNReal.ofReal l * (band (l/2) l i x * P i j x)
      rw [mul_left_comm]
      exact mul_le_mul' (calm_le l j x) le_rfl
    change band (l/2) l i x * (calm l j x * (9*((hide l {i,j} G x / hide l {i} G x + 1) * R i x +
      P i j x))) ≤ 9*(a₁ i j x + a₂ i j x + a₃ i j x)
    calc _ = 9*(hide l {i,j} G x * (w i x / hide l {i} G x * calm l j x) + calm l j x * w i x +
          band (l/2) l i x * (calm l j x * P i j x)) := by
          simp only [w,div_eq_mul_inv]; ring
      _ ≤ _ := mul_le_mul' le_rfl (add_le_add le_rfl h4)
  let N := ENNReal.ofReal (4*Count n)
  have hwR (i : Idx n) : (∫⁻ x, w i x ∂free n) ≤ ∫⁻ x, R i x ∂free n := by
    refine lintegral_mono fun x => ?_
    refine (mul_le_mul' (?_ : band (l/2) l i x ≤ 1) le_rfl).trans_eq (one_mul _)
    unfold band; split <;> simp
  have b₁ (i : Idx n) : (∑ j ∈ Finset.univ.erase i, ∫⁻ x, a₁ i j x ∂free n) ≤
      N * ∫⁻ x, R i x ∂free n := by
    have h1 (j : Idx n) : (∫⁻ x, a₁ i j x ∂free n) =
        ∫⁻ x, G x * (w i x / hide l {i} G x * calm l j x) ∂free n := by
      have hs : Sees l {i,j} (fun x => w i x / hide l {i} G x * calm l j x) := fun x y h => by
        have hi : Sees l {i,j} (w i) := (hws i).mono (by simp)
        have hh : Sees l {i,j} (hide l {i} G) := (hide_sees l {i} G).mono (by simp)
        have hcs : Sees l {i,j} (calm l j) := (calm_sees l j).mono (by simp)
        dsimp only
        rw [hi x y h,hh x y h,hcs x y h]
      exact (hide_mean hl hG (((hw i).div (hf {i})).mul (calm_meas l j)) hs).symm
    have hm1 (j : Idx n) : Measurable (fun x => G x * (w i x / hide l {i} G x * calm l j x)) :=
      hG.mul (((hw i).div (hf {i})).mul (calm_meas l j))
    simp only [h1]
    rw [← lintegral_finsetSum _ fun j _ => hm1 j]
    calc _ ≤ ∫⁻ x, G x * (N * (w i x / hide l {i} G x)) ∂free n := by
          refine lintegral_mono fun x => ?_
          rw [← Finset.mul_sum]
          rcases eq_or_ne (G x) 0 with h0 | h0
          · rw [h0,zero_mul]; exact zero_le
          refine mul_le_mul' le_rfl ?_
          rw [← Finset.mul_sum,mul_comm]
          exact mul_le_mul' ((calm_load x _).trans (ENNReal.ofReal_le_ofReal (hc x h0))) le_rfl
      _ = N * ∫⁻ x, G x * (w i x / hide l {i} G x) ∂free n := by
          have hm2 : Measurable (fun x => G x * (w i x / hide l {i} G x)) :=
            hG.mul ((hw i).div (hf {i}))
          rw [← lintegral_const_mul _ hm2]
          exact lintegral_congr fun x => mul_left_comm _ _ _
      _ = N * ∫⁻ x, hide l {i} G x * (w i x / hide l {i} G x) ∂free n := by
          congr 1
          have hs : Sees l {i} (fun x => w i x / hide l {i} G x) := fun x y h => by
            dsimp only
            rw [hws i x y h,hide_sees l {i} G x y h]
          exact hide_mean hl hG ((hw i).div (hf {i})) hs
      _ ≤ N * ∫⁻ x, w i x ∂free n :=
          mul_le_mul' le_rfl (lintegral_mono fun x => ENNReal.mul_div_le)
      _ ≤ _ := mul_le_mul' le_rfl (hwR i)
  have b₂ (i : Idx n) : (∑ j ∈ Finset.univ.erase i, ∫⁻ x, a₂ i j x ∂free n) ≤
      ENNReal.ofReal (Count n*K) * ∫⁻ x, R i x ∂free n := by
    have h1 (j : Idx n) (hj : j ∈ Finset.univ.erase i) : (∫⁻ x, a₂ i j x ∂free n) ≤
        ENNReal.ofReal K * ∫⁻ x, R i x ∂free n := by
      have hji : j ≠ i := Finset.ne_of_mem_erase hj
      change (∫⁻ x, calm l j x * w i x ∂free n) ≤ _
      rw [hide_mean hl (calm_meas l j) (hw i) (hws i)]
      refine (lintegral_mono fun x => mul_le_mul' (calm_mean hl hK hji x) le_rfl).trans ?_
      rw [lintegral_const_mul _ (hw i)]
      exact mul_le_mul' le_rfl (hwR i)
    refine (Finset.sum_le_sum h1).trans ?_
    rw [Finset.sum_const,nsmul_eq_mul,← mul_assoc]
    refine mul_le_mul' ?_ le_rfl
    have hcard : (((Finset.univ.erase i : Finset (Idx n)).card : ℕ) : ℝ≥0∞) ≤
        ENNReal.ofReal (Count n) := by
      unfold Count
      rw [ENNReal.ofReal_natCast]
      exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
    rw [ENNReal.ofReal_mul hN.le]
    exact mul_le_mul' hcard le_rfl
  have b₃ : (∑ i, ∑ j ∈ Finset.univ.erase i, ∫⁻ x, a₃ i j x ∂free n) ≤
      ENNReal.ofReal (2*Count n*D) := by
    have h1 (i j : Idx n) : (∫⁻ x, a₃ i j x ∂free n) =
        ENNReal.ofReal l * ∫⁻ x, band (l/2) l i x * P i j x ∂free n :=
      lintegral_const_mul _ ((band_meas _ _ i).mul (hP i j))
    simp only [h1,← Finset.mul_sum]
    refine (mul_le_mul' le_rfl (slow_band hl hG hB hB1 hGB hD hb)).trans_eq ?_
    rw [← ENNReal.ofReal_mul hl.le]
    congr 1; field_simp
  have hsum := slow_total hl hG hB hB1 hGB hD hb
  change (∑ i, ∫⁻ x, R i x ∂free n) ≤ _ at hsum
  calc _ ≤ ∑ i, ∑ j ∈ Finset.univ.erase i, 9*((∫⁻ x, a₁ i j x ∂free n) +
        (∫⁻ x, a₂ i j x ∂free n) + ∫⁻ x, a₃ i j x ∂free n) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpoint i j
    _ = 9*((∑ i, ∑ j ∈ Finset.univ.erase i, ∫⁻ x, a₁ i j x ∂free n) +
        (∑ i, ∑ j ∈ Finset.univ.erase i, ∫⁻ x, a₂ i j x ∂free n) +
        ∑ i, ∑ j ∈ Finset.univ.erase i, ∫⁻ x, a₃ i j x ∂free n) := by
        simp only [← Finset.mul_sum,Finset.sum_add_distrib]
    _ ≤ 9*((N * ENNReal.ofReal (2*D)) + (ENNReal.ofReal (Count n*K) * ENNReal.ofReal (2*D)) +
        ENNReal.ofReal (2*Count n*D)) := by
        refine mul_le_mul' le_rfl (add_le_add (add_le_add ?_ ?_) b₃)
        · refine (Finset.sum_le_sum fun i _ => b₁ i).trans ?_
          rw [← Finset.mul_sum]
          exact mul_le_mul' le_rfl hsum
        · refine (Finset.sum_le_sum fun i _ => b₂ i).trans ?_
          rw [← Finset.mul_sum]
          exact mul_le_mul' le_rfl hsum
    _ = _ := by
        have e9 : (9:ℝ≥0∞) = ENNReal.ofReal 9 := by norm_num
        rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),e9,← ENNReal.ofReal_mul (by norm_num)]
        congr 1; ring

end KacRelaxation.Fast
