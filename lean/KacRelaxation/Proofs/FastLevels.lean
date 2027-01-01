-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.FastWeighted
public import KacRelaxation.Proofs.FastData

@[expose] public section
noncomputable section
open Real Set MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KacRelaxation.Fast

variable {n : ℕ} {l L : ℝ} {G ψ w : Gas n → ℝ≥0∞} {B : ℝ≥0∞} {I J : Finset (Idx n)}

abbrev free (n : ℕ) : Measure (Gas n) := Measure.pi fun _ : Idx n => normal
abbrev slowGas (n : ℕ) (l : ℝ) : Measure (Gas n) := Measure.pi fun _ : Idx n => slowLaw l

/-- The function depends only on the fast data and on the velocities in I. -/
def Sees (l : ℝ) (I : Finset (Idx n)) (ψ : Gas n → ℝ≥0∞) : Prop :=
  ∀ x y, (∀ i, l < ‖x i‖^2 ∨ l < ‖y i‖^2 ∨ i ∈ I → x i = y i) → ψ x = ψ y

lemma pick_fast {a : V} (h : l < ‖a‖^2) (b : V) : pick l a b = a := by simp [pick,h]
lemma pick_slow {a : V} (h : ¬ l < ‖a‖^2) (b : V) : pick l a b = b := by simp [pick,h]

lemma hide_sees (l : ℝ) (I : Finset (Idx n)) (G : Gas n → ℝ≥0∞) : Sees l I (hide l I G) := by
  intro x y h
  unfold hide avg lmarginal
  refine lintegral_congr fun z => ?_
  change G _ = G _
  congr 1
  funext i
  change pick l (x i) _ = pick l (y i) _
  by_cases hx : l < ‖x i‖^2
  · have e := h i (Or.inl hx)
    rw [pick_fast hx,pick_fast (e ▸ hx),e]
  have hy : ¬ l < ‖y i‖^2 := fun hy => hx ((h i (Or.inr (Or.inl hy))).symm ▸ hy)
  rw [pick_slow hx,pick_slow hy]
  by_cases hi : i ∈ Iᶜ
  · simp [Function.updateFinset,hi]
  · simp only [Function.updateFinset,hi,dite_false]
    exact h i (Or.inr (Or.inr (by simpa using hi)))

lemma Sees.mono (h : Sees l I ψ) (hIJ : I ⊆ J) : Sees l J ψ :=
  fun x y hxy => h x y fun i hi => hxy i (by
    rcases hi with hi | hi | hi
    · exact Or.inl hi
    · exact Or.inr (Or.inl hi)
    · exact Or.inr (Or.inr (hIJ hi)))

lemma free_int (hl : 0 < l) (Φ : Gas n → ℝ≥0∞) (hΦ : Measurable Φ) :
    (∫⁻ x, Φ x ∂free n) = ∫⁻ a, ∫⁻ b, Φ (mix l a b) ∂slowGas n l ∂free n := by
  let _ := slow_probability hl
  exact mix_int (agrees_normal hl) hΦ

/-- Mean value property of the conditional mean. -/
theorem hide_mean (hl : 0 < l) (hG : Measurable G) (hψ : Measurable ψ) (hs : Sees l I ψ) :
    (∫⁻ x, G x * ψ x ∂free n) = ∫⁻ x, hide l I G x * ψ x ∂free n := by
  let _ := slow_probability hl
  have hh := hide_meas (G:=G) I hl hG
  rw [free_int hl (fun x => G x * ψ x) (hG.mul hψ),
    free_int hl (fun x => hide l I G x * ψ x) (hh.mul hψ)]
  refine lintegral_congr fun a => ?_
  have hGa : Measurable (fun b => G (mix l a b)) := hG.comp (mix_right l a)
  have hψa : Measurable (fun b => ψ (mix l a b)) := hψ.comp (mix_right l a)
  let μ := fun _ : Idx n => slowLaw l
  have hprod : Measurable (fun b => G (mix l a b) * ψ (mix l a b)) := hGa.mul hψa
  change (∫⁻ b, G (mix l a b) * ψ (mix l a b) ∂Measure.pi μ) =
    ∫⁻ b, hide l I G (mix l a b) * ψ (mix l a b) ∂Measure.pi μ
  rw [← avg_int (μ:=μ) hprod Iᶜ]
  refine lintegral_congr_ae ((slow_ae_all hl).mono fun b hb => ?_)
  change avg μ Iᶜ _ b = hide l I G (mix l a b) * ψ (mix l a b)
  rw [hide_mix I a hb]
  change (∫⁻ z, G _ * ψ _ ∂_) = (∫⁻ z, G _ ∂_) * _
  refine Eq.trans ?_ (lintegral_mul_const _ (hGa.comp measurable_updateFinset))
  have hz : ∀ᵐ z ∂Measure.pi (fun i : ↥(Iᶜ : Finset (Idx n)) => μ i), ∀ i, ‖z i‖^2 ≤ l := by
    rw [ae_all_iff]
    intro i
    exact (Measure.tendsto_eval_ae_ae (μ:=fun i : ↥(Iᶜ : Finset (Idx n)) => μ i) (i:=i)).eventually
      (slow_ae hl)
  refine lintegral_congr_ae (hz.mono fun z hz => ?_)
  change G _ * ψ _ = G _ * ψ _
  congr 1
  refine hs _ _ fun i hi => ?_
  change pick l (a i) _ = pick l (a i) _
  by_cases ha : l < ‖a i‖^2
  · rw [pick_fast ha,pick_fast ha]
  rw [pick_slow ha,pick_slow ha]
  by_cases hiI : i ∈ I
  · have : i ∉ Iᶜ := by simpa using hiI
    simp only [Function.updateFinset,this,dite_false]
  · have hiI' : i ∈ Iᶜ := by simpa using hiI
    exfalso
    change l < ‖pick l (a i) _‖^2 ∨ l < ‖pick l (a i) _‖^2 ∨ _ at hi
    rw [pick_slow ha,pick_slow ha] at hi
    simp only [Function.updateFinset,hiI',dite_true] at hi
    rcases hi with hi | hi | hi
    · exact not_lt.mpr (hz ⟨i,hiI'⟩) hi
    · exact not_lt.mpr (hb i) hi
    · exact hiI hi

/-- Information of the slow velocities outside of K, for given fast data and velocities in K. -/
theorem slow_information (hl : 0 < l) (hG : Measurable G) (hB : B ≠ ∞) (hB1 : 1 ≤ B)
    (hGB : ∀ x, G x ≤ B) (K J : Finset (Idx n)) (hJK : Disjoint J K)
    (hw : Measurable w) (hs : Sees l K w) :
    (∑ j ∈ J, ∫⁻ x, w x * rel (hide l (insert j K) G x) (hide l K G x) ∂free n) ≤
      ∫⁻ x, w x * rel (hide l (J ∪ K) G x) 1 ∂free n := by
  let _ := slow_probability hl
  let μ := fun _ : Idx n => slowLaw l
  have hm (I : Finset (Idx n)) := hide_meas (G:=G) I hl hG
  have e1 (I I' : Finset (Idx n)) : (∫⁻ x, w x * rel (hide l I G x) (hide l I' G x) ∂free n) =
      ∫⁻ a, ∫⁻ b, w (mix l a b) * rel (avg μ Iᶜ (fun y => G (mix l a y)) b)
        (avg μ I'ᶜ (fun y => G (mix l a y)) b) ∂slowGas n l ∂free n := by
    rw [free_int hl (fun x => w x * rel (hide l I G x) (hide l I' G x))
      (hw.mul (cost_comp (hm I) (hm I')))]
    refine lintegral_congr fun a => lintegral_congr_ae ((slow_ae_all hl).mono fun b hb => ?_)
    change w (mix l a b) * rel _ _ = _
    rw [hide_mix I a hb,hide_mix I' a hb]
  have e2 (I : Finset (Idx n)) : (∫⁻ x, w x * rel (hide l I G x) 1 ∂free n) =
      ∫⁻ a, ∫⁻ b, w (mix l a b) * rel (avg μ Iᶜ (fun y => G (mix l a y)) b) 1
        ∂slowGas n l ∂free n := by
    rw [free_int hl (fun x => w x * rel (hide l I G x) 1)
      (hw.mul (cost_comp (hm I) measurable_const))]
    refine lintegral_congr fun a => lintegral_congr_ae ((slow_ae_all hl).mono fun b hb => ?_)
    change w (mix l a b) * rel _ _ = _
    rw [hide_mix I a hb]
  simp only [e1,e2]
  rw [← lintegral_finsetSum']
  · refine lintegral_mono fun a => ?_
    -- replace the weight by one that does not see the other velocities
    let w' := fun b : Gas n => w (mix l a (fun i => if i ∈ K then b i else 0))
    have hw'm : Measurable w' := by
      refine (hw.comp (mix_right l a)).comp (Measurable.of_eval fun i => ?_)
      by_cases hi : i ∈ K
      · simp only [hi,ite_true]; fun_prop
      · simp only [hi,ite_false]; exact measurable_const
    have hw' : Free Kᶜ w' := fun x y h => by
      change w _ = w _
      congr 2
      funext i
      by_cases hi : i ∈ K
      · simp only [hi,ite_true]; exact h i (by simpa using hi)
      · simp only [hi,ite_false]
    have hww {b : Gas n} (hb : ∀ i, ‖b i‖^2 ≤ l) : w (mix l a b) = w' b := by
      refine hs _ _ fun i hi => ?_
      change pick l (a i) _ = pick l (a i) _
      change l < ‖pick l (a i) _‖^2 ∨ l < ‖pick l (a i) _‖^2 ∨ _ at hi
      by_cases ha : l < ‖a i‖^2
      · rw [pick_fast ha,pick_fast ha]
      rw [pick_slow ha,pick_slow ha] at hi ⊢
      by_cases hiK : i ∈ K
      · simp only [hiK,ite_true]
      · simp only [hiK,ite_false,or_false] at hi
        rcases hi with hi | hi
        · exact absurd hi (not_lt.mpr (hb i))
        · simp only [norm_zero] at hi
          exact absurd hi (not_lt.mpr (by simpa using hl.le))
    have r1 (I I' : Finset (Idx n)) : (∫⁻ b, w (mix l a b) *
        rel (avg μ Iᶜ (fun y => G (mix l a y)) b) (avg μ I'ᶜ (fun y => G (mix l a y)) b)
          ∂slowGas n l) = ∫⁻ b, w' b * rel (avg μ Iᶜ (fun y => G (mix l a y)) b)
            (avg μ I'ᶜ (fun y => G (mix l a y)) b) ∂slowGas n l :=
      lintegral_congr_ae ((slow_ae_all hl).mono fun b hb => by dsimp only; rw [hww hb])
    have r2 (I : Finset (Idx n)) : (∫⁻ b, w (mix l a b) *
        rel (avg μ Iᶜ (fun y => G (mix l a y)) b) 1 ∂slowGas n l) =
          ∫⁻ b, w' b * rel (avg μ Iᶜ (fun y => G (mix l a y)) b) 1 ∂slowGas n l :=
      lintegral_congr_ae ((slow_ae_all hl).mono fun b hb => by dsimp only; rw [hww hb])
    simp only [r1,r2]
    exact super_total (μ:=μ) (hG.comp (mix_right l a)) hB hB1 (fun _ => hGB _) K hw'm hw' J hJK
  · intro j _
    have h := (hw.mul (cost_comp (hm (insert j K)) (hm K))).comp (mix_meas (n:=n) l)
    refine (h.lintegral_prod_right' (ν:=slowGas n l)).aemeasurable.congr (ae_of_all _ fun a => ?_)
    refine lintegral_congr_ae ((slow_ae_all hl).mono fun b hb => ?_)
    change w (mix l a b) * rel (hide l _ G (mix l a b)) (hide l K G (mix l a b)) = _
    rw [hide_mix _ a hb,hide_mix K a hb]

end KacRelaxation.Fast
