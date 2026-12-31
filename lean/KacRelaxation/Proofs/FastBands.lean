-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.FastLevels

@[expose] public section
noncomputable section
open Real Set MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KacRelaxation.Fast

variable {n : ℕ} {l L : ℝ} {G : Gas n → ℝ≥0∞} {B : ℝ≥0∞}

/-- Density of the fast data. -/
abbrev seen (l : ℝ) (G : Gas n → ℝ≥0∞) : Gas n → ℝ≥0∞ := hide l ∅ G

/-- Relative entropy of the fast data. -/
def info (l : ℝ) (G : Gas n → ℝ≥0∞) : ℝ≥0∞ := ∫⁻ x, rel (seen l G x) 1 ∂free n

/-- A particle with an energy between l and L. -/
def band (l L : ℝ) (i : Idx n) (x : Gas n) : ℝ≥0∞ :=
  if l < ‖x i‖^2 ∧ ‖x i‖^2 ≤ L then 1 else 0

lemma band_meas (l L : ℝ) (i : Idx n) : Measurable (band l L i) := by
  have h : Measurable (fun x : Gas n => ‖x i‖^2) := by fun_prop
  exact Measurable.ite ((measurableSet_lt measurable_const h).inter
    (measurableSet_le h measurable_const)) measurable_const measurable_const

lemma seen_mean (hl : 0 < l) (hG : Measurable G) (a : Gas n) :
    seen l G a = ∫⁻ b, G (mix l a b) ∂slowGas n l := by
  let _ := slow_probability hl
  unfold seen hide
  rw [Finset.compl_empty]
  exact avg_univ (μ:=fun _ : Idx n => slowLaw l) (hG.comp (mix_right l a)) a

/-- Less data after more data are the same as less data. -/
lemma seen_tower (hl : 0 < l) (h : l ≤ L) (hG : Measurable G) (a : Gas n) :
    (∫⁻ b, seen l G (mix L a b) ∂slowGas n L) = seen L G a := by
  let _ := slow_probability hl
  let _ := slow_probability (hl.trans_le h)
  rw [seen_mean (hl.trans_le h) hG]
  have h1 := mix_int (n:=n) (agrees_slow hl h) (hG.comp (mix_right L a))
  refine Eq.trans ?_ h1.symm
  refine lintegral_congr fun y => ?_
  rw [seen_mean hl hG]
  refine lintegral_congr fun z => ?_
  change G _ = G _
  congr 1
  funext i
  change pick l (pick L (a i) (y i)) (z i) = pick L (a i) (pick l (y i) (z i))
  by_cases ha : L < ‖a i‖^2
  · rw [pick_fast ha,pick_fast ha,pick_fast (h.trans_lt ha)]
  · rw [pick_slow ha,pick_slow ha]

/-- The information about the particles between two levels, one particle at a time. -/
theorem level_step (hl : 0 < l) (h : l ≤ L) (hG : Measurable G) (hB : B ≠ ∞) (hB1 : 1 ≤ B)
    (hGB : ∀ x, G x ≤ B) :
    info l G ≤ info L G +
      ∑ i, ∫⁻ x, band l L i x * rel (seen l G x) (seen l G (Function.update x i 0)) ∂free n := by
  let _ := slow_probability hl
  have hL := hl.trans_le h
  let _ := slow_probability hL
  let g := seen l G
  have hg : Measurable g := hide_meas ∅ hl hG
  have hgB : ∀ x, g x ≤ B := hide_le ∅ hl hGB
  have hup (i : Idx n) : Measurable (fun x : Gas n => Function.update x i (0:V)) := by fun_prop
  let Φ := fun (i : Idx n) x => band l L i x * rel (g x) (g (Function.update x i 0))
  have hΦ (i : Idx n) : Measurable (Φ i) :=
    (band_meas l L i).mul (cost_comp hg (hg.comp (hup i)))
  have hk (a : Gas n) : Measurable (fun b => g (mix L a b)) := hg.comp (mix_right L a)
  have hone : Measurable (fun x => rel (g x) 1) := cost_comp hg measurable_const
  have hsplit (a : Gas n) : (∫⁻ b, rel (g (mix L a b)) 1 ∂slowGas n L) ≤
      rel (seen L G a) 1 + ∑ i, ∫⁻ b, Φ i (mix L a b) ∂slowGas n L := by
    have h1 := rel_split (μ:=slowGas n L) (hk a) hB (fun b => hgB _) (c:=1) ENNReal.one_ne_top
    rw [h1,seen_tower hl h hG a,add_comm]
    refine add_le_add le_rfl ?_
    rw [← seen_tower hl h hG a]
    refine (tensor_cost (μ:=fun _ : Idx n => slowLaw L) (hk a) hB fun b => hgB _).trans
      (Finset.sum_le_sum fun i _ => ?_)
    refine (single_cost (μ:=fun _ : Idx n => slowLaw L) (hk a) hB (fun b => hgB _) i
      (g:=fun b => g (mix L a (Function.update b i 0))) ((hk a).comp (hup i)) (fun b => hgB _)
      (fun b t => by rw [Function.update_idem])).trans ?_
    refine lintegral_mono_ae ((slow_ae_all hL).mono fun b hb => ?_)
    by_cases ha : L < ‖a i‖^2
    · have he : mix L a (Function.update b i 0) = mix L a b := by
        funext j
        change pick L (a j) _ = pick L (a j) _
        by_cases hj : j = i
        · subst hj; rw [pick_fast ha,pick_fast ha]
        · rw [Function.update_of_ne hj]
      rw [he,rel_self]
      exact zero_le
    · have hx : mix L a b i = b i := pick_slow ha _
      have he : mix L a (Function.update b i 0) = Function.update (mix L a b) i 0 := by
        funext j
        change pick L (a j) _ = _
        by_cases hj : j = i
        · subst hj; rw [pick_slow ha]; simp
        · rw [Function.update_of_ne hj,Function.update_of_ne hj]; rfl
      rw [he]
      by_cases hbl : l < ‖b i‖^2
      · have hband : band l L i (mix L a b) = 1 := by
          unfold band
          rw [hx]
          exact ite_eq_left ⟨hbl,hb i⟩
        change _ ≤ band l L i (mix L a b) * _
        rw [hband,one_mul]
      · have hgg : g (mix L a b) = g (Function.update (mix L a b) i 0) := by
          refine hide_sees l ∅ G _ _ fun j hj => ?_
          by_cases hji : j = i
          · subst hji
            exfalso
            simp only [Function.update_self,norm_zero,hx,Finset.notMem_empty,or_false] at hj
            rcases hj with hj | hj
            · exact hbl hj
            · exact absurd hj (not_lt.mpr (by simpa using hl.le))
          · rw [Function.update_of_ne hji]
        rw [← hgg,rel_self]
        exact zero_le
  have hm (i : Idx n) : Measurable (fun a => ∫⁻ b, Φ i (mix L a b) ∂slowGas n L) := by
    have h := (hΦ i).comp (mix_meas (n:=n) L)
    exact h.lintegral_prod_right' (ν:=slowGas n L)
  have hLm : Measurable (fun a => rel (seen L G a) 1) :=
    cost_comp (hide_meas ∅ hL hG) measurable_const
  unfold info
  rw [free_int hL (fun x => rel (g x) 1) hone]
  refine (lintegral_mono hsplit).trans_eq ?_
  rw [lintegral_add_left hLm,lintegral_finsetSum _ fun i _ => hm i]
  congr 1
  exact Finset.sum_congr rfl fun i _ => (free_int hL (Φ i) (hΦ i)).symm

end KacRelaxation.Fast
