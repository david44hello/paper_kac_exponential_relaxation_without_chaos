-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.CutBound

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation

variable {n : ℕ} {γ : ℝ} {b : Kernel} {i j : Idx n}

def weighted (γ : ℝ) (b : Kernel) (i j : Idx n) (g : Gas n → Gas n → ℝ)
    (p : Gas n × V) : ℝ :=
  rate γ b (p.1 i) (p.1 j) p.2 * g p.1 (changePair i j p.1 p.2)

theorem weighted_meas (hb : Angular b) (γ : ℝ) (i j : Idx n) {g : Gas n → Gas n → ℝ}
    (hg : Measurable (Function.uncurry g)) : Measurable (weighted γ b i j g) :=
  (gas_rate_meas i j γ hb).mul (hg.comp (measurable_fst.prodMk (gas_change_meas i j)))

theorem weighted_int (hb : Cutoff b) (hγ : 0 ≤ γ) (i j : Idx n) {g : Gas n → Gas n → ℝ}
    (hg : Measurable (Function.uncurry g)) (hg' : ∃ B, ∀ v w, |g v w| ≤ B) :
    Integrable (weighted γ b i j g) ((πN n).prod angular) := by
  let _ := angle_probability
  let _ := gas_probability n
  obtain ⟨A,hA,ha⟩ := cut_rate_bound hb hγ n
  obtain ⟨B,hB⟩ := hg'
  have hs : ∀ᵐ p ∂(πN n).prod angular, energy p.1 = 3 * Count n :=
    Measure.quasiMeasurePreserving_fst.ae ((gas_shell n).mono fun _ h => h.1)
  refine (integrable_const (μ := (πN n).prod angular) (A*B)).mono'
    (weighted_meas hb.1 γ i j hg).aestronglyMeasurable ?_
  filter_upwards [hs] with p hp
  rw [weighted, Real.norm_eq_abs, abs_mul, abs_of_nonneg (ha i j p.1 hp p.2).1]
  exact mul_le_mul (ha i j p.1 hp p.2).2 (hB _ _) (abs_nonneg _) hA.le

theorem weighted_flow (hb : Angular b) (γ : ℝ) (i j : Idx n) {g : Gas n → Gas n → ℝ}
    (hg : Measurable (Function.uncurry g)) :
    (∫⁻ p, ENNReal.ofReal (weighted γ b i j g p) ∂(πN n).prod angular) =
      flow γ b i j (fun v w => ENNReal.ofReal (g v w)) := by
  let _ := angle_probability
  rw [lintegral_prod _ (weighted_meas hb γ i j hg).ennreal_ofReal.aemeasurable]
  simp only [weighted, ENNReal.ofReal_mul (rate_nonneg hb γ _ _ _), flow]

theorem weighted_swap (h : Balance) (hb : Cutoff b) (hγ : 0 ≤ γ)
    (hij : i ≠ j) {g : Gas n → Gas n → ℝ}
    (hg : Measurable (Function.uncurry g)) (hg' : ∃ B, ∀ v w, |g v w| ≤ B) :
    (∫ p, weighted γ b i j g p ∂(πN n).prod angular) =
      ∫ p, weighted γ b i j (fun v w => g w v) p ∂(πN n).prod angular := by
  have hm : Measurable (Function.uncurry (fun v w => g w v)) := hg.comp measurable_swap
  obtain ⟨B,hB⟩ := hg'
  have hi := weighted_int hb hγ i j hg ⟨B,hB⟩
  have hi' := weighted_int hb hγ i j hm ⟨B,fun v w => hB w v⟩
  have he {f : Gas n → Gas n → ℝ} (hf : Measurable (Function.uncurry f)) :
      (∫⁻ p, ENNReal.ofReal (weighted γ b i j f p) ∂(πN n).prod angular) =
      ∫⁻ p, ENNReal.ofReal (weighted γ b i j (fun v w => f w v) p) ∂(πN n).prod angular := by
    rw [weighted_flow hb.1 γ i j hf,
      weighted_flow hb.1 γ i j (g := fun v w => f w v) (hf.comp measurable_swap)]
    exact h n i j hij γ b hb.1 _ hf.ennreal_ofReal
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi,
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi', he hg]
  have hn := he (f := fun v w => -g v w) hg.neg
  simp only [weighted, mul_neg] at hn ⊢
  rw [hn]

end KacRelaxation
