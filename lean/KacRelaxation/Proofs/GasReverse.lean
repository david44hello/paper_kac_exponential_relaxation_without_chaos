-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.GasPairAE

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation

variable {n : ℕ} {b : Kernel} {γ : ℝ} {i j : Idx n}

theorem gas_reverse (h : Balance) (hb : Cutoff b) (hγ : 0 ≤ γ) (hij : i ≠ j)
    {g : Gas n → Gas n → ℝ} (hg : Measurable (Function.uncurry g))
    (hg' : ∃ B, ∀ v w, |g v w| ≤ B)
    {z : Gas n → Gas n → ℝ} (hz : Measurable (Function.uncurry z)) {a : ℝ}
    (he : ∀ᵐ p ∂(πN n).prod angular,
      let v := p.1
      let w := changePair i j v p.2
      0 ≤ z v w ∧ z v w = a * (g v w + g w v)) :
    let R := a / 2 * ∫ p, weighted γ b i j g p ∂(πN n).prod angular
    0 ≤ R ∧ flow γ b i j (fun v w => ENNReal.ofReal (z v w)) / 4 = ENNReal.ofReal R := by
  intro R
  let P := (πN n).prod angular
  let Z := weighted γ b i j z
  let g' := fun v w => g w v
  have hZ0 : ∀ᵐ p ∂P, 0 ≤ Z p :=
    he.mono fun p hp => mul_nonneg (rate_nonneg hb.1 _ _ _ _) hp.1
  have hZe : Z =ᵐ[P] fun p => a * (weighted γ b i j g p + weighted γ b i j g' p) := by
    filter_upwards [he] with p hp
    unfold Z g' weighted
    rw [hp.2]
    ring
  have hi := weighted_int hb hγ i j hg hg'
  have hi' : Integrable (weighted γ b i j g') P := by
    obtain ⟨B,hB⟩ := hg'
    exact weighted_int hb hγ i j (g := g') (hg.comp measurable_swap) ⟨B,fun v w => hB w v⟩
  have hZi : Integrable Z P := ((hi.add hi').const_mul a).congr hZe.symm
  have hs : (∫ p, weighted γ b i j g' p ∂P) = (∫ p, weighted γ b i j g p ∂P) :=
    (weighted_swap h hb hγ hij hg hg').symm
  have hint : (∫ p, Z p ∂P) = 4 * R := by
    rw [integral_congr_ae hZe, integral_const_mul, integral_add hi hi', hs]
    unfold R P
    ring
  have hn := integral_nonneg_of_ae hZ0
  refine ⟨by linarith, ?_⟩
  have hflow := (ofReal_integral_eq_lintegral_ofReal hZi hZ0).trans
    (weighted_flow hb.1 γ i j hz)
  rw [← hflow, hint, show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
    ← ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 4), show 4 * R / 4 = R by ring]

end KacRelaxation
