-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.GasPairAE
public import KacRelaxation.Proofs.CutSum

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation

private theorem pair_perm_exists {n : ℕ} (i j : Idx n) (hij : i ≠ j)
    (h01 : (0 : Idx n) ≠ 1) :
    ∃ e : Equiv.Perm (Idx n), e 0 = i ∧ e 1 = j := by
  let s : Equiv.Perm (Idx n) := Equiv.swap 0 i
  have hs : s 0 = i := Equiv.swap_apply_left _ _
  have hne : i ≠ s 1 := by
    intro h
    exact h01 (s.injective (hs.trans h))
  refine ⟨s.trans (Equiv.swap (s 1) j), ?_, ?_⟩
  · change Equiv.swap (s 1) j (s 0) = i
    rw [hs, Equiv.swap_apply_of_ne_of_ne hne hij]
  · exact Equiv.swap_apply_left _ _

private theorem pair_perm_integral {n : ℕ} (e : Equiv.Perm (Idx n))
    (g : Gas n → ℝ) :
    (∫ v, g (v ∘ e) ∂πN n) = ∫ v, g v ∂πN n := by
  let E : Gas n ≃ᵐ Gas n :=
    { toFun := fun v => v ∘ e
      invFun := fun v => v ∘ e.symm
      left_inv := by
        intro v
        funext k
        simp [Function.comp_def]
      right_inv := by
        intro v
        funext k
        simp [Function.comp_def]
      measurable_toFun := (gas_permute e).measurable
      measurable_invFun := (gas_permute e.symm).measurable }
  exact (gas_permute e).integral_comp E.measurableEmbedding g

variable {n : ℕ} {b : Kernel} {γ : ℝ}

def ChangeCommutes (n : ℕ) : Prop :=
  ∀ (e : Equiv.Perm (Idx n)) (i j : Idx n) (_ : i ≠ j) (v : Gas n) (u : V),
    changePair i j (v ∘ e) u = changePair (e i) (e j) v u ∘ e

theorem gas_drop_same (h : CollisionGeometry) (hb : Cutoff b) (hγ : 0 ≤ γ)
    (hc : ChangeCommutes n) {f : Gas n → ℝ} (hs : Symmetric (πN n) f)
    {g : Gas n → Gas n → ℝ} (hg : Measurable (Function.uncurry g))
    (hg' : ∃ B, ∀ v w, |g v w| ≤ B)
    (he : ∀ (e : Equiv.Perm (Idx n)) (v w : Gas n), f (v ∘ e) = f v → f (w ∘ e) = f w →
      g (v ∘ e) (w ∘ e) = g v w)
    (i j : Idx n) (hij : i ≠ j) :
    (∫ p, weighted γ b i j g p ∂(πN n).prod angular) =
      ∫ p, weighted γ b 0 1 g p ∂(πN n).prod angular := by
  let _ := angle_probability
  let _ := gas_probability n
  have h01 : (0 : Idx n) ≠ 1 := Fin.zero_ne_one
  obtain ⟨e,he0,he1⟩ := pair_perm_exists i j hij h01
  have hi (k l : Idx n) := weighted_int hb hγ k l hg hg'
  rw [integral_prod _ (hi i j), integral_prod _ (hi 0 1)]
  conv_rhs => rw [← pair_perm_integral e]
  refine integral_congr_ae ?_
  filter_upwards [Measure.ae_ae_of_ae_prod (both_gas_states h hij (hs e))] with v hv
  apply integral_congr_ae
  filter_upwards [hv] with u hu
  simp only [weighted, hc e 0 1 h01, Function.comp_apply, he0, he1,
    he e v (changePair i j v u) hu.1 hu.2]

theorem generator_drop (h : CollisionGeometry) (hb : Cutoff b) (hγ : 0 ≤ γ)
    (hc : ChangeCommutes n) {f : Gas n → ℝ} (hs : Symmetric (πN n) f)
    (φ : Gas n → ℝ) {g : Gas n → Gas n → ℝ} (hg : Measurable (Function.uncurry g))
    (hg' : ∃ B, ∀ v w, |g v w| ≤ B)
    (he : ∀ (e : Equiv.Perm (Idx n)) (v w : Gas n), f (v ∘ e) = f v → f (w ∘ e) = f w →
      g (v ∘ e) (w ∘ e) = g v w)
    (hd : ∀ᵐ v ∂πN n, ∀ w, g v w = (φ v - φ w) * f v) :
    (∫ v, gasGenerator γ b φ v * f v ∂πN n) =
      -(Count n / 2 * ∫ p, weighted γ b 0 1 g p ∂(πN n).prod angular) := by
  rw [gas_generator_sum hb hγ f φ hg hg' hd]
  let R := ∫ p, weighted γ b 0 1 g p ∂(πN n).prod angular
  have hsum : (∑ i, ∑ j ∈ Finset.Ioi i, ∫ p, weighted γ b i j g p ∂(πN n).prod angular)
      = (∑ i : Idx n, ∑ _j ∈ Finset.Ioi i, (1 : ℝ)) * R := by
    simp only [Finset.sum_mul, one_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj =>
      gas_drop_same h hb hγ hc hs hg hg' he i j (Finset.mem_Ioi.mp hj).ne
  have hN : 2 ≤ Count n := by unfold Count; norm_cast; omega
  have hN' : 0 < Count n - 1 := by linarith
  rw [hsum, walk_pair_count]
  unfold R
  field_simp
  <;> ring

end KacRelaxation
