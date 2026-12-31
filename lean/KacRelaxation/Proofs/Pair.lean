-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Defs

@[expose] public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace KacRelaxation

private theorem sum_eq_of_pair {n : ℕ} {M : Type*} [AddCommMonoid M]
    (i j : Idx n) (hne : i ≠ j) (f g : Idx n → M)
    (hpair : f i + f j = g i + g j)
    (hrest : ∀ k, k ≠ i → k ≠ j → f k = g k) :
    ∑ k, f k = ∑ k, g k := by
  have hi : i ∈ (Finset.univ : Finset (Idx n)) := Finset.mem_univ _
  have hj : j ∈ (Finset.univ : Finset (Idx n)).erase i :=
    Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
  rw [← Finset.add_sum_erase _ f hi, ← Finset.add_sum_erase _ g hi,
    ← Finset.add_sum_erase _ f hj, ← Finset.add_sum_erase _ g hj,
    ← add_assoc, ← add_assoc, hpair]
  apply congrArg (fun x : M => g i + g j + x)
  refine Finset.sum_congr rfl ?_
  intro k hk
  obtain ⟨hkj, hk'⟩ := Finset.mem_erase.mp hk
  exact hrest k (Finset.mem_erase.mp hk').1 hkj

theorem walk_energy_turn {n : ℕ} (i j : Idx n) (hne : i ≠ j) (v : Walk n) (θ : ℝ) :
    energy (turn i j v θ) = energy v := by
  unfold energy
  apply sum_eq_of_pair i j hne
  · simp only [turn, Function.update_of_ne hne, Function.update_self,
      Real.norm_eq_abs, sq_abs]
    calc
      _ = (sin θ ^ 2 + cos θ ^ 2) * (v i ^ 2 + v j ^ 2) := by ring
      _ = _ := by rw [Real.sin_sq_add_cos_sq, one_mul]
  · intro k hki hkj
    simp only [turn, Function.update_of_ne hkj, Function.update_of_ne hki]

end KacRelaxation
