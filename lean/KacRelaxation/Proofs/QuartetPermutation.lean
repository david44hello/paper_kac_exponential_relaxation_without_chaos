-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Quartet

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation

theorem insertFour_permute {n : ℕ} (hn : 2 ≤ n) (j : Idx n) (hj : offTriple j)
    (e : Equiv.Perm (Idx 2)) :
    ∃ p : Equiv.Perm (Idx n), ∀ (x : Gas n) (y : Gas 2),
      insertFour j x (y ∘ e) = insertFour j x y ∘ p := by
  have hv0 : (0 : Idx n).val = 0 := by simp
  have hv1 : (1 : Idx n).val = 1 := Nat.mod_eq_of_lt (show 1 < n + 2 by omega)
  have hv2 : (2 : Idx n).val = 2 := Nat.mod_eq_of_lt (show 2 < n + 2 by omega)
  have h01 : (0 : Idx n) ≠ 1 := by
    intro h; have := congrArg Fin.val h; rw [hv0, hv1] at this; omega
  have h02 : (0 : Idx n) ≠ 2 := by
    intro h; have := congrArg Fin.val h; rw [hv0, hv2] at this; omega
  have h12 : (1 : Idx n) ≠ 2 := by
    intro h; have := congrArg Fin.val h; rw [hv1, hv2] at this; omega
  have hj0 : j ≠ 0 := hj.1
  have hj1 : j ≠ 1 := hj.2.1
  have hj2 : j ≠ 2 := hj.2.2
  have hk_cases : ∀ k : Idx 2, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by
    intro ⟨v, hv⟩
    have hv' : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by omega
    rcases hv' with rfl | rfl | rfl | rfl
    · exact Or.inl (Fin.ext rfl)
    · exact Or.inr (Or.inl (Fin.ext rfl))
    · exact Or.inr (Or.inr (Or.inl (Fin.ext rfl)))
    · exact Or.inr (Or.inr (Or.inr (Fin.ext rfl)))
  let emb : Idx 2 → Idx n := fun k =>
    if k = 0 then 0 else if k = 1 then 1 else if k = 2 then 2 else j
  have hemb0 : emb 0 = 0 := by
    dsimp only [emb]; rw [if_pos rfl]
  have hemb1 : emb 1 = 1 := by
    dsimp only [emb]; rw [if_neg (show (1 : Idx 2) ≠ 0 by decide), if_pos rfl]
  have hemb2 : emb 2 = 2 := by
    dsimp only [emb]
    rw [if_neg (show (2 : Idx 2) ≠ 0 by decide), if_neg (show (2 : Idx 2) ≠ 1 by decide),
      if_pos rfl]
  have hemb3 : emb 3 = j := by
    dsimp only [emb]
    rw [if_neg (show (3 : Idx 2) ≠ 0 by decide), if_neg (show (3 : Idx 2) ≠ 1 by decide),
      if_neg (show (3 : Idx 2) ≠ 2 by decide)]
  let f : Equiv.Perm (Idx 2) → Idx n → Idx n := fun σ i =>
    if i = 0 then emb (σ 0)
    else if i = 1 then emb (σ 1)
    else if i = 2 then emb (σ 2)
    else if i = j then emb (σ 3)
    else i
  have hf_emb : ∀ (σ : Equiv.Perm (Idx 2)) (k : Idx 2), f σ (emb k) = emb (σ k) := by
    intro σ k
    rcases hk_cases k with rfl | rfl | rfl | rfl
    · rw [hemb0]; dsimp only [f]; rw [if_pos rfl]
    · rw [hemb1]; dsimp only [f]; rw [if_neg h01.symm, if_pos rfl]
    · rw [hemb2]; dsimp only [f]; rw [if_neg h02.symm, if_neg h12.symm, if_pos rfl]
    · rw [hemb3]; dsimp only [f]; rw [if_neg hj0, if_neg hj1, if_neg hj2, if_pos rfl]
  have hf_off : ∀ (σ : Equiv.Perm (Idx 2)) (i : Idx n),
      i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ j → f σ i = i := by
    intro σ i hi0 hi1 hi2 hij
    dsimp only [f]
    rw [if_neg hi0, if_neg hi1, if_neg hi2, if_neg hij]
  have hf_inv : ∀ (σ₁ σ₂ : Equiv.Perm (Idx 2)), (∀ k, σ₂ (σ₁ k) = k) →
      ∀ i : Idx n, f σ₂ (f σ₁ i) = i := by
    intro σ₁ σ₂ hinv i
    by_cases hi0 : i = 0
    · rw [hi0, ← hemb0, hf_emb, hf_emb, hinv]
    · by_cases hi1 : i = 1
      · rw [hi1, ← hemb1, hf_emb, hf_emb, hinv]
      · by_cases hi2 : i = 2
        · rw [hi2, ← hemb2, hf_emb, hf_emb, hinv]
        · by_cases hij : i = j
          · rw [hij, ← hemb3, hf_emb, hf_emb, hinv]
          · rw [hf_off σ₁ i hi0 hi1 hi2 hij, hf_off σ₂ i hi0 hi1 hi2 hij]
  refine ⟨⟨f e, f e.symm, hf_inv e e.symm e.symm_apply_apply,
    hf_inv e.symm e e.apply_symm_apply⟩, ?_⟩
  intro x y
  have hins_emb : ∀ (z : Gas 2) (k : Idx 2),
      insertFour j x z (emb k) = quartetCenter j x + quartetScale j x • z k := by
    intro z k
    rcases hk_cases k with rfl | rfl | rfl | rfl
    · rw [hemb0]; unfold insertFour; dsimp only; rw [if_pos rfl]
    · rw [hemb1]; unfold insertFour; dsimp only; rw [if_neg h01.symm, if_pos rfl]
    · rw [hemb2]; unfold insertFour; dsimp only; rw [if_neg h02.symm, if_neg h12.symm, if_pos rfl]
    · rw [hemb3]; unfold insertFour; dsimp only; rw [if_neg hj0, if_neg hj1, if_neg hj2, if_pos rfl]
  have hins_off : ∀ (z : Gas 2) (i : Idx n),
      i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ j → insertFour j x z i = x i := by
    intro z i hi0 hi1 hi2 hij
    unfold insertFour
    dsimp only
    rw [if_neg hi0, if_neg hi1, if_neg hi2, if_neg hij]
  funext i
  change insertFour j x (y ∘ e) i = insertFour j x y (f e i)
  by_cases hi0 : i = 0
  · rw [hi0, ← hemb0, hf_emb, hins_emb, hins_emb]; rfl
  · by_cases hi1 : i = 1
    · rw [hi1, ← hemb1, hf_emb, hins_emb, hins_emb]; rfl
    · by_cases hi2 : i = 2
      · rw [hi2, ← hemb2, hf_emb, hins_emb, hins_emb]; rfl
      · by_cases hij : i = j
        · rw [hij]
          have h1 : f e j = emb (e 3) := by rw [← hemb3, hf_emb]
          have h2 : insertFour j x (y ∘ e) j = quartetCenter j x + quartetScale j x • y (e 3) := by
            have h := hins_emb (y ∘ e) 3
            rw [hemb3] at h
            exact h
          rw [h1, h2, hins_emb]
        · rw [hf_off e i hi0 hi1 hi2 hij, hins_off (y ∘ e) i hi0 hi1 hi2 hij,
            hins_off y i hi0 hi1 hi2 hij]

end KacRelaxation
