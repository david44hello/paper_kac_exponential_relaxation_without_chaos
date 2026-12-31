-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Static
public import KacRelaxation.Steps
public import KacRelaxation.Proofs.Tail
public import KacRelaxation.Proofs.EnergyMoment

@[expose] public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace KacRelaxation

theorem polynomial_tail_bound {γ k a m : ℝ} (hγ : 0 ≤ γ) (hγ' : γ ≤ 1)
    (hk : 1 < k) (hstat : Static γ a m)
    (hexp : ∃ A : ℝ, 1 ≤ A ∧ ∀ L : ℝ, 1 ≤ L →
      L ^ (1-γ/2) * exp (-L) ≤ A * L ^ (-(k-1)))
    (hshell : ∀ n, ∀ᵐ v ∂πN n, energy v = 3 * Count n)
    (hperm : ∀ n (e : Equiv.Perm (Idx n)), MeasurePreserving (fun v : Gas n => v ∘ e) (πN n) (πN n)) :
    ∃ C B : ℝ, 1 ≤ C ∧ 1 ≤ B ∧ ∀ b : Kernel, Profile b → Lower b a m →
    ∀ (n : ℕ) (F : Gas n → ℝ) (K L : ℝ), 0 ≤ K → 48 ≤ L →
      Density (πN n) F → Symmetric (πN n) F → Capped (πN n) F K → gasD γ b F ≠ ∞ →
      h (πN n) F ≤ costFactor γ C K * L ^ (1-γ/2) * (gasD γ b F).toReal +
        B * ((1+K) * moment (πN n) F k) * L ^ (-(k-1)) := by
  obtain ⟨C, hC, hstatic⟩ := hstat
  obtain ⟨A, hA, hdecay⟩ := hexp
  have hC0 : 0 ≤ C := le_trans zero_le_one hC
  have hA0 : 0 ≤ A := le_trans zero_le_one hA
  have hthree : 0 ≤ (3 : ℝ) ^ (k-1) :=
    Real.rpow_nonneg (by norm_num) _
  refine ⟨C, 1 + C * (A + (3 : ℝ) ^ (k-1)), hC, ?_, ?_⟩
  · exact le_add_of_nonneg_right (mul_nonneg hC0 (add_nonneg hA0 hthree))
  intro b hb hl n F K L hK hL hf hs hcap hd
  have hL1 : 1 ≤ L := by linarith only [hL]
  have hL0 : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  have hL3 : 0 < L / 3 := div_pos hL0 (by norm_num)
  have hpow : 0 ≤ L ^ (-(k-1)) := Real.rpow_nonneg hL0.le _
  have hCount : 0 ≤ Count n := by
    unfold Count
    positivity
  have hE : Count n ≤ 3 * Count n := by linarith only [hCount]
  have hM : 1 ≤ moment (πN n) F k :=
    moment_lower hf hs (hperm n) (hshell n) hE hk
  have hM0 : 0 ≤ moment (πN n) F k := le_trans zero_le_one hM
  have hKM : 1 ≤ (1+K) * moment (πN n) F k := by
    rw [add_mul, one_mul]
    exact hM.trans (le_add_of_nonneg_right (mul_nonneg hK hM0))
  have hKM0 : 0 ≤ (1+K) * moment (πN n) F k :=
    le_trans zero_le_one hKM
  have htail := moment_tail hf (hshell n) hk hL3
  rw [Real.div_rpow hL0.le (by norm_num : (0 : ℝ) ≤ 3),
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3) (k-1),
      div_inv_eq_mul] at htail
  have herr :
      C * L ^ (1-γ/2) * exp (-L) ≤
        C * (A * L ^ (-(k-1))) * ((1+K) * moment (πN n) F k) := by
    rw [mul_assoc C (L ^ (1-γ/2)) (exp (-L))]
    exact (mul_le_mul_of_nonneg_left (hdecay L hL1) hC0).trans
      (le_mul_of_one_le_right (mul_nonneg hC0 (mul_nonneg hA0 hpow)) hKM)
  have hCK : 0 ≤ C * (1+K) :=
    mul_nonneg hC0 (add_nonneg zero_le_one hK)
  refine (hstatic b hb hl n F K L hK hL hf hs hcap hd).trans ?_
  rw [add_assoc]
  refine add_le_add le_rfl ?_
  refine (add_le_add herr (mul_le_mul_of_nonneg_left htail hCK)).trans ?_
  calc
    _ = C * (A + (3 : ℝ) ^ (k-1)) *
        ((1+K) * moment (πN n) F k) * L ^ (-(k-1)) := by ring
    _ ≤ (1 + C * (A + (3 : ℝ) ^ (k-1))) *
        ((1+K) * moment (πN n) F k) * L ^ (-(k-1)) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hKM0)
        hpow

end KacRelaxation
