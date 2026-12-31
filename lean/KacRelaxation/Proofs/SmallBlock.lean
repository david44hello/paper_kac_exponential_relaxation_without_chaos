-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.BetaRatio
public import KacRelaxation.Proofs.GasReference

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation

def coldRadius (K : ℝ) := exp (-64*(1+K))

lemma cold_radius_bounds {K : ℝ} (hK : 0 ≤ K) :
    0 < coldRadius K ∧ coldRadius K ≤ 1 := by
  exact ⟨exp_pos _, exp_le_one_iff.mpr (by linarith)⟩

private lemma beta_small {a b K N : ℝ} (ha : N/4 ≤ a) (hab : a+b ≤ 2*N)
    (hp : 0 ≤ a+b) (hN : 0 ≤ N) (hK : 0 ≤ K) :
    (4:ℝ)^(a+b) * (coldRadius K ^ 2)^a ≤ exp (-26*(1+K)*N) := by
  have h4 : (4:ℝ) ≤ exp 3 := by linarith [add_one_le_exp (3:ℝ)]
  have h : (4:ℝ)^(a+b) ≤ exp (3*(a+b)) := by
    rw [exp_mul]
    exact rpow_le_rpow (by norm_num) h4 hp
  calc
    _ ≤ exp (3*(a+b)) * (coldRadius K ^ 2)^a :=
      mul_le_mul_of_nonneg_right h (by positivity)
    _ ≤ _ := by
      rw [coldRadius, sq, ← exp_add, ← exp_mul, ← exp_add, exp_le_exp]
      nlinarith [mul_le_mul_of_nonneg_left ha (show 0 ≤ 1+K by linarith)]

private lemma block_small (law : BlockLaw) {n : ℕ} (hn : 2 ≤ n)
    (A : Finset (Idx n)) (hA : A.card = (n+2)/2) {K : ℝ} (hK : 0 ≤ K) :
    (πN n).real {x | blockEnergy A x ≤ 3 * Count n * coldRadius K ^ 2}
      ≤ exp (-26*(1+K)*Count n) := by
  have hN : 4 ≤ Count n := by unfold Count; exact_mod_cast show 4 ≤ n+2 by omega
  have h₁ : (2:ℝ) ≤ A.card := by exact_mod_cast show 2 ≤ A.card by omega
  have h₂ : 2 * (A.card:ℝ) ≤ Count n := by
    unfold Count
    exact_mod_cast show 2 * A.card ≤ n+2 by omega
  have h₃ : Count n ≤ 2 * (A.card:ℝ) + 1 := by
    unfold Count
    exact_mod_cast show n+2 ≤ 2*A.card + 1 by omega
  obtain ⟨h,h'⟩ := cold_radius_bounds hK
  have hp : 0 < coldRadius K^2 := by positivity
  have hle : coldRadius K^2 ≤ 1 := by nlinarith
  rw [law n hn A hA _ hp hle]
  apply (beta_ratio (by linarith) (by linarith) hp hle).trans
  exact beta_small (by linarith) (by linarith) (by linarith) (by linarith) hK

theorem compressed_small (law : BlockLaw) {n : ℕ} (hn : 2 ≤ n) {K : ℝ} (hK : 0 ≤ K) :
    (πN n).real {x | compressed (coldRadius K) x} ≤ exp (-25*(1+K)*Count n) := by
  letI := gas_probability n
  let U := fun A : Finset (Idx n) =>
    {x | A.card = (n+2)/2 ∧ blockEnergy A x ≤ 3 * Count n * coldRadius K ^ 2}
  have he : {x : Gas n | compressed (coldRadius K) x} = ⋃ A, U A := by
    ext x
    simp only [compressed, mem_setOf_eq, mem_iUnion, U]
  have hb : ∀ A, (πN n).real (U A) ≤ exp (-26*(1+K)*Count n) := by
    intro A
    by_cases hA : A.card = (n+2)/2
    · refine le_trans ?_ (block_small law hn A hA hK)
      exact measureReal_mono (fun x hx => hx.2)
    · have hu : U A = ∅ := by
        ext x
        exact iff_of_false (fun hx => hA hx.1) id
      rw [hu, measureReal_empty]
      exact (exp_pos _).le
  have hc : (Fintype.card (Finset (Idx n)) : ℝ) ≤ exp (Count n) := by
    rw [Fintype.card_finset, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
    have h2 : (2:ℝ) ≤ exp 1 := by linarith [add_one_le_exp (1:ℝ)]
    calc
      _ ≤ (exp 1)^(n+2) := pow_le_pow_left₀ (by norm_num) h2 _
      _ = exp (Count n) := by rw [← exp_natCast_mul, mul_one]
  rw [he]
  apply (measureReal_iUnion_fintype_le U).trans
  apply (Finset.sum_le_sum (s:=Finset.univ) (fun A _ => hb A)).trans
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right hc (exp_pos _).le).trans
  rw [← exp_add, exp_le_exp]
  nlinarith [show 0 ≤ Count n from Nat.cast_nonneg _]

end KacRelaxation
