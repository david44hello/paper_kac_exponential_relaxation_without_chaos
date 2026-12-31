-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.SmallBlock
public import KacRelaxation.Proofs.FourthMean
public import KacRelaxation.Proofs.MeanFar
public import KacRelaxation.Proofs.SpreadBlock
public import KacRelaxation.Proofs.FieldCost

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation

variable {n : ℕ} {K γ : ℝ} {f : Gas n → ℝ}

theorem compressed_meas (n : ℕ) (r : ℝ) : MeasurableSet {x : Gas n | compressed r x} := by
  let U := fun A : Finset (Idx n) =>
    {x | A.card = (n+2)/2 ∧ blockEnergy A x ≤ 3 * Count n * r ^ 2}
  have he : {x : Gas n | compressed r x} = ⋃ A, U A := by
    ext x
    simp only [compressed, mem_setOf_eq, mem_iUnion, U]
  rw [he]
  apply MeasurableSet.iUnion
  intro A
  by_cases hA : A.card = (n+2)/2
  · simp only [U,hA,true_and]
    apply measurableSet_le _ measurable_const
    unfold blockEnergy blockMean
    fun_prop
  · have hu : U A = ∅ := by
      ext x
      exact iff_of_false (fun hx => hA hx.1) id
    rw [hu]
    exact MeasurableSet.empty

private lemma bound_small {N K : ℝ} (hN : 4 ≤ N) (hK : 0 ≤ K) :
    exp (-25*(1+K)*N) * ((1+36*N) * (exp (K*N)^2+1)) ≤ exp (-N) := by
  have h1 : 1+36*N ≤ exp (12*N) := by
    calc
      _ ≤ (6*N+1)^2 := by nlinarith
      _ ≤ (exp (6*N))^2 := pow_le_pow_left₀ (by linarith) (add_one_le_exp _) 2
      _ = exp (12*N) := by rw [sq, ← exp_add]; congr 1; ring
  have h2 : exp (K*N)^2+1 ≤ exp (K*N+K*N+N) := by
    rw [sq, ← exp_add, exp_add (K*N + K*N)]
    have he : 1 ≤ exp (K*N+K*N) := one_le_exp_iff.mpr (by nlinarith)
    nlinarith [add_one_le_exp N, mul_le_mul_of_nonneg_left (show 2 ≤ exp N by
      linarith [add_one_le_exp N]) (exp_pos (K*N+K*N)).le]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (by positivity) (exp_pos _).le)
    (exp_pos _).le).trans ?_
  rw [← exp_add, ← exp_add, exp_le_exp]
  nlinarith

lemma meanWeight_nonneg (x : Gas n) (γ : ℝ) : 0 ≤ meanWeight γ x := by
  have ht : 0 ≤ tripleEnergy x := by unfold tripleEnergy; dsimp; positivity
  unfold meanWeight
  refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun j _ => ?_)
  exact rpow_nonneg (by unfold fourEnergy; positivity) _

theorem cold_error (law : BlockLaw) (hn : 2 ≤ n) (hf : Density (πN n) f)
    (hK : 0 ≤ K) (hcap : Capped (πN n) f K) (hγ : 0 ≤ γ) (hg : γ ≤ 2) :
    (∫ x, (1+tripleEnergy x) ^ (γ/2) * entropyField f x ∂πN n) ≤
      4 / coldRadius K ^ 2 * (∫ x, meanWeight γ x * entropyField f x ∂πN n) + exp (-Count n) := by
  letI := gas_probability n
  let E := {x : Gas n | compressed (coldRadius K) x}
  let B := (1+36*Count n) * (exp (K*Count n)^2+1)
  have hN : 4 ≤ Count n := by unfold Count; exact_mod_cast show 4 ≤ n+2 by omega
  have hb : Bdd (πN n) f := ⟨_,hcap⟩
  have hm : MeasurableSet E := compressed_meas _ _
  have hbad : (∫ x, E.indicator (fun _ => B) x ∂πN n) ≤ exp (-Count n) := by
    rw [integral_indicator hm, setIntegral_const, smul_eq_mul]
    refine le_trans (mul_le_mul_of_nonneg_right (compressed_small law hn hK) ?_) (bound_small hN hK)
    unfold B Count
    positivity
  refine le_trans ?_ (add_le_add le_rfl hbad)
  rw [← integral_const_mul, ← integral_add ((mean_int hf hb hγ).const_mul _)
    ((integrable_const B).indicator hm)]
  apply integral_mono_ae (triple_field_int hf hb hγ) (((mean_int hf hb hγ).const_mul _).add
    ((integrable_const B).indicator hm))
  obtain ⟨hr,hr'⟩ := cold_radius_bounds hK
  filter_upwards [gas_shell n, entropyField_nonneg hf hb, entropyField_le hf hcap] with x hx hx' hu
  simp only [Pi.add_apply]
  by_cases he : x ∈ E
  · rw [indicator_of_mem he]
    apply le_add_of_nonneg_of_le (mul_nonneg (by positivity) (mul_nonneg (meanWeight_nonneg x _) hx'))
    obtain ⟨ha,ht,_⟩ := four_shell x hx.1 hx.2
    unfold B
    apply mul_le_mul _ hu hx' (by linarith)
    calc
      _ ≤ (1+tripleEnergy x)^(1:ℝ) :=
        rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ ≤ _ := by rw [rpow_one]; linarith
  · rw [indicator_of_notMem he,add_zero, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mean_far x hx.1 hx.2 hγ hg hr hr' (many_far x hr he)) hx'

end KacRelaxation
