-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.PeelCharge

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation.Peel

open Sphere (Boxed)
variable {n : ℕ} {B K L γ : ℝ} {f : Gas n → ℝ} {v : Gas n} {A : Finset (Idx n)}

def loadCost (L : ℝ) (f : Gas n → ℝ) (A : Finset (Idx n)) :=
  ∫ v, load A v * piece L A f v ∂πN n

lemma load_cost_nonneg (hf : Boxed f B) (L : ℝ) (A : Finset (Idx n)) :
    0 ≤ loadCost L f A :=
  integral_nonneg (fun v => mul_nonneg (load_nonneg A v) ((piece_box hf L A).bound v).1)

lemma sum_load (hf : Boxed f B) (hs : Symmetric (πN n) f) (hL : 48 ≤ L) :
    ∑ A, loadCost L f A ≤ Count n * tailEnergy (πN n) f (L/3) := by
  obtain ⟨hi,he⟩ := excess_mean hf hs L
  have hj := load_piece_int hf L
  unfold loadCost
  rw [← integral_finsetSum _ (fun A _ => hj A),← he]
  apply integral_mono (integrable_finsetSum _ (fun A _ => hj A)) hi
  intro v
  change (∑ i, load i v * piece L i f v) ≤ excess L v * f v
  rw [Finset.sum_eq_single (fast L v)]
  · by_cases h : v ∈ selected L (fast L v)
    · rw [piece,indicator_of_mem h]
      exact mul_le_mul_of_nonneg_right (load_le_excess hL v) (hf.bound v).1
    rw [piece,indicator_of_notMem h,mul_zero]
    exact mul_nonneg (excess_nonneg _ _) (hf.bound v).1
  · intro A _ ha
    have h : v ∉ selected L A := fun hm => ha hm.1.symm
    rw [piece,indicator_of_notMem h,mul_zero]
  · simp

def expense (γ L : ℝ) (f : Gas n → ℝ) :=
  tripleCost γ f + (4*L)^(γ/2) * (9/L * tailEnergy (πN n) f (L/3))

lemma expense_nonneg (ht : TripleLaw) (hq : Triples.Projection n) (hn : 2 ≤ n)
    (hf : Boxed f B) (hd : Density (πN n) f) (hs : Symmetric (πN n) f)
    (hγ : 0 ≤ γ) (hL : 48 ≤ L) : 0 ≤ expense γ L f :=
  (integral_nonneg (charge_nonneg hf hL γ)).trans (charge_integral ht hq hn hf hd hs hγ hL).2

lemma tail_nonneg (hf : Boxed f B) (s : ℝ) : 0 ≤ tailEnergy (πN n) f s :=
  integral_nonneg (fun v => mul_nonneg (sq_nonneg _) (hf.bound v).1)

lemma scale_expense (hg : γ ≤ 1) (hL : 48 ≤ L) (hf : Boxed f B) :
    L^(1-γ/2) * expense γ L f ≤ L^(1-γ/2) * tripleCost γ f +
      36 * tailEnergy (πN n) f (L/3) := by
  have h : 0 < L := by linarith
  have hh : (4:ℝ)^(γ/2) ≤ 4 := by
    simpa using rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ 4 by norm_num)
      (show γ/2 ≤ (1:ℝ) by linarith)
  rw [expense,mul_add,Real.mul_rpow (by norm_num) h.le,← mul_assoc,
    ← mul_assoc (L ^ (1-γ/2)) ((4:ℝ)^(γ/2)),
    mul_right_comm (L ^ (1-γ/2)),← rpow_add h,sub_add_cancel,Real.rpow_one]
  apply add_le_add le_rfl
  have ht := tail_nonneg hf (L/3)
  calc
    _ = 4^(γ/2) * (9 * tailEnergy (πN n) f (L/3)) := by field_simp
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right hh ht]

/-- Combine a bound on each retained marginal with the total cost of
the velocity scores. Only the latter two inputs remain in this reduction. -/
theorem combine (ht : TripleLaw) (hq : Triples.Projection n) (hn : 2 ≤ n)
    (hf : Boxed f (exp (K*Count n))) (hd : Density (πN n) f) (hs : Symmetric (πN n) f)
    (hγ : 0 ≤ γ) (hg : γ ≤ 1) (hk : 0 ≤ K) (hL : 48 ≤ L)
    {C : ℝ} (hC : 1 ≤ C) {u : Finset (Idx n) → ℝ}
    (hp : ∀ A, (if eligible A then budget L f A else 0) ≤
        C * loadCost L f A + u A + C * Count n * L^(1-γ/2) * slow γ L f A)
    (hu : (∑ A, u A) ≤ 4 * Count n * expense γ L f) :
    h (πN n) f ≤ 400*C * L^(1-γ/2) * tripleCost γ f +
      400*C * (1+K) * tailEnergy (πN n) f (L/3) := by
  have hN : 0 < Count n := by unfold Count; positivity
  have h0 : 0 < L := by linarith
  have hc : 0 < C := by linarith
  have hm := Finset.sum_le_sum (s:=Finset.univ) (fun A _ => hp A)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    ← Finset.mul_sum] at hm
  have he := expense_nonneg ht hq hn hf hd hs hγ hL
  have ht' := tail_nonneg hf (L/3)
  have hs' : (∑ A, slow γ L f A) ≤ expense γ L f :=
    slow_sum ht hq hn hf hd hs hγ hL
  have hh := hm.trans (add_le_add
    (add_le_add (mul_le_mul_of_nonneg_left (sum_load hf hs hL) hc.le) hu)
    (mul_le_mul_of_nonneg_left hs' (by positivity)))
  have hp' := (eligible_sum hf hs hk hL).trans
    (add_le_add (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 2)) le_rfl)
  have hs1 : 1 ≤ L^(1-γ/2) := one_le_rpow (by linarith) (by linarith)
  have hv := scale_expense hg hL hf
  have hD : 0 ≤ tripleCost γ f := by
    rw [← gap_cost ht hq hn hf hd hγ]
    exact integral_nonneg (fun _ => mul_nonneg (weight_pos _ _).le (gap_nonneg hf _))
  have ha := mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_left he (one_le_mul_of_one_le_of_one_le hC hs1)) hN.le
  have hb := mul_le_mul_of_nonneg_left hv (mul_nonneg hc.le hN.le)
  have hn' := mul_nonneg hN.le ht'
  have hk' := mul_nonneg hk hn'
  have hc' := mul_le_mul_of_nonneg_right hC hk'
  have hw := mul_nonneg (mul_nonneg (mul_nonneg hc.le hN.le) (by positivity : 0 ≤ L^(1-γ/2))) hD
  rw [h,div_le_iff₀ hN]
  linarith only [hp',ha,hb,hw,hc',hk',mul_nonneg hc.le hn']

end KacRelaxation.Peel
