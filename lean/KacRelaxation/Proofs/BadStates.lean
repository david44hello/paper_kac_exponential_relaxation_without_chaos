-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.Charge
public import KacRelaxation.Proofs.SlowOrbit

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation.Sphere

variable {n : ℕ} {L K B : ℝ} {f : Field n}

theorem load_piece_int (hf : Boxed f B) (L : ℝ) (A : Finset (Idx n)) :
    Integrable (fun v => load A v * piece L A f v) (σ n) := by
  let _ := walk_probability n
  refine weight_integrable (B := Count n) (hf.mask L A).integrable (load_meas A) ?_
  filter_upwards [walk_shell n] with v hv
  rw [abs_of_nonneg (show 0 ≤ load A v from Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  exact (load_le A v).trans hv.le

theorem split_point (hf : Boxed f (exp (K * Count n))) (hk : 0 ≤ K)
    (hL : 8 ≤ L) (v : Walk n) :
    f v * log (f v) ≤
      (∑ A : Finset (Idx n), (piece L A f v * log (piece L A f v) -
        3 * (load A v * piece L A f v))) + (3 + 2*K) * (excess L v * f v) := by
  have hp := (hf.bound v).1
  have hl := load_le_excess hL v
  have he : 0 ≤ excess L v := Finset.sum_nonneg fun i _ => high_nonneg L i v
  rw [Finset.sum_eq_single (fast L v)]
  · by_cases hg : good L v
    · have hv : v ∈ selected L (fast L v) := ⟨rfl,hg⟩
      rw [piece, Set.indicator_of_mem hv]
      linarith only [mul_le_mul_of_nonneg_right hl hp,
        mul_nonneg hk (mul_nonneg he hp)]
    · have hv : v ∉ selected L (fast L v) := fun h => hg h.2
      rw [piece, Set.indicator_of_notMem hv, zero_mul, mul_zero, mul_zero, sub_zero, zero_add]
      rcases hp.eq_or_lt with hz | hpos
      · simp [← hz]
      have hlog := Real.log_le_iff_le_exp hpos |>.mpr (hf.bound v).2
      have hc : Count n ≤ 2 * excess L v := by unfold good at hg; linarith
      have hh : log (f v) ≤ (3 + 2*K) * excess L v := by
        linarith only [hlog, mul_le_mul_of_nonneg_left hc hk, he]
      rw [← mul_assoc, mul_comm (f v)]
      exact mul_le_mul_of_nonneg_right hh hp
  · intro A _ ha
    have hx : v ∉ selected L A := fun h => ha h.1.symm
    simp [piece, Set.indicator_of_notMem hx]
  · simp

theorem bad_sum (hf : Boxed f (exp (K * Count n))) (hs : Symmetric (σ n) f)
    (hk : 0 ≤ K) (hL : 8 ≤ L) :
    H (σ n) f ≤
      (∑ A : Finset (Idx n), (H (σ n) (piece L A f) -
         3 * ∫ v, load A v * piece L A f v ∂σ n)) +
       (3 + 2*K) * (Count n * tailEnergy (σ n) f (L/2)) := by
  let _ := walk_probability n
  let g := fun A v => piece L A f v * log (piece L A f v) - 3 * (load A v * piece L A f v)
  have hi (A) : Integrable (g A) (σ n) :=
    (hf.mask L A).entropy.sub ((load_piece_int hf L A).const_mul _)
  obtain ⟨hi',he⟩ := excess_mean hf hs L
  have hg (A) : (∫ v, g A v ∂σ n) = H (σ n) (piece L A f) -
      3 * ∫ v, load A v * piece L A f v ∂σ n := by
    unfold g H
    rw [integral_sub (hf.mask L A).entropy ((load_piece_int hf L A).const_mul _),
      integral_const_mul]
  simp only [← hg, ← he]
  rw [← integral_finsetSum _ (fun A _ => hi A), ← integral_const_mul,
    ← integral_add (integrable_finsetSum _ (fun A _ => hi A)) (hi'.const_mul _)]
  exact integral_mono hf.entropy
    ((integrable_finsetSum _ (fun A _ => hi A)).add (hi'.const_mul _)) (split_point hf hk hL)

end KacRelaxation.Sphere
