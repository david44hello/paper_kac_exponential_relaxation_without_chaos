-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.Frame
public import KacRelaxation.Proofs.WarmSum

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation.Sphere

variable {n : ℕ} {A : Finset (Idx n)}

private theorem cube_compact {I : Type} [Fintype I] (R : ℝ) :
    IsCompact (cube (I := I) R) := by
  have he : cube (I := I) R = Icc (fun _ => -R) (fun _ => R) := by
    ext x
    simp only [cube, mem_setOf_eq, mem_Icc, Pi.le_def, abs_le, forall_and]
  rw [he]
  exact isCompact_Icc

theorem add_floor {I : Type} [Fintype I] {R B : ℝ} {u : (I → ℝ) → ℝ}
    (hu : Boxed u B) (hi : Integrable u volume) (hm : (∫ x, u x) ≤ 1)
    (hs : ∀ x ∉ cube R, u x = 0) :
    ∃ w : (I → ℝ) → ℝ, Measurable w ∧ Integrable w volume ∧
      (∃ b C : ℝ, 0 < b ∧ ∀ x ∈ cube R, w x ∈ Icc b C) ∧
      (∀ x ∉ cube R, w x = 0) ∧ (∫ x, w x) ≤ 2 ∧ ∀ x, u x ≤ w x := by
  let S := cube (I := I) R
  have hS : IsCompact S := cube_compact _
  have hsm := hS.measurableSet
  let a := volume.real S
  have ha : 0 ≤ a := measureReal_nonneg
  let b := 1 / (1 + a)
  have hb : 0 < b := by unfold b; positivity
  let w := fun x => u x + S.indicator (fun _ => b) x
  have hbi : Integrable (S.indicator (fun _ => b)) volume :=
    (integrable_indicator_iff hsm).mpr (integrableOn_const hS.measure_lt_top.ne)
  refine ⟨w, hu.meas.add (measurable_const.indicator hsm), hi.add hbi,
    ⟨b, B+b, hb, ?_⟩, ?_, ?_, ?_⟩
  · intro x hx
    change x ∈ S at hx
    rw [show w x = u x + b by simp only [w, Set.indicator_of_mem hx]]
    exact ⟨le_add_of_nonneg_left (hu.bound x).1, add_le_add_left (hu.bound x).2 _⟩
  · intro x hx
    change x ∉ S at hx
    simp only [w, hs x hx, Set.indicator_of_notMem hx, zero_add]
  · unfold w
    rw [integral_add hi hbi, integral_indicator_const _ hsm, smul_eq_mul]
    have he : a * b ≤ 1 := by
      rw [show b = 1 / (1+a) from rfl, ← mul_div_assoc, div_le_iff₀ (by positivity)]
      linarith
    change (∫ x, u x) + a * b ≤ 2
    linarith
  · intro x
    exact le_add_of_nonneg_right (Set.indicator_nonneg (fun _ _ => hb.le) x)

theorem read_update (i : ↥A) (v : Walk n) (t : ℝ) :
    readout A (Function.update v i.val t) = Function.update (readout A v) i t := by
  funext j
  by_cases hj : j = i
  · subst j
    simp [readout]
  · have hj' : j.val ≠ i.val := fun h => hj (Subtype.ext h)
    simp only [readout, Function.update_of_ne hj, Function.update_of_ne hj']

def liftQ (A : Finset (Idx n)) (q : ↥A → Data A → ℝ) (i : Idx n) (v : Walk n) :=
  if h : i ∈ A then q ⟨i,h⟩ (readout A v) else 0

theorem lift_factor (q : ↥A → Data A → ℝ) (hm : ∀ i, Measurable (q i))
    (hn : ∀ i x, 0 ≤ q i x) (hb : ∃ M, ∀ i x, q i x ≤ M)
    (hi : ∀ i x, Integrable (fun t : ℝ => q i (Function.update x i t)) volume ∧
        (∫ t : ℝ, q i (Function.update x i t)) ≤ 1) : Factor A (liftQ A q) := by
  obtain ⟨M,hM⟩ := hb
  refine ⟨?_,?_,⟨max M 0,?_⟩,?_,?_⟩
  · intro i
    change Measurable (fun v => liftQ A q i v)
    by_cases h : i ∈ A
    · simp only [liftQ, dif_pos h]
      exact (hm _).comp (readout_meas A)
    · simp only [liftQ, dif_neg h]
      exact measurable_const
  · intro i v
    unfold liftQ
    split
    · exact hn _ _
    · exact le_rfl
  · intro i v
    unfold liftQ
    split
    · exact (hM _ _).trans (le_max_left ..)
    · exact le_max_right ..
  · intro i v w h
    have he : readout A v = readout A w := funext fun j => h _ j.property
    simp only [liftQ, he]
  · intro i h v
    let j : ↥A := ⟨i,h⟩
    have he : ∀ t, readout A (Function.update v i t) =
        Function.update (readout A v) j t := read_update j v
    simp only [liftQ, dif_pos h, he]
    exact hi j _

theorem lift_score (q : ↥A → Data A → ℝ) (v : Walk n) :
    total A (liftQ A q) v = ∑ i, log (max 1 (q i (readout A v))) := by
  rw [total, ← Finset.sum_attach A (fun i => score (liftQ A q) i v), Finset.univ_eq_attach]
  exact Finset.sum_congr rfl fun i _ => by simp only [score, liftQ, dif_pos i.property]

end KacRelaxation.Sphere
