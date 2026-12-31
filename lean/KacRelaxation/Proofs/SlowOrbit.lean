-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.Charge

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation.Sphere

variable {n : ℕ} {L B : ℝ} {f : Field n}

theorem Boxed.mask (hf : Boxed f B) (L : ℝ) (A : Finset (Idx n)) : Boxed (piece L A f) B := by
  refine ⟨hf.meas.indicator (selected_meas L A), fun x => ?_⟩
  unfold piece
  by_cases hx : x ∈ selected L A
  · rw [Set.indicator_of_mem hx]
    exact hf.bound x
  · rw [Set.indicator_of_notMem hx]
    exact ⟨le_rfl, (hf.bound x).1.trans (hf.bound x).2⟩

def away (e : Edge n) (L : ℝ) (v : Walk n) := (fast L v).erase e.1 |>.erase e.2.val

theorem away_turn (e : Edge n) (L : ℝ) (v : Walk n) (θ : ℝ) :
    away e L (turn e.1 e.2.val v θ) = away e L v := by
  ext i
  simp only [away, Finset.mem_erase, mem_fast]
  by_cases hi : i = e.1
  · simp [hi]
  by_cases hj : i = e.2.val
  · simp [hj]
  simp [turn, hi, hj]

theorem away_eq (e : Edge n) {v : Walk n} (h : eligible (fast L v) e) :
    away e L v = fast L v := by
  rw [away, Finset.erase_eq_of_notMem h.1, Finset.erase_eq_of_notMem h.2]

theorem low_fast (e : Edge n) {v : Walk n} (h : radiusSq e v < L) :
    eligible (fast L v) e := by
  simp only [eligible, mem_fast, not_lt]
  unfold radiusSq at h
  constructor <;> linarith [sq_nonneg (v e.1), sq_nonneg (v e.2.val)]

theorem load_turn (e : Edge n) {A : Finset (Idx n)} (h : eligible A e)
    (v : Walk n) (θ : ℝ) : load A (turn e.1 e.2.val v θ) = load A v := by
  refine Finset.sum_congr rfl fun i hi => ?_
  have h₁ : i ≠ e.1 := fun he => h.1 (he ▸ hi)
  have h₂ : i ≠ e.2.val := fun he => h.2 (he ▸ hi)
  simp [turn, h₁, h₂]

theorem defect_eq_orbit (e : Edge n) (v : Walk n) {g : Field n}
    (h : ∀ θ, f (turn e.1 e.2.val v θ) = g (turn e.1 e.2.val v θ)) :
    defect e f v = defect e g v := by simp only [defect, circle, h]

theorem defect_zero (e : Edge n) (v : Walk n)
    (h : ∀ θ, f (turn e.1 e.2.val v θ) = 0) :
    defect e f v = 0 := by simp [defect, circle, h]

theorem single_pattern (e : Edge n) (L : ℝ) (v : Walk n) {A : Finset (Idx n)}
    (ha : eligible A e) (hne : A ≠ away e L v) : defect e (piece L A f) v = 0 := by
  apply defect_zero
  intro θ
  apply Set.indicator_of_notMem
  intro hv
  have hv' : fast L (turn e.1 e.2.val v θ) = A := hv.1
  apply hne
  rw [← away_turn e L v θ, away, hv', Finset.erase_eq_of_notMem ha.1,
    Finset.erase_eq_of_notMem ha.2]

theorem low_gap (hf : Boxed f B) (e : Edge n) {v : Walk n} (hr : radiusSq e v < L) :
    defect e (piece L (away e L v) f) v ≤ defect e f v := by
  have he := low_fast e hr
  rw [away_eq e he]
  have hv (θ : ℝ) : fast L (turn e.1 e.2.val v θ) = fast L v := by
    have hh := low_fast (L := L) (v := turn e.1 e.2.val v θ) e
      (by rw [circle_radius]; exact hr)
    rw [← away_eq e hh, away_turn, away_eq e he]
  by_cases hg : load (fast L v) v ≤ Count n / 2
  · apply le_of_eq
    apply defect_eq_orbit
    intro θ
    exact Set.indicator_of_mem (show turn e.1 e.2.val v θ ∈ selected L (fast L v) from
      ⟨hv θ, (load_turn e he v θ).trans_le hg⟩) _
  · refine le_trans (le_of_eq (defect_zero e v ?_)) (hf.gap_nonneg e v)
    intro θ
    apply Set.indicator_of_notMem
    intro ht
    exact hg ((load_turn e he v θ).symm.trans_le ht.2)

/-- Removal of an event from an unnormalized angular density costs at most its total mass. -/
def MaskEstimate : Prop := ∀ {u : ℝ → ℝ} {b : ℝ}, Boxed u b → ∀ {s : Set ℝ}, MeasurableSet s →
    H angleLaw (s.indicator u) - (∫ x, s.indicator u x ∂angleLaw) *
      log (∫ x, s.indicator u x ∂angleLaw) ≤ H angleLaw u -
      (∫ x, u x ∂angleLaw) * log (∫ x, u x ∂angleLaw) + (∫ x, u x ∂angleLaw)

theorem sum_pattern (hm : MaskEstimate) (hf : Boxed f B) (e : Edge n) (L : ℝ)
    (v : Walk n) :
    (∑ A : Finset (Idx n), if eligible A e then defect e (piece L A f) v else 0) ≤
      charge L f e v := by
  rw [Finset.sum_eq_single (away e L v)]
  · split
    · rcases le_or_gt L (radiusSq e v) with h|h
      · rw [charge, if_pos h]
        let S := turn e.1 e.2.val v ⁻¹' selected L (away e L v)
        have hs : MeasurableSet S := (turn_meas e v) (selected_meas L _)
        have hh := hm (hf.orbit e v) hs
        have he : S.indicator (fun θ => f (turn e.1 e.2.val v θ)) =
            fun θ => piece L (away e L v) f (turn e.1 e.2.val v θ) := by
          funext θ
          by_cases ht : turn e.1 e.2.val v θ ∈ selected L (away e L v)
          · have ht' : θ ∈ S := ht
            rw [Set.indicator_of_mem ht', piece, Set.indicator_of_mem ht]
          · have ht' : θ ∉ S := ht
            rw [Set.indicator_of_notMem ht', piece, Set.indicator_of_notMem ht]
        rw [he] at hh
        exact hh
      · rw [charge, if_neg h.not_ge, add_zero]
        exact low_gap hf e h
    · exact charge_nonneg hf _ _ _
  · intro A _ hne
    split
    · exact single_pattern e L v (by assumption) hne
    · rfl
  · simp

end KacRelaxation.Sphere
