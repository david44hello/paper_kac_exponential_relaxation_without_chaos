-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.FixedResult

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation

namespace Shell

variable {n : ℕ} {γ a m : ℝ} {b : Kernel} {f : Gas n → ℝ}

open InnerProductGeometry

def lobe (a m : ℝ) : Kernel := fun θ => max 0 (min m (min θ (a-θ)))

def capPair (a m : ℝ) : Kernel := fun θ => lobe a m θ + lobe a m (π-θ)

lemma lobe_nonneg (a m θ : ℝ) : 0 ≤ lobe a m θ := le_max_left _ _

lemma continuous_lobe (a m : ℝ) : Continuous (lobe a m) := by unfold lobe; fun_prop

lemma lobe_le (hb : Angular b) (hl : Lower b a m) {θ : ℝ} (hθ : θ ∈ Icc 0 π) :
    lobe a m θ ≤ b θ := by
  refine max_le (hb.2 _ hθ) ?_
  by_cases h : θ ∈ Ioc 0 a
  · exact (min_le_left _ _).trans (hl.2.2.2 θ h)
  have hh : min θ (a-θ) ≤ 0 := by
    rcases le_or_gt θ 0 with h0|h0
    · exact (min_le_left _ _).trans h0
    exact (min_le_right _ _).trans (sub_nonpos.mpr (le_of_not_ge fun he => h ⟨h0,he⟩))
  exact (min_le_right _ _).trans (hh.trans (hb.2 _ hθ))

lemma continuous_pair (a m : ℝ) : Continuous (capPair a m) :=
  (continuous_lobe a m).add ((continuous_lobe a m).comp (continuous_const.sub continuous_id))

lemma pair_nonneg (a m θ : ℝ) : 0 ≤ capPair a m θ :=
  add_nonneg (lobe_nonneg ..) (lobe_nonneg ..)

lemma cap_angular (a m : ℝ) : Angular (capPair a m) :=
  ⟨(continuous_pair a m).measurable, fun θ _ => pair_nonneg a m θ⟩

lemma cap_pos (ha : 0 < a) (hm : 0 < m) : 0 < capPair a m (a/2) :=
  add_pos_of_pos_of_nonneg
    (lt_max_of_lt_right (lt_min hm (lt_min (by linarith) (by linarith)))) (lobe_nonneg ..)

lemma cap_even (ha : 0 < a) (ha' : a ≤ π) (hm : 0 < m) : EvenProfile (capPair a m) := by
  refine ⟨fun x => capPair a m (arccos x), (continuous_pair a m).comp continuous_arccos,
    ?_,fun _ => pair_nonneg ..,?_,?_⟩
  · intro x
    simp only [arccos_neg,capPair,sub_sub_cancel,add_comm]
  · have hθ : 0 < a/2 := by linarith
    have hπ : a/2 < π := by linarith
    have ht : a/2 ∈ Icc (0:ℝ) π := ⟨hθ.le,hπ.le⟩
    have h0 := strictAntiOn_cos (left_mem_Icc.mpr pi_pos.le) ht hθ
    have h1 := strictAntiOn_cos ht (right_mem_Icc.mpr pi_pos.le) hπ
    rw [cos_zero] at h0
    rw [cos_pi] at h1
    refine ⟨cos (a/2),⟨h1,h0⟩,?_⟩
    simp only [arccos_cos hθ.le hπ.le]
    exact cap_pos ha hm
  · intro θ hθ
    simp only [arccos_cos hθ.1 hθ.2]

theorem change_swap_neg (i j : Idx n) (hij : i ≠ j) (x : Gas n) (u : V) :
    changePair i j x (-u) = changePair i j x u ∘ Equiv.swap i j := by
  funext k
  rcases eq_or_ne k i with rfl|hi
  · simp [changePair,hij]
  rcases eq_or_ne k j with rfl|hj
  · simp [changePair,hij]
  simp [changePair, Equiv.swap_apply_of_ne_of_ne hi hj,hi,hj]

end Shell

end KacRelaxation
