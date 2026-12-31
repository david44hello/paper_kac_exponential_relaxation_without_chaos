-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.PruneOne

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation

namespace Shell

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {K : ι → Ω → Measure Ω}
  {fast : ι → Set Ω} {q d : ℝ} {S B : Set Ω}

def core (K : ι → Ω → Measure Ω) (fast : ι → Set Ω)
    (S : Set Ω) (q : ℝ) : ℕ → Set Ω
  | 0 => S
  | l+1 => prune K fast (core K fast S q l) q

lemma core_subset (K : ι → Ω → Measure Ω) (fast : ι → Set Ω)
    (S : Set Ω) (q : ℝ) (l : ℕ) : core K fast S q l ⊆ S := by
  induction l with
  | zero => exact Subset.rfl
  | succ l ih => exact fun _ h => ih h.1

lemma core_meas (hl : ∀ i, RefreshLaw μ (K i)) (hf : ∀ i, MeasurableSet (fast i))
    (hS : MeasurableSet S) (q : ℝ) (l : ℕ) : MeasurableSet (core K fast S q l) := by
  induction l with
  | zero => exact hS
  | succ l ih => exact prune_meas hl hf ih q

lemma many_loss (hl : ∀ i, RefreshLaw μ (K i)) (hf : ∀ i, MeasurableSet (fast i))
    (hd : 0 < d) (hq : 0 ≤ q) (hS : MeasurableSet S) (hB : MeasurableSet B)
    (hstay : ∀ x ∈ S, ∀ i, x ∈ fast i → d ≤ (K i x).real B) (l : ℕ) :
    μ.real S ≤ μ.real (core K fast S q l) + l * (Fintype.card ι * (q/d * μ.real B)) := by
  induction l with
  | zero => simp [core]
  | succ l ih =>
    have hi := prune_loss hl hf hd hq (core_meas hl hf hS q l) hB
      (fun x hx => hstay x (core_subset K fast S q l hx))
    rw [core,Nat.cast_succ]
    linarith

/-- Lower bound on repeated jumps when a point survives l rounds of pruning.
The extra index can record which vertices have already joined the current tree.
At each step one admissible fast edge suffices. -/
lemma survive {T : Type*} {Y : Set Ω} (hSY : S ⊆ Y)
    (hl : ∀ i, RefreshLaw μ (K i)) (hf : ∀ i, MeasurableSet (fast i))
    (hq : 0 ≤ q) (hS : MeasurableSet S)
    (F : ℕ → T → Ω → ℝ≥0∞)
    (start : ∀ t x, x ∈ S → 1 ≤ F 0 t x)
    (step : ∀ l t x, x ∈ Y → ∃ i, x ∈ fast i ∧ ∃ t',
      (∫⁻ y, F l t' y ∂K i x) ≤ F (l+1) t x)
    (l : ℕ) (t : T) (x : Ω) (hx : x ∈ core K fast S q l) :
    ENNReal.ofReal (q^l) ≤ F l t x := by
  induction l generalizing x t with
  | zero => simpa using start t x hx
  | succ l ih =>
    obtain ⟨i,hi,t',hle⟩ := step l t x (hSY (core_subset K fast S q _ hx))
    have hm := prune_mem (S:=core K fast S q l) hx i hi
    have hle' : ENNReal.ofReal q ≤ K i x (core K fast S q l) :=
      (ENNReal.ofReal_le_ofReal hm).trans ENNReal.ofReal_toReal_le
    rw [pow_succ,ENNReal.ofReal_mul (pow_nonneg hq _)]
    calc
      _ ≤ ENNReal.ofReal (q^l) * K i x (core K fast S q l) := mul_le_mul_right hle' _
      _ = ∫⁻ _ in core K fast S q l, ENNReal.ofReal (q^l) ∂K i x :=
        (setLIntegral_const ..).symm
      _ ≤ ∫⁻ y in core K fast S q l, F l t' y ∂K i x := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (core_meas hl hf hS q l)] with y hy
        exact ih t' y hy
      _ ≤ _ := (setLIntegral_le_lintegral _ _).trans hle

end Shell

end KacRelaxation
