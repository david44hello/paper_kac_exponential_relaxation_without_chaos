-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.FastEdge

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation

namespace Shell

variable {n : ℕ} {γ a m : ℝ} {b : Kernel} {f : Gas n → ℝ}

open scoped Classical

def words : ℕ → Cut n → Finset (List (Label n))
  | 0, _ => {[]}
  | l+1, I => (choices I).biUnion fun e =>
      (words l (grow I e)).image (List.cons e)

def arrival (S : Set (Gas n)) : List (Label n) → Gas n → ℝ≥0∞
  | [] => S.indicator (fun _ => 1)
  | e :: w => fun x => ∫⁻ y, arrival S w y ∂resampling e x

def total (S : Set (Gas n)) (l : ℕ) (I : Cut n) (x : Gas n) : ℝ≥0∞ :=
  ∑ w ∈ words l I, arrival S w x

lemma arrival_meas {S : Set (Gas n)} (hs : MeasurableSet S) (w : List (Label n)) :
    Measurable (arrival S w) := by
  let _ := angle_probability
  induction w with
  | nil => exact measurable_const.indicator hs
  | cons e w ih =>
    rw [arrival]
    simp_rw [resampling,resample,lintegral_map ih (change_meas _ _ _)]
    exact (ih.comp (gas_change_meas (e 0) (e 1))).lintegral_prod_right'

lemma total_step {S : Set (Gas n)} (hs : MeasurableSet S) (l : ℕ) (I : Cut n)
    (x : Gas n) (e : Label n) (he : e ∈ choices I) :
    (∫⁻ y, total S l (grow I e) y ∂resampling e x) ≤ total S (l+1) I x := by
  have hi : Function.Injective (List.cons e) := by
    intro u v h
    exact (List.cons.inj h).2
  have hsub : (words l (grow I e)).image (List.cons e) ⊆ words (l+1) I := by
    rw [words]
    exact fun w hw => Finset.mem_biUnion.mpr ⟨e,he,hw⟩
  unfold total
  rw [lintegral_finsetSum _ (fun w _ => arrival_meas hs w)]
  calc
    _ = ∑ w ∈ (words l (grow I e)).image (List.cons e), arrival S w x := by
      rw [Finset.sum_image hi.injOn]
      rfl
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => bot_le)

lemma total_upper {l : ℕ} (hl : 0 < l) {C δ : ℝ} (hC : 0 < C)
    (I : Cut n) (S : Set (Gas n)) (x : Gas n)
    (hu : ∀ w ∈ words l I, arrival S w x ≤ ENNReal.ofReal ((C*(πN n).real S ^ δ)^l)) :
    total S l I x ≤ ENNReal.ofReal
      ((((words l I).card + 1:ℝ)*C*(πN n).real S ^ δ)^l) := by
  have hz : 0 ≤ C*(πN n).real S ^ δ :=
    mul_nonneg hC.le (rpow_nonneg measureReal_nonneg _)
  let r := ((words l I).card:ℝ)
  have hr : 0 ≤ r := Nat.cast_nonneg _
  have hp : r ≤ (r+1)^l :=
    (show r ≤ r+1 by linarith).trans (le_self_pow₀ (by linarith) hl.ne')
  refine (Finset.sum_le_sum hu).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul, mul_assoc (↑(words l I).card + 1:ℝ),
    mul_pow (↑(words l I).card + 1:ℝ),
    ENNReal.ofReal_mul (by positivity)]
  apply mul_le_mul_left
  simpa [r] using ENNReal.ofReal_le_ofReal hp

/-- A finite list of fixed collision sequences suffices. The constants and
exponent may depend on the size. Starting state and target set are arbitrary. -/
def WordEstimate (n : ℕ) :=
  ∃ (l : ℕ) (C δ : ℝ), 0 < l ∧ 0 < C ∧ 0 < δ ∧ δ < 1 ∧
    ∀ S : Set (Gas n), MeasurableSet S → S ⊆ shellSet n → ∀ x ∈ shellSet n,
      ∀ w ∈ words l (seed n), arrival S w x ≤ ENNReal.ofReal ((C*(πN n).real S ^ δ)^l)

theorem spread_of_words (hw : WordEstimate n) : GasSpread n := by
  obtain ⟨l,C,δ,hl,hC,hδ,hδ',hu⟩ := hw
  refine ⟨Cut n,l,((words l (seed n)).card + 1:ℝ)*C,δ,hl,by positivity,hδ,hδ',?_⟩
  intro S hs hS
  refine ⟨seed n,total S,?_,?_,?_⟩
  · intro I x hx
    simp [total,words,arrival,hx]
  · intro j I x hx
    obtain ⟨e,he,hf⟩ := fast_edge x hx I
    exact ⟨e,hf,grow I e,total_step hs j I x e he⟩
  · intro x hx
    exact total_upper hl hC _ _ _ (hu S hs hS x hx)

end Shell

end KacRelaxation
