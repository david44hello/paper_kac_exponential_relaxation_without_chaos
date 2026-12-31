-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.FastProduct

@[expose] public section
noncomputable section
open Real Set MeasureTheory
open scoped ENNReal

namespace KacRelaxation.Fast

variable {I X : Type*} [Fintype I] [DecidableEq I] [MeasurableSpace X] {μ : I → Measure X}
  [∀ i, IsProbabilityMeasure (μ i)] {f g w : (I → X) → ℝ≥0∞} {B : ℝ≥0∞}

/-- The function does not depend on the coordinates in s. -/
def Free (s : Finset I) (f : (I → X) → ℝ≥0∞) : Prop :=
  ∀ x y, (∀ i, i ∉ s → x i = y i) → f x = f y

omit [Fintype I] [∀ i, IsProbabilityMeasure (μ i)] in
lemma avg_free (f : (I → X) → ℝ≥0∞) (s : Finset I) : Free s (avg μ s f) :=
  fun _ _ h => lmarginal_congr μ f h

omit [Fintype I] [MeasurableSpace X] in
lemma Free.mono {s t : Finset I} (h : Free t f) (hst : s ⊆ t) : Free s f :=
  fun x y hxy => h x y fun i hi => hxy i fun h => hi (hst h)

omit [Fintype I] [MeasurableSpace X] in
lemma Free.fill {s : Finset I} (h : Free s f) (x : I → X) (z : s → X) :
    f (Function.updateFinset x s z) = f x :=
  h _ _ fun i hi => by simp [Function.updateFinset,hi]

omit [Fintype I] in
/-- A factor that does not see the averaged coordinates can be taken out. -/
lemma avg_factor {s : Finset I} (hw : Free s w) (hf : Measurable f) (x : I → X) :
    avg μ s (fun y => w y * f y) x = w x * avg μ s f x := by
  change (∫⁻ z, w _ * f _ ∂_) = _
  simp only [hw.fill]
  exact lintegral_const_mul _ (hf.comp measurable_updateFinset)

lemma weight_int (hw : Measurable w) (hf : Measurable f) {s : Finset I} (hws : Free s w) :
    (∫⁻ x, w x * avg μ s f x ∂Measure.pi μ) = ∫⁻ x, w x * f x ∂Measure.pi μ := by
  have hwf : Measurable (fun x => w x * f x) := hw.mul hf
  rw [← avg_int (μ:=μ) hwf s]
  exact lintegral_congr fun x => (avg_factor hws hf x).symm

/-- Exact splitting of a weighted cost through the average over s. -/
lemma split_set (hf : Measurable f) (hB : B ≠ ∞) (hfB : ∀ x, f x ≤ B) {s : Finset I}
    (hg : Measurable g) (hgB : ∀ x, g x ≤ B) (hgs : Free s g) (hw : Measurable w) (hws : Free s w) :
    (∫⁻ x, w x * rel (f x) (g x) ∂Measure.pi μ) =
      (∫⁻ x, w x * rel (f x) (avg μ s f x) ∂Measure.pi μ) +
      ∫⁻ x, w x * rel (avg μ s f x) (g x) ∂Measure.pi μ := by
  have ha : Measurable (avg μ s f) := hf.lmarginal μ
  have h0 := cost_comp hf ha
  have h1 : Measurable (fun x => w x * avg μ s (fun y => rel (f y) (avg μ s f y)) x) :=
    hw.mul (h0.lmarginal μ)
  rw [← weight_int (μ:=μ) hw (cost_comp hf hg) hws,← weight_int (μ:=μ) hw h0 hws,
    ← lintegral_add_left h1]
  refine lintegral_congr fun x => ?_
  rw [← mul_add]
  congr 1
  change (∫⁻ z, rel (f _) (g _) ∂_) = (∫⁻ z, rel (f _) (avg μ s f _) ∂_) + _
  simp only [hgs.fill,(avg_free f s).fill]
  exact rel_split (hf.comp measurable_updateFinset) hB (fun z => hfB _)
    (ne_top_of_le_ne_top hB (hgB x))

lemma weight_cost (hf : Measurable f) (hg : Measurable g) (hB : B ≠ ∞) (hfB : ∀ x, f x ≤ B)
    (hgB : ∀ x, g x ≤ B) {s : Finset I} (hw : Measurable w) (hws : Free s w) :
    (∫⁻ x, w x * rel (avg μ s f x) (avg μ s g x) ∂Measure.pi μ) ≤
      ∫⁻ x, w x * rel (f x) (g x) ∂Measure.pi μ := by
  rw [← weight_int (μ:=μ) hw (cost_comp hf hg) hws]
  exact lintegral_mono fun x => mul_le_mul' le_rfl (avg_cost hf hg hB hfB hgB s x)

/-- Superadditivity for given coordinates K, with a weight that depends on them. -/
theorem super_weighted (hf : Measurable f) (hB : B ≠ ∞) (hfB : ∀ x, f x ≤ B) (K : Finset I)
    (hw : Measurable w) (hwK : Free Kᶜ w) (J : Finset I) (hJK : Disjoint J K) :
    (∑ j ∈ J, ∫⁻ x, w x * rel (avg μ (insert j K)ᶜ f x) (avg μ Kᶜ f x) ∂Measure.pi μ) ≤
      ∫⁻ x, w x * rel (avg μ (J ∪ K)ᶜ f x) (avg μ Kᶜ f x) ∂Measure.pi μ := by
  induction J using Finset.induction_on with
  | empty => simp
  | insert k J hk ih =>
    have hkK : k ∉ K := Finset.disjoint_left.mp hJK (Finset.mem_insert_self k J)
    have hJK' : Disjoint J K := hJK.mono_left (Finset.subset_insert k J)
    rw [Finset.sum_insert hk]
    let S := (insert k J ∪ K)ᶜ
    let h := avg μ S f
    have hh : Measurable h := hf.lmarginal μ
    have hhB : ∀ x, h x ≤ B := avg_le _ hfB
    have hm (s : Finset I) : Measurable (avg μ s f) := hf.lmarginal μ
    have d0 : Disjoint {k} S := by simp [S]
    have u0 : {k} ∪ S = (J ∪ K)ᶜ := by
      ext i
      by_cases hi : i = k <;> simp [S,hi,hk,hkK]
    have e0 : avg μ {k} h = avg μ (J ∪ K)ᶜ f := by
      change avg μ {k} (avg μ S f) = _
      rw [avg_merge hf d0,u0]
    have hs := split_set (μ:=μ) hh hB hhB (s:={k}) (hm Kᶜ) (avg_le _ hfB)
      ((avg_free f Kᶜ).mono (by simp [hkK])) hw (hwK.mono (by simp [hkK]))
    rw [e0] at hs
    change _ ≤ ∫⁻ x, w x * rel (h x) (avg μ Kᶜ f x) ∂Measure.pi μ
    rw [hs]
    refine add_le_add ?_ (ih hJK')
    have hJsub : J ⊆ Kᶜ := fun i hi => by simpa using Finset.disjoint_left.mp hJK' hi
    have hc := weight_cost (μ:=μ) hh (hm (J ∪ K)ᶜ) hB hhB (avg_le _ hfB) (s:=J) hw (hwK.mono hJsub)
    refine le_trans (le_of_eq (lintegral_congr fun x => ?_)) hc
    have d1 : Disjoint J S := Finset.disjoint_left.mpr fun i hi h => by simp [S,hi] at h
    have d2 : Disjoint J (J ∪ K)ᶜ := Finset.disjoint_left.mpr fun i hi h => by simp [hi] at h
    have u1 : J ∪ S = (insert k K)ᶜ := by
      ext i
      by_cases hi : i = k
      · simp [S,hi,hk]
      · by_cases hj : i ∈ J
        · simp [S,hi,hj,Finset.disjoint_left.mp hJK' hj]
        · simp [S,hi,hj]
    have u2 : J ∪ (J ∪ K)ᶜ = Kᶜ := by
      ext i
      by_cases hj : i ∈ J
      · simp [hj,Finset.disjoint_left.mp hJK' hj]
      · simp [hj]
    change _ = w x * rel (avg μ J (avg μ S f) x) (avg μ J (avg μ (J ∪ K)ᶜ f) x)
    rw [avg_merge hf d1,avg_merge hf d2,u1,u2]

/-- The cost of several coordinates is at most the cost against the reference law. -/
theorem super_total (hf : Measurable f) (hB : B ≠ ∞) (hB1 : 1 ≤ B) (hfB : ∀ x, f x ≤ B)
    (K : Finset I) (hw : Measurable w) (hwK : Free Kᶜ w) (J : Finset I) (hJK : Disjoint J K) :
    (∑ j ∈ J, ∫⁻ x, w x * rel (avg μ (insert j K)ᶜ f x) (avg μ Kᶜ f x) ∂Measure.pi μ) ≤
      ∫⁻ x, w x * rel (avg μ (J ∪ K)ᶜ f x) 1 ∂Measure.pi μ := by
  refine (super_weighted hf hB hfB K hw hwK J hJK).trans ?_
  have hJsub : J ⊆ Kᶜ := fun i hi => by simpa using Finset.disjoint_left.mp hJK hi
  have hs := split_set (μ:=μ) (hf.lmarginal μ (s:=(J ∪ K)ᶜ)) hB (avg_le _ hfB) (s:=J)
    (measurable_const (a:=(1:ℝ≥0∞))) (fun _ => hB1) (fun _ _ _ => rfl) hw (hwK.mono hJsub)
  have d2 : Disjoint J (J ∪ K)ᶜ := Finset.disjoint_left.mpr fun i hi h => by simp [hi] at h
  have u2 : J ∪ (J ∪ K)ᶜ = Kᶜ := by
    ext i
    by_cases hj : i ∈ J
    · simp [hj,Finset.disjoint_left.mp hJK hj]
    · simp [hj]
  have e : avg μ J (avg μ (J ∪ K)ᶜ f) = avg μ Kᶜ f := by rw [avg_merge hf d2,u2]
  rw [e] at hs
  rw [hs]
  exact le_self_add

end KacRelaxation.Fast
