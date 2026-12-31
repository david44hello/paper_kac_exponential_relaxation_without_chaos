-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.FastRel

@[expose] public section
noncomputable section
open Real Set MeasureTheory
open scoped ENNReal

namespace KacRelaxation.Fast

variable {I X : Type*} [Fintype I] [DecidableEq I] [MeasurableSpace X] {μ : I → Measure X}
  [∀ i, IsProbabilityMeasure (μ i)] {f g : (I → X) → ℝ≥0∞} {B : ℝ≥0∞}

/-- Average over the coordinates in s. -/
abbrev avg (μ : I → Measure X) (s : Finset I) (f : (I → X) → ℝ≥0∞) : (I → X) → ℝ≥0∞ :=
  lmarginal μ s f

lemma avg_le (s : Finset I) (hf : ∀ x, f x ≤ B) (x : I → X) : avg μ s f x ≤ B := by
  refine (lintegral_mono fun y => hf _).trans_eq ?_
  simp

lemma avg_univ (hf : Measurable f) (x : I → X) :
    avg μ Finset.univ f x = ∫⁻ y, f y ∂Measure.pi μ := (lintegral_eq_lmarginal_univ x).symm

lemma avg_int (hf : Measurable f) (s : Finset I) :
    (∫⁻ x, avg μ s f x ∂Measure.pi μ) = ∫⁻ x, f x ∂Measure.pi μ := by
  classical
  rcases isEmpty_or_nonempty (I → X) with h | ⟨⟨x⟩⟩
  · rw [lintegral_of_isEmpty,lintegral_of_isEmpty]
  rw [lintegral_eq_lmarginal_univ x,lintegral_eq_lmarginal_univ x (f:=f)]
  have h1 : (Finset.univ : Finset I) = s ∪ sᶜ := (Finset.union_compl s).symm
  have hd : Disjoint sᶜ s := disjoint_compl_left
  have hself : avg μ s (avg μ s f) = avg μ s f := by
    funext y
    have hz (z : ↥s → X) : avg μ s f (Function.updateFinset y s z) = avg μ s f y :=
      lmarginal_congr μ f fun i hi => by simp [Function.updateFinset,hi]
    change (∫⁻ z, avg μ s f (Function.updateFinset y s z) ∂Measure.pi fun i : s => μ i) = _
    simp only [hz,lintegral_const,measure_univ,mul_one]
  have h2 : (Finset.univ : Finset I) = sᶜ ∪ s := by rw [Finset.union_comm,← h1]
  rw [h2,lmarginal_union μ _ (hf.lmarginal μ) hd,lmarginal_union μ f hf hd]
  exact congrFun (congrArg _ hself) x

lemma avg_cost (hf : Measurable f) (hg : Measurable g) (hB : B ≠ ∞) (hfB : ∀ x, f x ≤ B)
    (hgB : ∀ x, g x ≤ B) (s : Finset I) (x : I → X) :
    rel (avg μ s f x) (avg μ s g x) ≤ avg μ s (fun y => rel (f y) (g y)) x := by
  refine rel_average (hf.comp measurable_updateFinset) (hg.comp measurable_updateFinset) ?_ ?_
  · exact ne_top_of_le_ne_top hB (avg_le s hfB x)
  · exact ne_top_of_le_ne_top hB (avg_le s hgB x)

lemma cost_comp (hf : Measurable f) (hg : Measurable g) : Measurable (fun x => rel (f x) (g x)) :=
  rel_meas.comp (hf.prodMk hg)

lemma avg_cost_int (hf : Measurable f) (hg : Measurable g) (hB : B ≠ ∞) (hfB : ∀ x, f x ≤ B)
    (hgB : ∀ x, g x ≤ B) (s : Finset I) :
    (∫⁻ x, rel (avg μ s f x) (avg μ s g x) ∂Measure.pi μ) ≤
      ∫⁻ x, rel (f x) (g x) ∂Measure.pi μ :=
  (lintegral_mono (avg_cost hf hg hB hfB hgB s)).trans_eq (avg_int (cost_comp hf hg) s)

/-- Splitting through the average over one coordinate. -/
lemma split_one (hf : Measurable f) (hB : B ≠ ∞) (hfB : ∀ x, f x ≤ B) (k : I)
    (hg : Measurable g) (hgB : ∀ x, g x ≤ B) (hgk : ∀ x t, g (Function.update x k t) = g x) :
    (∫⁻ x, rel (f x) (g x) ∂Measure.pi μ) =
      (∫⁻ x, rel (f x) (avg μ {k} f x) ∂Measure.pi μ) +
      ∫⁻ x, rel (avg μ {k} f x) (g x) ∂Measure.pi μ := by
  have ha : Measurable (avg μ {k} f) := hf.lmarginal μ
  rw [← avg_int (μ:=μ) (cost_comp hf hg) {k},← avg_int (μ:=μ) (cost_comp hf ha) {k},
    ← lintegral_add_left ((cost_comp hf ha).lmarginal μ)]
  refine lintegral_congr fun x => ?_
  rw [avg,lmarginal_singleton,lmarginal_singleton]
  have h1 (t : X) : avg μ {k} f (Function.update x k t) = avg μ {k} f x :=
    lmarginal_update_of_mem μ (Finset.mem_singleton_self k) f x t
  simp only [hgk,h1]
  have h2 : avg μ {k} f x = ∫⁻ t, f (Function.update x k t) ∂μ k := by
    rw [avg,lmarginal_singleton]
  rw [h2]
  exact rel_split (hf.comp (measurable_update x)) hB (fun t => hfB _)
    (ne_top_of_le_ne_top hB (hgB x))

lemma avg_step (hf : Measurable f) {k : I} {J : Finset I} (hk : k ∉ J) :
    avg μ Jᶜ f = avg μ {k} (avg μ (insert k J)ᶜ f) := by
  have hd : Disjoint {k} (insert k J)ᶜ := by simp
  rw [avg,avg,avg,← lmarginal_union μ f hf hd]
  congr 1
  ext i
  by_cases hi : i = k <;> simp [hi,hk]

lemma avg_merge (hf : Measurable f) {s t : Finset I} (h : Disjoint s t) :
    avg μ s (avg μ t f) = avg μ (s ∪ t) f := (lmarginal_union μ f hf h).symm

/-- One more coordinate: the exact change of the cost. -/
lemma chain_step (hf : Measurable f) (hB : B ≠ ∞) (hfB : ∀ x, f x ≤ B) {k : I} {J : Finset I}
    (hk : k ∉ J) {c : ℝ≥0∞} (hc : c ≤ B) :
    (∫⁻ x, rel (avg μ (insert k J)ᶜ f x) c ∂Measure.pi μ) =
      (∫⁻ x, rel (avg μ (insert k J)ᶜ f x) (avg μ Jᶜ f x) ∂Measure.pi μ) +
      ∫⁻ x, rel (avg μ Jᶜ f x) c ∂Measure.pi μ := by
  rw [avg_step hf hk]
  exact split_one (hf.lmarginal μ) hB (avg_le _ hfB) k measurable_const (fun _ => hc)
    fun _ _ => rfl

/-- The cost with respect to a product is superadditive. -/
theorem super_additive (hf : Measurable f) (hB : B ≠ ∞) (hfB : ∀ x, f x ≤ B) (J : Finset I) :
    (∑ j ∈ J, ∫⁻ x, rel (avg μ {j}ᶜ f x) (∫⁻ y, f y ∂Measure.pi μ) ∂Measure.pi μ) ≤
      ∫⁻ x, rel (avg μ Jᶜ f x) (∫⁻ y, f y ∂Measure.pi μ) ∂Measure.pi μ := by
  have hF : (∫⁻ y, f y ∂Measure.pi μ) ≤ B := (lintegral_mono hfB).trans_eq (by simp)
  induction J using Finset.induction_on with
  | empty => simp
  | insert k J hk ih =>
    rw [Finset.sum_insert hk,chain_step hf hB hfB hk hF]
    refine add_le_add ?_ ih
    have hh : Measurable (avg μ (insert k J)ᶜ f) := hf.lmarginal μ
    have h := avg_cost_int (μ:=μ) hh (hf.lmarginal μ (s:=Jᶜ)) hB (avg_le _ hfB) (avg_le _ hfB) J
    refine le_trans (le_of_eq (lintegral_congr fun x => ?_)) h
    have d1 : Disjoint J (insert k J)ᶜ :=
      Finset.disjoint_left.mpr fun i hi h => by simp [hi] at h
    have d2 : Disjoint J Jᶜ := disjoint_compl_right
    have e1 : J ∪ (insert k J)ᶜ = {k}ᶜ := by
      ext i
      by_cases hi : i = k
      · simp [hi,hk]
      · by_cases hj : i ∈ J <;> simp [hi,hj]
    rw [avg_merge hf d1,avg_merge hf d2,e1,Finset.union_compl,avg_univ hf]

/-- Tensorization: the total cost is at most the sum of the costs of single coordinates. -/
theorem tensor_cost (hf : Measurable f) (hB : B ≠ ∞) (hfB : ∀ x, f x ≤ B) :
    (∫⁻ x, rel (f x) (∫⁻ y, f y ∂Measure.pi μ) ∂Measure.pi μ) ≤
      ∑ i, ∫⁻ x, rel (f x) (avg μ {i} f x) ∂Measure.pi μ := by
  have hF : (∫⁻ y, f y ∂Measure.pi μ) ≤ B := (lintegral_mono hfB).trans_eq (by simp)
  have main (J : Finset I) : (∫⁻ x, rel (avg μ Jᶜ f x) (∫⁻ y, f y ∂Measure.pi μ) ∂Measure.pi μ) ≤
      ∑ i ∈ J, ∫⁻ x, rel (f x) (avg μ {i} f x) ∂Measure.pi μ := by
    induction J using Finset.induction_on with
    | empty =>
      have h (x : I → X) : avg μ (∅:Finset I)ᶜ f x = ∫⁻ y, f y ∂Measure.pi μ := by
        rw [Finset.compl_empty,avg_univ hf]
      simp [h,rel_self]
    | insert k J hk ih =>
      rw [Finset.sum_insert hk,chain_step hf hB hfB hk hF]
      refine add_le_add ?_ ih
      have h := avg_cost_int (μ:=μ) hf (hf.lmarginal μ (s:={k})) hB hfB (avg_le _ hfB)
        (insert k J)ᶜ
      refine le_trans (le_of_eq (lintegral_congr fun x => ?_)) h
      have d1 : Disjoint (insert k J)ᶜ {k} := by simp
      have e1 : (insert k J)ᶜ ∪ {k} = Jᶜ := by
        ext i
        by_cases hi : i = k <;> simp [hi,hk]
      rw [avg_merge hf d1,e1]
  have := main Finset.univ
  simpa using this

/-- A single coordinate against any reference that does not see it. -/
lemma single_cost (hf : Measurable f) (hB : B ≠ ∞) (hfB : ∀ x, f x ≤ B) (k : I)
    (hg : Measurable g) (hgB : ∀ x, g x ≤ B) (hgk : ∀ x t, g (Function.update x k t) = g x) :
    (∫⁻ x, rel (f x) (avg μ {k} f x) ∂Measure.pi μ) ≤ ∫⁻ x, rel (f x) (g x) ∂Measure.pi μ := by
  rw [split_one hf hB hfB k hg hgB hgk]
  exact le_self_add

end KacRelaxation.Fast
