-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.FixedLevels

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation

namespace Shell

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {K : ι → Ω → Measure Ω}
  {fast : ι → Set Ω} {q d : ℝ} {S B : Set Ω}

/-- A full resampling kernel is constant on each conditional sphere. -/
structure RefreshLaw (μ : Measure Ω) (Q : Ω → Measure Ω) : Prop where
  prob : ∀ x, IsProbabilityMeasure (Q x)
  meas : ∀ S, MeasurableSet S → Measurable (fun x => (Q x).real S)
  mean : ∀ S, MeasurableSet S → (∫ x, (Q x).real S ∂μ) = μ.real S
  same : ∀ x, ∀ᵐ y ∂Q x, Q y = Q x

lemma resample_int {Q : Ω → Measure Ω} (hl : RefreshLaw μ Q) (hS : MeasurableSet S) :
    Integrable (fun x => (Q x).real S) μ := by
  refine (integrable_const (1:ℝ)).mono' (hl.meas S hS).aestronglyMeasurable ?_
  filter_upwards with x
  let _ := hl.prob x
  rw [Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg]
  exact (measureReal_mono (subset_univ S)).trans_eq probReal_univ

/-- If the resampling orbit hits Z, the ratio bound holds on that orbit.
Integrate over all orbits. No small-angle covering loss is required. -/
theorem one_loss {Q : Ω → Measure Ω} (hl : RefreshLaw μ Q)
    (hd : 0 < d) (hq : 0 ≤ q) {Z : Set Ω} (hZ : MeasurableSet Z)
    (hB : MeasurableSet B) (hz : Z ⊆ S)
    (hstay : ∀ x ∈ Z, d ≤ (Q x).real B) (hlow : ∀ x ∈ Z, (Q x).real S < q) :
    μ.real Z ≤ q/d * μ.real B := by
  have hpoint (x : Ω) : (Q x).real Z ≤ q/d * (Q x).real B := by
    let _ := hl.prob x
    by_cases he : ∃ y ∈ Z, Q y = Q x
    · obtain ⟨y,hy,he⟩ := he
      let _ := hl.prob y
      rw [← he]
      have hq' : q ≤ q/d * (Q y).real B :=
        (div_mul_cancel₀ q hd.ne').symm.le.trans
          (mul_le_mul_of_nonneg_left (hstay y hy) (div_nonneg hq hd.le))
      exact (measureReal_mono hz (measure_ne_top _ _)).trans ((hlow _ hy).le.trans hq')
    · have he' : ∀ᵐ y ∂Q x, y ∉ Z := (hl.same x).mono fun y hy hy' => he ⟨y,hy',hy⟩
      have hz0 : Q x Z = 0 := by simpa [ae_iff] using he'
      rw [measureReal_def,hz0,ENNReal.toReal_zero]
      exact mul_nonneg (div_nonneg hq hd.le) measureReal_nonneg
  rw [← hl.mean Z hZ, ← hl.mean B hB, ← integral_const_mul]
  exact integral_mono (resample_int hl hZ) ((resample_int hl hB).const_mul _) hpoint

def lost (K : ι → Ω → Measure Ω) (fast : ι → Set Ω)
    (S : Set Ω) (q : ℝ) (i : ι) := S ∩ fast i ∩ {x | (K i x).real S < q}

def prune (K : ι → Ω → Measure Ω) (fast : ι → Set Ω)
    (S : Set Ω) (q : ℝ) := S \ ⋃ i, lost K fast S q i

lemma prune_meas (hl : ∀ i, RefreshLaw μ (K i)) (hf : ∀ i, MeasurableSet (fast i))
    (hS : MeasurableSet S) (q : ℝ) : MeasurableSet (prune K fast S q) :=
  hS.diff (MeasurableSet.iUnion (fun i => (hS.inter (hf i)).inter
    (measurableSet_lt ((hl i).meas S hS) measurable_const)))

lemma prune_mem {x : Ω} (hx : x ∈ prune K fast S q) (i : ι) (hi : x ∈ fast i) :
    q ≤ (K i x).real S :=
  le_of_not_gt fun ht => hx.2 (mem_iUnion.mpr ⟨i,⟨hx.1,hi⟩,ht⟩)

theorem prune_loss (hl : ∀ i, RefreshLaw μ (K i)) (hf : ∀ i, MeasurableSet (fast i))
    (hd : 0 < d) (hq : 0 ≤ q) (hS : MeasurableSet S) (hB : MeasurableSet B)
    (hstay : ∀ x ∈ S, ∀ i, x ∈ fast i → d ≤ (K i x).real B) :
    μ.real S ≤ μ.real (prune K fast S q) + Fintype.card ι * (q/d * μ.real B) := by
  have hi (i : ι) : μ.real (lost K fast S q i) ≤ q/d * μ.real B := by
    have hm : MeasurableSet (lost K fast S q i) :=
      (hS.inter (hf i)).inter (measurableSet_lt ((hl i).meas S hS) measurable_const)
    exact one_loss (hl i) hd hq hm hB (S:=S) (fun _ h => h.1.1)
      (fun x h => hstay x h.1.1 i h.1.2) (fun _ h => h.2)
  have hsub : S ⊆ prune K fast S q ∪ ⋃ i, lost K fast S q i := by
    unfold prune
    exact fun x hx => or_iff_not_imp_right.mpr (fun h => ⟨hx,h⟩)
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
    (add_le_add le_rfl ((measureReal_iUnion_fintype_le _).trans ?_)))
  exact (Finset.sum_le_sum (fun i _ => hi i)).trans_eq
    (by simp [Finset.sum_const])

end Shell

end KacRelaxation
