-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Projection
public import KacRelaxation.Proofs.SlowSum

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation.Sphere

variable {n k : ℕ} {A : Finset (Idx n)}

theorem readout_meas (A : Finset (Idx n)) : Measurable (readout A) :=
  measurable_pi_lambda fun i => measurable_pi_apply i.val

theorem observed_meas (A : Finset (Idx n)) : Measurable (observed (A := A)) := by
  unfold observed
  fun_prop

theorem observed_nonneg (a : Data A) : 0 ≤ observed a :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem observed_readout (v : Walk n) (A : Finset (Idx n)) :
    observed (readout A v) = load A v := by
  rw [observed, Finset.univ_eq_attach]
  exact Finset.sum_attach A (fun i => v i ^ 2)

namespace Frame
variable (r : Frame A k)

theorem fill_joint (r : Frame A k) : Measurable (fun z : Data A × Walk k => fill r z.1 z.2) := by
  apply measurable_pi_lambda
  intro i
  by_cases hi : i ∈ A
  · simp only [fill, dif_pos hi]
    exact (measurable_pi_apply _).comp measurable_fst
  · simp only [fill, dif_neg hi, variance]
    exact (((measurable_const.sub ((observed_meas A).comp measurable_fst)).div_const _).sqrt).mul
      ((measurable_pi_apply _).comp measurable_snd)

theorem fill_meas (r : Frame A k) (a : Data A) : Measurable (fill r a) := by
  apply measurable_pi_lambda
  intro i
  by_cases hi : i ∈ A
  · simp only [fill, dif_pos hi]
    exact measurable_const
  · simp only [fill, dif_neg hi]
    exact measurable_const.mul (measurable_pi_apply _)

theorem avg_meas (r : Frame A k) {g : Field n} (hg : Measurable g) :
    Measurable (avg r g) := by
  let _ := walk_probability k
  exact ((hg.comp r.fill_joint).stronglyMeasurable.integral_prod_right' (ν := σ k)).measurable

theorem fill_at (a : Data A) (y : Walk k) (i : Idx k) :
    fill r a y (r.inc i) = √(variance k a) * y i := by
  simp only [fill, dif_neg (r.outside i), r.left]

theorem read_fill (a : Data A) (y : Walk k) : readout A (fill r a y) = a := by
  funext i
  simp only [readout, fill, dif_pos i.property]

theorem load_fill (a : Data A) (y : Walk k) : load A (fill r a y) = observed a := by
  rw [← observed_readout, read_fill]

theorem count (r : Frame A k) : Count k + A.card = Count n := by
  unfold Count
  exact_mod_cast r.size

def edge (r : Frame A k) (e : Edge k) : Edge n :=
  ⟨r.inc e.1, r.inc e.2.val, Finset.mem_Ioi.mpr
    (r.inc.strictMono (Finset.mem_Ioi.mp e.2.property))⟩

theorem edge_eligible (e : Edge k) : eligible A (r.edge e) :=
  ⟨r.outside _, r.outside _⟩

theorem edge_injective (r : Frame A k) : Function.Injective r.edge := by
  rintro ⟨i, j, hij⟩ ⟨l, m, hlm⟩ h
  have h₁ := r.inc.injective (show r.inc i = r.inc l from congrArg Sigma.fst h)
  have h₂ := r.inc.injective (show r.inc j = r.inc m from
    congrArg (fun e : Edge n => e.2.val) h)
  subst l m
  rfl

theorem rotate (e : Edge k) (a : Data A) (y : Walk k) (θ : ℝ) :
    fill r a (turn e.1 e.2.val y θ) =
      turn (r.inc e.1) (r.inc e.2.val) (fill r a y) θ := by
  have hne := (Finset.mem_Ioi.mp e.2.property).ne
  funext j
  by_cases hj : j ∈ A
  · have ha : j ≠ r.inc e.1 := fun h => r.outside _ (h ▸ hj)
    have hb : j ≠ r.inc e.2.val := fun h => r.outside _ (h ▸ hj)
    simp only [turn, Function.update_of_ne ha, Function.update_of_ne hb, fill, dif_pos hj]
  · rw [← r.right j hj, r.fill_at]
    by_cases hi : r.back j = e.1
    · rw [hi]
      simp only [turn, Function.update_of_ne hne, Function.update_of_ne (r.inc.injective.ne hne),
        Function.update_self, r.fill_at]
      ring
    by_cases hj' : r.back j = e.2.val
    · rw [hj']
      simp only [turn, Function.update_self, r.fill_at]
      ring
    simp only [turn, Function.update_of_ne hi, Function.update_of_ne hj',
      Function.update_of_ne (r.inc.injective.ne hi), Function.update_of_ne (r.inc.injective.ne hj'),
      r.fill_at]

theorem gap_fill (e : Edge k) (a : Data A) (g : Field n) (y : Walk k) :
    defect e (fun z => g (fill r a z)) y = defect (r.edge e) g (fill r a y) := by
  simp only [defect, circle, r.rotate, edge]

end Frame

end KacRelaxation.Sphere
