-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.Frame

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation.Sphere

variable {n k : ℕ} {A : Finset (Idx n)} {L B : ℝ} {f : Field n}
  {r : Frame A k} {ν : Measure (Data A)}

theorem reference_meas (A : Finset (Idx n)) : Measurable (reference (A := A)) := by
  unfold reference logReference
  apply Measurable.ite (measurableSet_lt (observed_meas A) measurable_const)
  · have h := observed_meas A
    fun_prop
  · exact measurable_const

theorem reference_nonneg (a : Data A) : 0 ≤ reference a := by
  unfold reference
  split <;> positivity

theorem reference_max (r : Frame A k) (a : Data A) :
    reference a ≤ exp (logConstant (Count n) A.card) := by
  unfold reference
  split
  next h =>
    rw [Real.exp_le_exp, logReference]
    have hn : 0 < Count n := by unfold Count; positivity
    have hlow : 0 < 1 - observed a / Count n := sub_pos.mpr ((div_lt_one hn).mpr h)
    have hu : 1 - observed a / Count n ≤ 1 :=
      sub_le_self _ (div_nonneg (observed_nonneg a) hn.le)
    have hk : 2 ≤ Count k := by unfold Count; norm_cast; omega
    exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos
      (by linarith [r.count]) (Real.log_nonpos hlow.le hu))
  next => positivity

theorem ref_support {a : Data A} (ha : a ∉ cube (√(Count n))) : reference a = 0 := by
  apply if_neg
  intro he
  apply ha
  intro i
  have hh : a i ^ 2 ≤ observed a :=
    Finset.single_le_sum (f := fun j => a j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  rw [Real.le_sqrt (abs_nonneg _) (by unfold Count; positivity), sq_abs]
  exact hh.trans he.le

theorem Polar.absolute (h : Polar r ν) : ν ≪ volume := by
  rw [h.law]
  exact withDensity_absolutelyContinuous _ _

theorem Polar.density (h : Polar r ν) {u : Data A → ℝ} (hi : Integrable u ν) :
    Integrable (fun a => reference a * u a) volume ∧
    (∫ a, reference a * u a) = ∫ a, u a ∂ν := by
  have hm := (reference_meas A).ennreal_ofReal
  have ht : ∀ᵐ a : Data A ∂volume, ENNReal.ofReal (reference a) < ∞ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  rw [h.law] at hi ⊢
  rw [integrable_withDensity_iff_integrable_smul' hm ht] at hi
  rw [integral_withDensity_eq_integral_toReal_smul hm ht]
  simp only [ENNReal.toReal_ofReal (reference_nonneg _), smul_eq_mul] at hi ⊢
  exact ⟨hi,trivial⟩

theorem Polar.project (h : Polar r ν) (hf : Boxed f B) (hd : Density (σ n) f) (L : ℝ) :
    let u := fun a => reference a * avg r (piece L A f) a
    (∃ C, Boxed u C) ∧ Integrable u volume ∧ (∫ a, u a) ≤ 1 ∧
    ∀ a ∉ cube (√(Count n)), u a = 0 := by
  let _ := walk_probability k
  let _ := walk_probability n
  have hb := hf.mask L A
  obtain ⟨hi,he⟩ := h.formula _ hb.meas hb.integrable
  obtain ⟨hint,heq⟩ := h.density hi
  have hs : (∫ a, reference a * avg r (piece L A f) a) ≤ 1 := by
    rw [heq, ← he, ← hd.mass]
    apply integral_mono hb.integrable hf.integrable
    intro x
    by_cases hx : x ∈ selected L A
    · rw [piece, Set.indicator_of_mem hx]
    · rw [piece, Set.indicator_of_notMem hx]
      exact (hf.bound x).1
  refine ⟨⟨exp (logConstant (Count n) A.card) * B,
    (reference_meas A).mul (r.avg_meas hb.meas), fun a => ?_⟩, hint, hs, fun a ha => ?_⟩
  · have hy : avg r (piece L A f) a ∈ Icc 0 B := (hb.precomp (r.fill_meas a)).mean
    exact ⟨mul_nonneg (reference_nonneg a) hy.1,
      mul_le_mul (reference_max r a) hy.2 hy.1 (exp_pos _).le⟩
  · simp only [ref_support ha, zero_mul]

end KacRelaxation.Sphere
