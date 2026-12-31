-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.EntropyBasic
public import KacRelaxation.Proofs.FourShell
public import KacRelaxation.Proofs.GasReference

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation

variable {n : ℕ} {f : Gas n → ℝ}

lemma outside_le (n : ℕ) : outsideTriple n ≤ (inferInstance : MeasurableSpace (Gas n)) := by
  unfold outsideTriple
  exact Measurable.comap_le (by fun_prop)

lemma entropyField_meas (f : Gas n → ℝ) : Measurable (entropyField f) := by
  unfold entropyField
  dsimp only
  have h := (stronglyMeasurable_condExp (μ:=πN n) (m:=outsideTriple n) (f:=f)).measurable.mono
    (outside_le n) le_rfl
  exact Measurable.sub ((stronglyMeasurable_condExp.measurable).mono (outside_le n) le_rfl)
    (h.mul (measurable_log.comp h))

lemma entropyField_nonneg (hf : Density (πN n) f) (hb : Bdd (πN n) f) :
    ∀ᵐ x ∂πN n, 0 ≤ entropyField f x := by
  letI := gas_probability n
  have h := ConvexOn.map_condExp_le (outside_le n) Real.convexOn_mul_log
    Real.continuous_mul_log.continuousOn.lowerSemicontinuousOn
    (show ∀ᵐ x ∂πN n, f x ∈ Ici 0 from hf.nonneg)
    isClosed_Ici (density_integrable hf) (finite_of_bdd hf hb)
  filter_upwards [h] with x hx
  exact sub_nonneg.mpr hx

lemma entropyField_le (hf : Density (πN n) f) {B : ℝ} (hB : ∀ᵐ x ∂πN n, f x ≤ B) :
    ∀ᵐ x ∂πN n, entropyField f x ≤ B^2+1 := by
  have hb : ∀ᵐ x ∂πN n, f x * log (f x) ≤ B^2 := by
    filter_upwards [hf.nonneg,hB] with x hx hbx
    rcases hx.eq_or_lt with h | h
    · rw [← h, zero_mul]
      exact sq_nonneg _
    · nlinarith [log_le_sub_one_of_pos h, mul_le_mul_of_nonneg_left
        (log_le_sub_one_of_pos h) hx]
  have hu := condExp_le_nonneg_const (m:=outsideTriple n) (μ:=πN n)
    (f:=fun x => f x * log (f x)) (sq_nonneg B) hb
  have hl := condExp_nonneg (m:=outsideTriple n) (μ:=πN n) (f:=f) hf.nonneg
  filter_upwards [hu,hl] with x hx hx'
  unfold entropyField
  dsimp only
  change 0 ≤ (πN n)[f | outsideTriple n] x at hx'
  linarith [Real.self_sub_one_le_mul_log hx']

theorem weighted_field_int (hf : Density (πN n) f) (hb : Bdd (πN n) f)
    {w : Gas n → ℝ} (hw : Measurable w) {B : ℝ}
    (hwB : ∀ᵐ x ∂πN n, 0 ≤ w x ∧ w x ≤ B) :
    Integrable (fun x => w x * entropyField f x) (πN n) := by
  letI := gas_probability n
  obtain ⟨M,hM⟩ := hb
  refine (integrable_const (B*(M^2+1))).mono' (hw.mul (entropyField_meas f)).aestronglyMeasurable ?_
  filter_upwards [hwB, entropyField_nonneg hf ⟨M,hM⟩, entropyField_le hf hM] with x hwx hx hx'
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hwx.1 hx)]
  exact mul_le_mul hwx.2 hx' hx (hwx.1.trans hwx.2)

theorem four_weight_int (hf : Density (πN n) f) (hb : Bdd (πN n) f)
    {γ : ℝ} (hγ : 0 ≤ γ) (j : Idx n) :
    Integrable (fun x => fourEnergy x j ^ (γ/2) * entropyField f x) (πN n) := by
  apply weighted_field_int hf hb (B := (48*Count n)^(γ/2))
  · unfold fourEnergy tripleEnergy tripleMean
    fun_prop
  filter_upwards [gas_shell n] with x hx
  obtain ⟨ha,_,h,_⟩ := four_shell x hx.1 hx.2
  have h0 := ha.trans (h j).1
  exact ⟨rpow_nonneg h0 _, rpow_le_rpow h0 (h j).2 (by linarith)⟩

end KacRelaxation
