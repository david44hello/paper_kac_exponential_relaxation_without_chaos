-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Defs

@[expose] public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace KacRelaxation

open ProbabilityTheory

private theorem walkRadial_measurable (n : ℕ) :
    Measurable (walkRadial (n := n)) := by
  unfold walkRadial energy
  apply measurable_pi_lambda
  intro i
  fun_prop

private theorem walk_pi_zero {ι : Type} [Fintype ι] (i : ι)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ ({0} : Set ℝ) = 0) :
    Measure.pi (fun _ : ι => μ)
      (Set.univ.pi (fun _ : ι => ({0} : Set ℝ))) = 0 := by
  rw [Measure.pi_pi]
  exact Finset.prod_eq_zero (Finset.mem_univ i) hμ

private theorem walk_stdGaussian_zero :
    stdGaussian ℝ ({0} : Set ℝ) = 0 := by
  have hg : gaussianReal 0 1 ({0} : Set ℝ) = 0 := by
    simp [gaussianReal, withDensity_apply, measurableSet_singleton]
  first
  | simp [hg] <;> done
  | rw [stdGaussian, Measure.map_apply _ (measurableSet_singleton _)]
    · let i₀ : Fin (Module.finrank ℝ ℝ) := ⟨0, by simp⟩
      refine measure_mono_null ?_ (walk_pi_zero i₀ _ hg)
      intro x hx i _
      exact (Fintype.linearIndependent_iff.mp
        (stdOrthonormalBasis ℝ ℝ).orthonormal.linearIndependent) x hx i
    · fun_prop

private theorem walk_energy_pos (n : ℕ) :
    ∀ᵐ x ∂Measure.pi (fun _ : Idx n => stdGaussian ℝ), 0 < energy x := by
  have hnull :
      Measure.pi (fun _ : Idx n => stdGaussian ℝ)
        (Set.univ.pi (fun _ : Idx n => ({0} : Set ℝ))) = 0 :=
    walk_pi_zero (0 : Idx n) _ walk_stdGaussian_zero
  rw [ae_iff]
  refine measure_mono_null ?_ hnull
  intro x hx i _
  change ¬ 0 < energy x at hx
  change x i = 0
  by_contra hi
  apply hx
  unfold energy
  exact lt_of_lt_of_le (pow_pos (norm_pos_iff.mpr hi) 2)
    (Finset.single_le_sum (f := fun j => ‖x j‖ ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i))

private theorem walkRadial_energy {n : ℕ} (x : Walk n) (hx : 0 < energy x) :
    energy (walkRadial x) = Count n := by
  calc
    energy (walkRadial x) =
        (√(Count n) / √(energy x)) ^ 2 * energy x := by
      simp only [energy, walkRadial, norm_mul, mul_pow, Real.norm_eq_abs,
        sq_abs, Finset.mul_sum]
    _ = Count n := by
      rw [div_pow, Real.sq_sqrt (show 0 ≤ Count n by unfold Count; positivity),
        Real.sq_sqrt hx.le, div_mul_cancel₀ _ hx.ne']

theorem walk_probability (n : ℕ) : IsProbabilityMeasure (σ n) := by
  unfold σ
  refine ⟨?_⟩
  rw [Measure.map_apply (walkRadial_measurable n) MeasurableSet.univ,
    Set.preimage_univ, measure_univ]

theorem walk_shell (n : ℕ) : ∀ᵐ x ∂σ n, energy x = Count n := by
  have hc : Continuous (fun x : Walk n => energy x) := by
    unfold energy
    fun_prop
  have hs : MeasurableSet {x : Walk n | energy x = Count n} :=
    (isClosed_eq hc continuous_const).measurableSet
  unfold σ
  rw [ae_map_iff (walkRadial_measurable n).aemeasurable hs]
  filter_upwards [walk_energy_pos n] with x hx
  exact walkRadial_energy x hx

private theorem walk_gaussian_permute {n : ℕ} (e : Equiv.Perm (Idx n)) :
    MeasurePreserving (fun v : Walk n => v ∘ e)
      (Measure.pi (fun _ : Idx n => stdGaussian ℝ))
      (Measure.pi (fun _ : Idx n => stdGaussian ℝ)) := by
  have hp : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ : Idx n => ℝ) e)
      (Measure.pi (fun _ : Idx n => stdGaussian ℝ))
      (Measure.pi (fun _ : Idx n => stdGaussian ℝ)) := by
    exact measurePreserving_piCongrLeft
      (α := fun _ : Idx n => ℝ) (m := fun _ => inferInstance)
      (fun _ : Idx n => stdGaussian ℝ) e
  exact hp.symm

private theorem walkRadial_permute {n : ℕ} (e : Equiv.Perm (Idx n)) :
    (fun v : Walk n => v ∘ e) ∘ walkRadial =
      walkRadial ∘ (fun v : Walk n => v ∘ e) := by
  funext x i
  have he : energy (x ∘ e) = energy x := by
    unfold energy
    exact Equiv.sum_comp e (fun j => ‖x j‖ ^ 2)
  change √(Count n) / √(energy x) * x (e i) =
    √(Count n) / √(energy (x ∘ e)) * x (e i)
  rw [he]

theorem walk_permute {n : ℕ} (e : Equiv.Perm (Idx n)) :
    MeasurePreserving (fun v : Walk n => v ∘ e) (σ n) (σ n) := by
  have hp := walk_gaussian_permute e
  refine ⟨hp.measurable, ?_⟩
  unfold σ
  rw [Measure.map_map hp.measurable (walkRadial_measurable n),
    walkRadial_permute e,
    ← Measure.map_map (walkRadial_measurable n) hp.measurable,
    hp.map_eq]

end KacRelaxation
