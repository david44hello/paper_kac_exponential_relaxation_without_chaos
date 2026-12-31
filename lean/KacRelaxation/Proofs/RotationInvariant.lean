-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Defs
public import KacRelaxation.Proofs.Pair
public import KacRelaxation.Proofs.UniformWalk

@[expose] public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace KacRelaxation

open ProbabilityTheory

private theorem measurable_turn {n : ℕ} (i j : Idx n) (hne : i ≠ j) (θ : ℝ) :
    Measurable (fun v : Walk n => turn i j v θ) := by
  apply measurable_pi_lambda
  intro k
  by_cases hkj : k = j
  · subst k
    simp [turn] <;> fun_prop
  by_cases hki : k = i
  · subst k
    simp [turn, hne] <;> fun_prop
  simp [turn, hkj, hki] <;> fun_prop

private theorem measurable_walkRadial (n : ℕ) :
    Measurable (walkRadial (n := n)) := by
  unfold walkRadial energy
  fun_prop

private theorem turn_walkRadial {n : ℕ} (i j : Idx n) (hne : i ≠ j) (θ : ℝ) :
    (fun v : Walk n => turn i j v θ) ∘ walkRadial =
      walkRadial ∘ (fun v : Walk n => turn i j v θ) := by
  funext v k
  simp only [Function.comp_apply, walkRadial, walk_energy_turn i j hne]
  by_cases hkj : k = j
  · subst k
    simp [turn, walkRadial] <;> ring
  by_cases hki : k = i
  · subst k
    simp [turn, hne, walkRadial] <;> ring
  simp [turn, hkj, hki, walkRadial]

private theorem turn_dot {n : ℕ} (i j : Idx n) (hne : i ≠ j)
    (x t : Walk n) (θ : ℝ) :
    (∑ k, turn i j x θ k * t k) =
      ∑ k, x k * turn i j t (-θ) k := by
  let s := Finset.univ.erase i
  have hj : j ∈ s := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j⟩
  have split_sum (f : Idx n → ℝ) :
      (∑ k, f k) = (∑ k ∈ s.erase j, f k) + (f j + f i) := by
    rw [← add_assoc, Finset.sum_erase_add _ _ hj]
    exact (Finset.sum_erase_add _ f (Finset.mem_univ i)).symm
  rw [split_sum (fun k => turn i j x θ k * t k),
    split_sum (fun k => x k * turn i j t (-θ) k)]
  apply congrArg₂ (· + ·)
  · apply Finset.sum_congr rfl
    intro k hk
    obtain ⟨hkj, hks⟩ := Finset.mem_erase.mp hk
    have hki := (Finset.mem_erase.mp hks).1
    simp [turn, hkj, hki]
  · simp [turn, hne, Real.cos_neg, Real.sin_neg] <;> ring

private theorem gaussian_one_fourier (a : ℝ) :
    (∫ x : ℝ, Complex.exp (((x * a : ℝ) : ℂ) * Complex.I)
      ∂stdGaussian ℝ) =
      Complex.exp (-((‖a‖ ^ 2 : ℝ) : ℂ) / 2) := by
  calc
    _ = charFun (stdGaussian ℝ) a := by
      simp [charFun_apply, RCLike.inner_apply, mul_comm]
    _ = _ := by
      rw [charFun_stdGaussian] <;>
        simp only [Complex.ofReal_exp, Complex.ofReal_pow, Complex.ofReal_neg,
          Complex.ofReal_div, Complex.ofReal_ofNat] <;>
        congr 1 <;> ring

private theorem walk_gaussian_fourier {n : ℕ} (t : Walk n) :
    (∫ x : Walk n,
      Complex.exp (((∑ k, x k * t k : ℝ) : ℂ) * Complex.I)
        ∂Measure.pi (fun _ : Idx n => stdGaussian ℝ)) =
      Complex.exp (-(energy t : ℂ) / 2) := by
  let f : Idx n → ℝ → ℂ :=
    fun k y => Complex.exp (((y * t k : ℝ) : ℂ) * Complex.I)
  calc
    _ = ∫ x : Walk n, ∏ k, f k (x k)
        ∂Measure.pi (fun _ : Idx n => stdGaussian ℝ) := by
      simp only [f, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
    _ = ∏ k, ∫ y : ℝ, f k y ∂stdGaussian ℝ := by
      first
      | exact integral_fintype_prod_eq_prod f
      | exact integral_fintype_prod_eq_prod _ f
    _ = ∏ k, Complex.exp (-((‖t k‖ ^ 2 : ℝ) : ℂ) / 2) := by
      apply Finset.prod_congr rfl
      intro k _
      exact gaussian_one_fourier (t k)
    _ = _ := by
      simp only [← Complex.exp_sum, ← Finset.sum_div, Finset.sum_neg_distrib,
        energy, Complex.ofReal_sum]

private theorem walk_measure_ext {n : ℕ} {μ ν : Measure (Walk n)}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ t : Walk n,
      (∫ x, Complex.exp (((∑ k, x k * t k : ℝ) : ℂ) * Complex.I) ∂μ) =
        ∫ x, Complex.exp (((∑ k, x k * t k : ℝ) : ℂ) * Complex.I) ∂ν) :
    μ = ν := by
  apply Measure.ext_of_charFunDual
  funext L
  let t : Walk n := fun k => L (Pi.single k (1 : ℝ))
  have hL (x : Walk n) : L x = ∑ k, x k * t k := by
    have hx : (∑ k, x k • (Pi.single k (1 : ℝ) : Walk n)) = x := by
      funext k
      simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite]
    calc
      L x = L (∑ k, x k • (Pi.single k (1 : ℝ) : Walk n)) :=
        congrArg L hx.symm
      _ = _ := by simp only [map_sum, map_smul, smul_eq_mul, t]
  change (∫ x, Complex.exp ((L x : ℂ) * Complex.I) ∂μ) =
    ∫ x, Complex.exp ((L x : ℂ) * Complex.I) ∂ν
  simp_rw [hL]
  exact h t

private theorem walk_gaussian_turn {n : ℕ} (i j : Idx n) (hne : i ≠ j) (θ : ℝ) :
    (Measure.pi (fun _ : Idx n => stdGaussian ℝ)).map
        (fun v : Walk n => turn i j v θ) =
      Measure.pi (fun _ : Idx n => stdGaussian ℝ) := by
  apply walk_measure_ext
  intro t
  have hf : Continuous (fun x : Walk n =>
      Complex.exp (((∑ k, x k * t k : ℝ) : ℂ) * Complex.I)) := by
    fun_prop
  rw [integral_map (measurable_turn i j hne θ).aemeasurable
    hf.aestronglyMeasurable]
  simp_rw [turn_dot i j hne]
  rw [walk_gaussian_fourier (turn i j t (-θ)), walk_gaussian_fourier t,
    walk_energy_turn i j hne]

theorem turn_preserves {n : ℕ} (i j : Idx n) (hne : i ≠ j) (θ : ℝ) :
    MeasurePreserving (fun v : Walk n => turn i j v θ) (σ n) (σ n) := by
  have ht := measurable_turn i j hne θ
  have hr := measurable_walkRadial n
  refine ⟨ht, ?_⟩
  unfold σ
  rw [Measure.map_map ht hr, turn_walkRadial i j hne θ,
    ← Measure.map_map hr ht, walk_gaussian_turn i j hne θ]

theorem angleLaw_probability : IsProbabilityMeasure angleLaw := by
  refine ⟨?_⟩
  rw [angleLaw, Measure.smul_apply, smul_eq_mul,
    Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
    Real.volume_Ico, sub_zero]
  exact ENNReal.inv_mul_cancel
    (ne_of_gt (ENNReal.ofReal_pos.mpr (by positivity))) ENNReal.ofReal_ne_top

end KacRelaxation
