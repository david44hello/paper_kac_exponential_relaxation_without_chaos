-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section
open Real Set MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KacRelaxation.Tell

private lemma neg_three_halves (x : ℝ) (hx : 0 < x) :
    x ^ (-(3/2) : ℝ) = ((√x) ^ 3)⁻¹ := by
  rw [Real.rpow_neg hx.le, Real.sqrt_eq_rpow]
  rw [show (3/2 : ℝ) = 1/2 + 1/2 + 1/2 by ring,
    Real.rpow_add hx, Real.rpow_add hx]
  congr 1
  ring

private lemma three_gaussianPDF (x : Fin 3 → ℝ) :
    (∏ i, gaussianPDF 0 1 (x i)) =
      ENNReal.ofReal ((2*π)^(-(3/2):ℝ) *
        exp (-‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin 3))‖^2/2)) := by
  have hp (y : ℝ) : gaussianPDF 0 1 y =
      ENNReal.ofReal ((√(2*π))⁻¹ * exp (-y^2/2)) := by
    simp [gaussianPDF, gaussianPDFReal]
  have hsq : ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin 3))‖ ^ 2 =
      ∑ i, x i ^ 2 := by
    exact EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 x)
  rw [Fin.prod_univ_three, hp, hp, hp, hsq, Fin.sum_univ_three]
  rw [← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  rw [neg_three_halves (2*π) (by positivity), ← inv_pow]
  rw [show -(x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) / 2 =
      -x 0 ^ 2 / 2 + -x 1 ^ 2 / 2 + -x 2 ^ 2 / 2 by ring,
    Real.exp_add, Real.exp_add]
  congr 1
  ring

private lemma lintegral_pair_mul {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SigmaFinite μ] [SigmaFinite ν]
    {f : α → ℝ≥0∞} {g : β → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ p : α × β, f p.1 * g p.2 ∂μ.prod ν) =
      (∫⁻ x, f x ∂μ) * (∫⁻ y, g y ∂ν) := by
  have hfg : Measurable (fun p : α × β => f p.1 * g p.2) :=
    (hf.comp measurable_fst).mul (hg.comp measurable_snd)
  rw [lintegral_prod _ hfg.aemeasurable, ← lintegral_mul_const _ hf]
  apply lintegral_congr_ae
  filter_upwards with x
  exact lintegral_const_mul (f x) hg

private lemma pi_density_three (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (f : ℝ → ℝ≥0∞) (hf : Measurable f)
    (hμ : μ = volume.withDensity f) :
    Measure.pi (fun _ : Fin 3 => μ) =
      (volume : Measure (Fin 3 → ℝ)).withDensity
        (fun x => ∏ i, f (x i)) := by
  let e : (ℝ × ℝ) × ℝ → Fin 3 → ℝ :=
    fun p => ![p.1.1, p.1.2, p.2]
  have he : Measurable e := by
    apply measurable_pi_lambda
    intro i
    fin_cases i
    · exact measurable_fst.comp measurable_fst
    · exact measurable_snd.comp measurable_fst
    · exact measurable_snd
  have hmem (s : Fin 3 → Set ℝ) (x : Fin 3 → ℝ) :
      x ∈ Set.pi univ s ↔
        (x 0 ∈ s 0 ∧ x 1 ∈ s 1) ∧ x 2 ∈ s 2 := by
    constructor
    · intro hx
      exact ⟨⟨hx 0 (mem_univ _), hx 1 (mem_univ _)⟩,
        hx 2 (mem_univ _)⟩
    · rintro ⟨⟨h₀, h₁⟩, h₂⟩ i _
      fin_cases i
      · exact h₀
      · exact h₁
      · exact h₂
  have hbox (s : Fin 3 → Set ℝ) :
      e ⁻¹' Set.pi univ s = (s 0 ×ˢ s 1) ×ˢ s 2 := by
    exact Set.ext fun p => hmem s (e p)
  have hvol :
      Measure.map e (((volume : Measure ℝ).prod volume).prod volume) =
        (volume : Measure (Fin 3 → ℝ)) := by
    change _ = Measure.pi (fun _ : Fin 3 => (volume : Measure ℝ))
    first
    | apply Measure.pi_eq (μ := fun _ : Fin 3 => (volume : Measure ℝ))
    | symm
      apply Measure.pi_eq (μ := fun _ : Fin 3 => (volume : Measure ℝ))
    intro s hs
    rw [Measure.map_apply he (MeasurableSet.univ_pi hs), hbox,
      Measure.prod_prod, Measure.prod_prod, Fin.prod_univ_three]
  first
  | apply Measure.pi_eq (μ := fun _ : Fin 3 => μ)
  | symm
    apply Measure.pi_eq (μ := fun _ : Fin 3 => μ)
  intro s hs
  have hS : MeasurableSet (Set.pi univ s) := MeasurableSet.univ_pi hs
  let g : Fin 3 → ℝ → ℝ≥0∞ := fun i => (s i).indicator f
  have hg (i : Fin 3) : Measurable (g i) := hf.indicator (hs i)
  have hG : Measurable
      (fun x : Fin 3 → ℝ => g 0 (x 0) * g 1 (x 1) * g 2 (x 2)) :=
    (((hg 0).comp (measurable_pi_apply 0)).mul
      ((hg 1).comp (measurable_pi_apply 1))).mul
        ((hg 2).comp (measurable_pi_apply 2))
  have hind :
      (Set.pi univ s).indicator (fun x : Fin 3 → ℝ => ∏ i, f (x i)) =
        (fun x => g 0 (x 0) * g 1 (x 1) * g 2 (x 2)) := by
    funext x
    by_cases h₀ : x 0 ∈ s 0 <;>
      by_cases h₁ : x 1 ∈ s 1 <;>
      by_cases h₂ : x 2 ∈ s 2 <;>
      simp [Set.indicator, hmem, g, h₀, h₁, h₂, Fin.prod_univ_three]
  rw [withDensity_apply _ hS, ← lintegral_indicator hS, hind,
    ← hvol, lintegral_map hG he, Fin.prod_univ_three, hμ,
    withDensity_apply _ (hs 0), withDensity_apply _ (hs 1),
    withDensity_apply _ (hs 2), ← lintegral_indicator (hs 0),
    ← lintegral_indicator (hs 1), ← lintegral_indicator (hs 2)]
  have hg01 : Measurable (fun p : ℝ × ℝ => g 0 p.1 * g 1 p.2) :=
    ((hg 0).comp measurable_fst).mul ((hg 1).comp measurable_snd)
  have hp := lintegral_pair_mul
    (μ := (volume : Measure ℝ).prod volume) (ν := volume) hg01 (hg 2)
  rw [lintegral_pair_mul (μ := volume) (ν := volume) (hg 0) (hg 1)] at hp
  exact hp

private lemma toLp_preserves_volume_three :
    MeasurePreserving
      (WithLp.toLp 2 : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3))
      volume volume := by
  exact PiLp.volume_preserving_toLp (ι := Fin 3)

private lemma map_density_of_preserving {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {e : α → β}
    (he : MeasurePreserving e μ ν)
    (g : β → ℝ≥0∞) (hg : Measurable g) :
    Measure.map e (μ.withDensity (fun x => g (e x))) =
      ν.withDensity g := by
  ext s hs
  rw [Measure.map_apply he.measurable hs,
    withDensity_apply _ (he.measurable hs), withDensity_apply _ hs,
    ← lintegral_indicator (he.measurable hs), ← lintegral_indicator hs,
    ← he.map_eq, lintegral_map (hg.indicator hs) he.measurable]
  apply lintegral_congr_ae
  filter_upwards with x
  by_cases hx : e x ∈ s <;> simp [hx]

open MeasureTheory.Measure in
private lemma scale_integral_three (c : ℝ) (hc : 0 < c)
    (f : EuclideanSpace ℝ (Fin 3) → ℝ) :
    (∫ v : EuclideanSpace ℝ (Fin 3), f (c • v)) =
      (c ^ 3)⁻¹ * (∫ v, f v) := by
  simpa [smul_eq_mul, inv_pow, finrank_euclideanSpace] using
    (integral_comp_smul_of_nonneg (μ := volume) f c (hR := hc.le))

private lemma normal_mass_of_density
    (μ : Measure (EuclideanSpace ℝ (Fin 3))) [IsProbabilityMeasure μ]
    (hd : μ = volume.withDensity
      (fun v => ENNReal.ofReal ((2*π)^(-(3/2):ℝ)*exp (-‖v‖^2/2))))
    (a : ℝ) (ha : -1/2 < a) :
    (∫ v, exp (-a*‖v‖^2) ∂μ) = (1+2*a)^(-(3/2):ℝ) := by
  let f : EuclideanSpace ℝ (Fin 3) → ℝ :=
    fun v => (2*π)^(-(3/2):ℝ)*exp (-‖v‖^2/2)
  have hf : Measurable (fun v => ENNReal.ofReal (f v)) := by
    unfold f
    fun_prop
  have hf0 (v : EuclideanSpace ℝ (Fin 3)) : 0 ≤ f v := by
    unfold f
    positivity
  have hd' : μ = volume.withDensity (fun v => ENNReal.ofReal (f v)) := hd
  have hint (g : EuclideanSpace ℝ (Fin 3) → ℝ) :
      (∫ v, g v ∂μ) = ∫ v, f v * g v := by
    rw [hd', integral_withDensity_eq_integral_toReal_smul hf (by simp)]
    apply integral_congr_ae
    filter_upwards with v
    rw [ENNReal.toReal_ofReal (hf0 v), smul_eq_mul]
  have hone : (∫ v, f v) = 1 := by
    simpa using (hint (fun _ => 1)).symm
  have hb : 0 < 1 + 2*a := by linarith
  have hs := scale_integral_three (√(1+2*a)) (Real.sqrt_pos.2 hb) f
  rw [hone, mul_one, ← neg_three_halves _ hb] at hs
  rw [hint, ← hs]
  apply integral_congr_ae
  filter_upwards with v
  dsimp only [f]
  rw [mul_assoc, ← Real.exp_add, norm_smul,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt hb.le]
  congr 2
  ring

private lemma exp_integral_derivative {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (X : Ω → ℝ) (hX : Measurable X)
    (hX0 : ∀ ω, 0 ≤ X ω) {t b : ℝ} (ht : t < b)
    (hi : ∀ u : ℝ, u < b → Integrable (fun ω => exp (u * X ω)) μ) :
    Integrable (fun ω => exp (t * X ω) * X ω) μ ∧
      HasDerivAt (fun u : ℝ => ∫ ω, exp (u * X ω) ∂μ)
        (∫ ω, exp (t * X ω) * X ω ∂μ) t := by
  obtain ⟨c, htc, hcb⟩ := exists_between ht
  obtain ⟨d, hcd, hdb⟩ := exists_between hcb
  have hdc : 0 < d - c := sub_pos.mpr hcd
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun u ω => exp (u * X ω))
    (F' := fun u ω => exp (u * X ω) * X ω)
    (bound := fun ω => (d - c)⁻¹ * exp (d * X ω))
    (Iio_mem_nhds htc) ?_ (hi t ht) ?_ ?_
    ((hi d hdb).const_mul _) ?_
  · filter_upwards [Iio_mem_nhds ht] with u hu
    exact (hi u hu).aestronglyMeasurable
  · apply Measurable.aestronglyMeasurable
    fun_prop
  · filter_upwards with ω
    intro u hu
    change u < c at hu
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (hX0 ω)),
      le_inv_mul_iff₀ hdc]
    calc
      (d - c) * (exp (u * X ω) * X ω) =
          exp (u * X ω) * ((d - c) * X ω) := by ring
      _ ≤ exp (u * X ω) * exp ((d - u) * X ω) := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        have hle := mul_le_mul_of_nonneg_right
          (show d - c ≤ d - u by linarith) (hX0 ω)
        linarith [Real.add_one_le_exp ((d - u) * X ω)]
      _ = exp (d * X ω) := by
        rw [← Real.exp_add]
        congr 1
        ring
  · filter_upwards with ω
    intro u _
    simpa using (((hasDerivAt_id' u).mul_const (X ω)).exp)

private lemma normal_mass_derivative (t : ℝ) (ht : t < 1/2) :
    HasDerivAt (fun u : ℝ => (1-2*u)^(-(3/2):ℝ))
      (3/(1-2*t)*(1-2*t)^(-(3/2):ℝ)) t := by
  have hpos : 0 < 1 - 2*t := by linarith
  have hlin : HasDerivAt (fun u : ℝ => 1 - 2*u) (-2) t := by
    simpa using (((hasDerivAt_id' t).const_mul (2 : ℝ)).const_sub (1 : ℝ))
  have hp : HasDerivAt (fun u : ℝ => (1-2*u)^(-(3/2):ℝ)) _ t :=
    hlin.rpow_const (Or.inl hpos.ne')
  convert hp using 1
  rw [Real.rpow_sub hpos, Real.rpow_one]
  ring

/-- The density of the standard normal law in three dimensions. -/
theorem normal_density : stdGaussian (EuclideanSpace ℝ (Fin 3)) =
    volume.withDensity fun v => ENNReal.ofReal ((2*π)^(-(3/2):ℝ)*exp (-‖v‖^2/2)) := by
  have hp := pi_density_three (gaussianReal 0 1) (gaussianPDF 0 1)
    (by unfold gaussianPDF gaussianPDFReal; fun_prop)
    (by rw [gaussianReal_of_var_ne_zero] <;> norm_num)
  calc
    _ = Measure.map (WithLp.toLp 2)
        (Measure.pi (fun _ : Fin 3 => gaussianReal 0 1)) := by
      rw [ProbabilityTheory.map_pi_eq_stdGaussian]
    _ = _ := by
      rw [hp, funext three_gaussianPDF]
      exact map_density_of_preserving toLp_preserves_volume_three
        (fun v => ENNReal.ofReal ((2*π)^(-(3/2):ℝ)*exp (-‖v‖^2/2)))
        (by fun_prop)

/-- Two Gaussian integrals: the mass and the energy, weighted with the exponential of a multiple of the energy. -/
theorem normal_tilt (a : ℝ) (ha : -1/2 < a) :
    Integrable (fun v : EuclideanSpace ℝ (Fin 3) => exp (-a*‖v‖^2)) (stdGaussian (EuclideanSpace ℝ (Fin 3))) ∧
    Integrable (fun v : EuclideanSpace ℝ (Fin 3) => exp (-a*‖v‖^2)*‖v‖^2) (stdGaussian (EuclideanSpace ℝ (Fin 3))) ∧
    (∫ v, exp (-a*‖v‖^2) ∂stdGaussian (EuclideanSpace ℝ (Fin 3))) = (1+2*a)^(-(3/2):ℝ) ∧
    (∫ v, exp (-a*‖v‖^2)*‖v‖^2 ∂stdGaussian (EuclideanSpace ℝ (Fin 3))) = 3/(1+2*a)*(1+2*a)^(-(3/2):ℝ) := by
  let μ := stdGaussian (EuclideanSpace ℝ (Fin 3))
  have hm (t : ℝ) (ht : t < 1/2) :
      (∫ v, exp (t*‖v‖^2) ∂μ) = (1-2*t)^(-(3/2):ℝ) := by
    simpa only [neg_neg, mul_neg, sub_eq_add_neg] using
      normal_mass_of_density μ normal_density (-t) (by linarith)
  have hi (t : ℝ) (ht : t < 1/2) :
      Integrable (fun v => exp (t*‖v‖^2)) μ := by
    by_contra hn
    have hz := integral_undef hn
    rw [hm t ht] at hz
    exact (Real.rpow_pos_of_pos (show 0 < 1 - 2*t by linarith)
      (-(3/2) : ℝ)).ne' hz
  have ht : -a < 1/2 := by linarith
  obtain ⟨hi₂, hd⟩ := exp_integral_derivative (μ := μ)
    (fun v => ‖v‖^2) (by fun_prop) (fun v => sq_nonneg _) ht hi
  have heq : Filter.EventuallyEq (nhds (-a))
      (fun t : ℝ => ∫ v, exp (t*‖v‖^2) ∂μ)
      (fun t : ℝ => (1-2*t)^(-(3/2):ℝ)) := by
    filter_upwards [Iio_mem_nhds ht] with t ht'
    exact hm t ht'
  have hd' := (normal_mass_derivative (-a) ht).congr_of_eventuallyEq heq
  have hc : 1 - 2 * (-a) = 1 + 2*a := by ring
  refine ⟨hi (-a) ht, hi₂, ?_, ?_⟩
  · simpa only [hc] using hm (-a) ht
  · simpa only [hc] using hd.unique hd'

end KacRelaxation.Tell
