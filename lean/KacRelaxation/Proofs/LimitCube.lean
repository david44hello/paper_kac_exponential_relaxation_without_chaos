-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.LimitBits
public import KacRelaxation.Proofs.FastLocal

@[expose] public section
noncomputable section
open Real Set MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KacRelaxation.Fast

lemma pw_cpow (μ : Measure (V × ℝ)) (k : ℕ) : pw μ k = cpow μ k := by
  induction k with
  | zero => rfl
  | succ k ih => unfold pw cpow; rw [ih]

/-- The segment from 0 to d, and the whole line. -/
def ray (d : V × ℝ) : Measure (V × ℝ) := unitLaw.map (fun t : ℝ => t•d)
def line (d : V × ℝ) : Measure (V × ℝ) := (volume : Measure ℝ).map (fun t : ℝ => t•d)

lemma along_meas (d : V × ℝ) : Measurable (fun t : ℝ => t•d) := measurable_id.smul_const d

instance (d : V × ℝ) : IsProbabilityMeasure (ray d) :=
  ⟨by rw [ray,Measure.map_apply (along_meas d) MeasurableSet.univ,preimage_univ,measure_univ]⟩

instance : (volume : Measure (V × ℝ)).IsAddHaarMeasure := by rw [Measure.volume_eq_prod]; infer_instance
instance : (volume : Measure (ℝ × ℝ × ℝ × ℝ)).IsAddHaarMeasure := by
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by rw [Measure.volume_eq_prod]; infer_instance
  have : (volume : Measure (ℝ × ℝ × ℝ)).IsAddHaarMeasure := by rw [Measure.volume_eq_prod]; infer_instance
  rw [Measure.volume_eq_prod]; infer_instance

instance (d : V × ℝ) : SFinite (line d) := by unfold line; infer_instance

lemma ray_pow (d : V × ℝ) {j : ℕ} (hj : 1 ≤ j) : cpow (ray d) j ≤ ENNReal.ofReal (2/√j) • line d := by
  let L : ℝ →L[ℝ] V × ℝ := (ContinuousLinearMap.id ℝ ℝ).smulRight d
  have hL : (L : ℝ → V × ℝ) = fun t : ℝ => t•d := by funext t; simp [L]
  have h (k : ℕ) : cpow (ray d) k = (cpow unitLaw k).map L := by
    induction k with
    | zero =>
      simp only [cpow]
      rw [Measure.map_dirac' L.measurable,map_zero]
    | succ k ih =>
      simp only [cpow]
      rw [ih,Measure.map_conv_continuousLinearMap]
      unfold ray
      rw [hL]
  rw [h]
  refine (Measure.map_mono (unit_pow hj) L.measurable).trans_eq ?_
  rw [Measure.map_smul _ L.measurable.aemeasurable,hL]
  rfl

def dir (i : Fin 4) : V × ℝ :=
  match i with
  | 0 => (!₂[1,0,0],0)
  | 1 => (!₂[0,1,0],0)
  | 2 => (!₂[0,0,1],0)
  | 3 => (0,1)

def frame : (ℝ × ℝ × ℝ × ℝ) ≃ₗ[ℝ] V × ℝ where
  toFun t := (!₂[t.1,t.2.1,t.2.2.1],t.2.2.2)
  map_add' s t := by
    refine Prod.ext ?_ rfl
    ext i; fin_cases i <;> rfl
  map_smul' c t := by
    refine Prod.ext ?_ rfl
    ext i; fin_cases i <;> rfl
  invFun p := (p.1 0,p.1 1,p.1 2,p.2)
  left_inv t := rfl
  right_inv p := by
    refine Prod.ext ?_ rfl
    ext i; fin_cases i <;> rfl

lemma frame_eq (t : ℝ × ℝ × ℝ × ℝ) :
    t.1•dir 0+(t.2.1•dir 1+(t.2.2.1•dir 2+t.2.2.2•dir 3)) = frame t := by
  have e : frame t = (!₂[t.1,t.2.1,t.2.2.1],t.2.2.2) := rfl
  rw [e]
  refine Prod.ext ?_ ?_
  · ext i; fin_cases i <;> simp [dir]
  · simp [dir]

lemma line_conv (d : V × ℝ) (ρ : Measure (V × ℝ)) [SFinite ρ] {h : V × ℝ → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ y, h y ∂(line d ∗ ρ) = ∫⁻ t : ℝ, ∫⁻ y, h (t•d+y) ∂ρ := by
  rw [Measure.lintegral_conv hh]
  unfold line
  have hm : Measurable fun x : V × ℝ => ∫⁻ y, h (x+y) ∂ρ :=
    (hh.comp (measurable_fst.add measurable_snd)).lintegral_prod_right'
  rw [lintegral_map hm (along_meas d)]

/-- Lebesgue measure from the four directions, up to a constant. -/
lemma lines_eq : ∃ q : ℝ≥0∞, q ≠ ∞ ∧
    line (dir 0) ∗ (line (dir 1) ∗ (line (dir 2) ∗ line (dir 3))) = q • volume := by
  let F := frame.toContinuousLinearEquiv
  have hF : Measurable F := F.continuous.measurable
  have he := Measure.isAddLeftInvariant_eq_smul ((volume : Measure (ℝ × ℝ × ℝ × ℝ)).map F) (volume : Measure (V × ℝ))
  refine ⟨(Measure.addHaarScalarFactor ((volume : Measure (ℝ × ℝ × ℝ × ℝ)).map F)
    (volume : Measure (V × ℝ)) : ℝ≥0∞),ENNReal.coe_ne_top,?_⟩
  refine Eq.trans ?_ he
  refine Measure.ext_of_lintegral _ fun h hh => ?_
  rw [line_conv _ _ hh,lintegral_map hh hF]
  have h1 (a : V × ℝ) : Measurable fun y => h (a+y) := hh.comp (measurable_const_add a)
  simp_rw [line_conv _ _ (h1 _)]
  have h2 (a b : V × ℝ) : Measurable fun y => h (a+(b+y)) := (h1 a).comp (measurable_const_add b)
  simp_rw [line_conv _ _ (h2 _ _)]
  have h3 (a b c : V × ℝ) : Measurable fun y => h (a+(b+(c+y))) := (h2 a b).comp (measurable_const_add c)
  have h4 (a b c : V × ℝ) : ∫⁻ y, h (a+(b+(c+y))) ∂line (dir 3) = ∫⁻ t : ℝ, h (a+(b+(c+t•dir 3))) := by
    unfold line
    rw [lintegral_map (h3 a b c) (along_meas _)]
  simp_rw [h4]
  have hg : Measurable fun p : ℝ × ℝ × ℝ × ℝ => h (F p) := hh.comp hF
  rw [Measure.volume_eq_prod,lintegral_prod _ hg.aemeasurable]
  refine lintegral_congr fun a => ?_
  have hg1 : Measurable fun p : ℝ × ℝ × ℝ => h (F (a,p)) := hg.comp measurable_prodMk_left
  rw [Measure.volume_eq_prod,lintegral_prod _ hg1.aemeasurable]
  refine lintegral_congr fun b => ?_
  have hg2 : Measurable fun p : ℝ × ℝ => h (F (a,b,p)) := hg1.comp measurable_prodMk_left
  rw [Measure.volume_eq_prod,lintegral_prod _ hg2.aemeasurable]
  refine lintegral_congr fun c => lintegral_congr fun d => ?_
  exact congrArg h (frame_eq (a,b,c,d))

/-- The uniform law on a cube with the corner c. -/
def cube (c : V × ℝ) : Measure (V × ℝ) :=
  Measure.dirac c ∗ (ray (dir 0) ∗ (ray (dir 1) ∗ (ray (dir 2) ∗ ray (dir 3))))

instance (c : V × ℝ) : IsProbabilityMeasure (cube c) := by unfold cube; infer_instance

lemma cconv_right {μ ν ρ : Measure (V × ℝ)} [SFinite μ] [SFinite ν] [SFinite ρ] {c : ℝ≥0∞}
    (h : μ ≤ c • ν) : ρ ∗ μ ≤ c • (ρ ∗ ν) := by
  rw [Measure.conv_comm ρ μ,Measure.conv_comm ρ ν]
  exact cconv_le h

lemma cconv_mul {μ ν μ' ν' : Measure (V × ℝ)} [SFinite ν] [SFinite μ'] [SFinite ν'] {b c : ℝ≥0∞}
    (h : μ ≤ b • μ') (h' : ν ≤ c • ν') : μ ∗ ν ≤ (b*c) • (μ' ∗ ν') := by
  rw [mul_smul]
  exact (cconv_le h).trans (smul_mono_measure b (cconv_right h'))

lemma conv_whole {ρ : Measure (V × ℝ)} [IsProbabilityMeasure ρ] : ρ ∗ (volume : Measure (V × ℝ)) = volume := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [Measure.lintegral_conv hf]
  simp_rw [lintegral_add_left_eq_self (μ:=(volume : Measure (V × ℝ))) f]
  rw [lintegral_const,measure_univ,mul_one]

lemma cube_pow : ∃ Q : ℝ, 0 < Q ∧ ∀ (c : V × ℝ) (j : ℕ), 1 ≤ j →
    cpow (cube c) j ≤ ENNReal.ofReal (Q/(j:ℝ)^2) • volume := by
  obtain ⟨q,hq,he⟩ := lines_eq
  refine ⟨16*(q.toReal+1),by positivity,fun c j hj => ?_⟩
  have hj' : (0:ℝ) < j := by exact_mod_cast hj
  unfold cube
  rw [cpow_conv,cpow_conv,cpow_conv,cpow_conv]
  let b := ENNReal.ofReal (2/√j)
  have h (i : Fin 4) : cpow (ray (dir i)) j ≤ b • line (dir i) := ray_pow (dir i) hj
  have key := cconv_mul (h 0) (cconv_mul (h 1) (cconv_mul (h 2) (h 3)))
  rw [he,← mul_smul] at key
  refine (cconv_right key).trans ?_
  rw [conv_whole]
  refine Measure.le_iff.mpr fun s _ => ?_
  rw [smul_apply,smul_apply]
  refine mul_le_mul' ?_ le_rfl
  have hb : b*(b*(b*b)) = ENNReal.ofReal (16/(j:ℝ)^2) := by
    unfold b
    rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have h4 : (√(j:ℝ))^4 = (j:ℝ)^2 := by
      rw [show (√(j:ℝ))^4 = ((√(j:ℝ))^2)^2 by ring,sq_sqrt hj'.le]
    rw [← h4]
    field_simp
    norm_num
  rw [hb,← ENNReal.ofReal_toReal hq,← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [div_mul_eq_mul_div,ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
  gcongr
  linarith

lemma near_volume (δ : ℝ) (hδ : 0 < δ) (c : V × ℝ) :
    volume (near δ c) ≤ ENNReal.ofReal (9*δ^4) := by
  have e : near δ c = Metric.ball c.1 δ ×ˢ Metric.ball c.2 δ := by
    ext p
    simp only [near,mem_ofPred_eq,mem_prod,Metric.mem_ball,dist_eq_norm,Real.norm_eq_abs]
  rw [e,Measure.volume_eq_prod,Measure.prod_prod,EuclideanSpace.volume_ball_fin_three,Real.volume_ball,
    ← ENNReal.ofReal_pow hδ.le,← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have := Real.pi_lt_d2
  have h4 : 0 < δ^4 := by positivity
  nlinarith

end KacRelaxation.Fast
