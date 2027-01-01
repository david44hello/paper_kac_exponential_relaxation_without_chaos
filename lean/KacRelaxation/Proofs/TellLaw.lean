-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.TellMoment

@[expose] public section
noncomputable section
open Real Set MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KacRelaxation.Tell

open Peel Fast
variable {n k : ℕ} {a B : ℝ} {T : Finset (Idx n)} {r : Frame T k} {ν : Measure (Data T)}

def gauss (v : V) : ℝ := (2*π)^(-(3/2):ℝ)*exp (-‖v‖^2/2)

/-- The density of the standard normal law in three dimensions. -/
def NormalDensity : Prop := normal = volume.withDensity fun v => ENNReal.ofReal (gauss v)

lemma gauss_pos (v : V) : 0 < gauss v := by unfold gauss; positivity
lemma gauss_meas : Measurable gauss := by unfold gauss; fun_prop

lemma gauss_int (h : NormalDensity) : Integrable gauss := by
  have h1 : (∫⁻ v, ENNReal.ofReal (gauss v)) = 1 := by
    have := congrArg (fun m : Measure V => m univ) h
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,measure_univ] at this
    exact this.symm
  refine ⟨gauss_meas.aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun v => (gauss_pos v).le),h1]
  exact ENNReal.one_lt_top

/-- Density of a product law. -/
lemma pi_density {I : Type} [Fintype I] (h : NormalDensity) :
    (Measure.pi fun _ : I => normal) =
      (volume : Measure (I → V)).withDensity fun y => ENNReal.ofReal (∏ i, gauss (y i)) := by
  classical
  refine Measure.pi_eq fun s hs => ?_
  have hi := gauss_int h
  have hind (i : I) : Integrable ((s i).indicator gauss) := hi.indicator (hs i)
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),← lintegral_indicator (MeasurableSet.univ_pi hs)]
  have e1 (y : I → V) : (univ.pi s).indicator (fun y => ENNReal.ofReal (∏ i, gauss (y i))) y =
      ENNReal.ofReal (∏ i, (s i).indicator gauss (y i)) := by
    by_cases hy : y ∈ univ.pi s
    · rw [indicator_of_mem hy]
      congr 1
      exact Finset.prod_congr rfl fun i _ => (indicator_of_mem (hy i (mem_univ i)) _).symm
    · rw [indicator_of_notMem hy]
      have : ∃ i, y i ∉ s i := by
        by_contra hn; push Not at hn; exact hy fun i _ => hn i
      obtain ⟨i,hi'⟩ := this
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi' _),ENNReal.ofReal_zero]
  simp only [e1]
  have h0 (y : I → V) : 0 ≤ ∏ i, (s i).indicator gauss (y i) :=
    Finset.prod_nonneg fun i _ => indicator_nonneg (fun v _ => (gauss_pos v).le) _
  have hip : Integrable (fun y : I → V => ∏ i, (s i).indicator gauss (y i)) := Integrable.fintype_prod hind
  rw [← ofReal_integral_eq_lintegral_ofReal hip (ae_of_all _ h0),
    integral_fintype_prod_volume_eq_prod,ENNReal.ofReal_prod_of_nonneg fun i _ =>
      integral_nonneg fun v => indicator_nonneg (fun v _ => (gauss_pos v).le) _]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [integral_indicator (hs i),ofReal_integral_eq_lintegral_ofReal hi.integrableOn
    (ae_of_all _ fun v => (gauss_pos v).le)]
  conv_rhs => rw [h]
  rw [withDensity_apply _ (hs i)]

/-- Integrate the velocities outside of T. -/
lemma split_product (T : Finset (Idx n)) (F : Data T → ℝ) (e : V → ℝ) :
    (∫ x, F (readout T x)*∏ i ∈ Tᶜ, e (x i) ∂free n) =
      (∫ y, F y ∂Measure.pi fun _ : ↥T => normal)*(∫ v, e v ∂normal)^Tᶜ.card := by
  classical
  have h := measurePreserving_piEquivPiSubtypeProd (fun _ : Idx n => normal) (fun i => i ∈ T)
  let G := fun p : (({i // i ∈ T} → V) × ({i // i ∉ T} → V)) => F p.1*∏ i, e (p.2 i)
  have h1 : (∫ x, F (readout T x)*∏ i ∈ Tᶜ, e (x i) ∂free n) =
      ∫ x, G (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Idx n => V) (fun i => i ∈ T) x) ∂free n := by
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    change F (readout T x)*∏ i ∈ Tᶜ, e (x i) = F (fun i => x i.val)*∏ i : {i // i ∉ T}, e (x i.val)
    congr 1
    exact Finset.prod_subtype Tᶜ (fun i => Finset.mem_compl) (fun i => e (x i))
  rw [h1,h.integral_comp',integral_prod_mul F (fun y : {i // i ∉ T} → V => ∏ i, e (y i))]
  refine congrArg₂ (· * ·) (by congr!) ?_
  rw [integral_fintype_prod_eq_pow]
  congr 1
  rw [Fintype.card_subtype_compl,Finset.card_compl]
  simp

lemma logRatio_meas (a : ℝ) (k : ℕ) (T : Finset (Idx n)) : Measurable (logRatio (T:=T) a k) := by
  have h1 := observed_meas T
  have h2 : Measurable (used k (A:=T)) := by unfold used observed; fun_prop
  unfold logRatio logRef
  fun_prop

/-- The law of the told data on the sphere against the law for independent velocities. -/
theorem ratio_law (hN : NormalDensity) (hG : NormalTilt) (hp : Polar r ν) (hT : 16*T.card ≤ n+2)
    (ha : 0 ≤ a) {Φ : Data T → ℝ} (hΦ : Measurable Φ) (hB : ∀ y, |Φ y| ≤ B) :
    (∫ v, share a T v*Φ (readout T v) ∂πN n) =
      ∫ x, share a T x*(exp (logRatio a k (readout T x))*Φ (readout T x)) ∂free n := by
  classical
  let _ := gas_probability n
  let _ := gas_probability k
  have hν := hp.probability
  let t := 1+2*a
  have ht : 0 < t := by unfold t; linarith
  have hsd := shareData_meas a T
  -- on the sphere
  have hψB (y : Data T) : |shareData a T y*Φ y| ≤ B := by
    rw [abs_mul,abs_of_nonneg (shareData_bound ha y).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (shareData_bound ha y).2).trans (hB y)
  have hψm : Measurable (fun y => shareData a T y*Φ y) := hsd.mul hΦ
  have e1 : (∫ v, share a T v*Φ (readout T v) ∂πN n) = ∫ y, shareData a T y*Φ y ∂ν := by
    have h1 := (formula_product (g:=fun _ => (1:ℝ)) hp hψm hψB measurable_const (integrable_const 1)).2
    have h2 (y : Data T) : Peel.avg r (fun _ => (1:ℝ)) y = 1 := by unfold Peel.avg; simp
    simp only [h2,mul_one] at h1
    rw [← h1]
    exact integral_congr_ae ((gas_shell n).mono fun v hv => by
      dsimp only; rw [shareData_eq a hT hv.1])
  have e2 : (∫ y, shareData a T y*Φ y ∂ν) = ∫ y, reference k y*(shareData a T y*Φ y) := by
    rw [hp.law,integral_withDensity_eq_integral_toReal_smul (ref_meas k T).ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (reference_nonneg k y),smul_eq_mul]
  -- for independent velocities
  let F := fun y : Data T => if observed y ≤ Count n then
    (∏ i, chance a (y i))*(exp (logRatio a k y)*Φ y) else 0
  have e3 : (∫ x, share a T x*(exp (logRatio a k (readout T x))*Φ (readout T x)) ∂free n) =
      ∫ x, F (readout T x)*∏ i ∈ Tᶜ, exp (-a*‖x i‖^2) ∂free n := by
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    unfold share good F
    rw [observed_readout]
    by_cases h : load T x ≤ Count n
    · rw [ite_eq_left ⟨hT,h⟩,ite_eq_left h]
      have h1 : (∏ i : ↥T, chance a (readout T x i)) = ∏ i ∈ T, chance a (x i) := by
        rw [Finset.univ_eq_attach]; exact Finset.prod_attach T (fun i => chance a (x i))
      rw [h1]; unfold told; ring
    · rw [ite_eq_right fun h' => h h'.2,ite_eq_right h]; simp
  have hcard : Tᶜ.card = k+2 := by
    have := r.size; rw [Finset.card_compl,Fintype.card_fin]; omega
  have hgm : Measurable (fun y : Data T => ENNReal.ofReal (∏ i, gauss (y i))) :=
    (Finset.measurable_prod _ fun i _ => gauss_meas.comp (measurable_pi_apply i)).ennreal_ofReal
  rw [e1,e2,e3,split_product T F (fun v => exp (-a*‖v‖^2)),(hG a (by linarith)).2.2.1,hcard,
    pi_density hN,integral_withDensity_eq_integral_toReal_smul hgm
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  have hg0 : 0 ≤ ∏ i, gauss (y i) := Finset.prod_nonneg fun i _ => (gauss_pos _).le
  rw [ENNReal.toReal_ofReal hg0,smul_eq_mul]
  unfold shareData F
  by_cases h : observed y ≤ Count n
  swap
  · rw [ite_eq_right h,ite_eq_right h]; ring
  rw [ite_eq_left h,ite_eq_left h]
  have hNp : 0 < Count n := by unfold Count; positivity
  have hused : used k y < 3*Count n := by have := used_upper r hT y; linarith
  have href : reference k y = exp (logRef k y) := by unfold reference; rw [ite_eq_left hused]
  have hgauss : (∏ i, gauss (y i)) = exp (-(3*T.card/2*log (2*π)) - observed y/2) := by
    unfold gauss
    rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_coe,← exp_sum,
      ← Finset.sum_div,Finset.sum_neg_distrib,rpow_def_of_pos (by positivity),← exp_natCast_mul,← exp_add]
    congr 1
    unfold observed
    ring
  have hpow : (t^(-(3/2):ℝ))^(k+2) = exp (-(3*Count k/2*log t)) := by
    rw [rpow_def_of_pos ht,← exp_natCast_mul]; congr 1
    change Count k*_ = _; ring
  change reference k y*(toldData a T y*Φ y) = _*_*(t^(-(3/2):ℝ))^(k+2)
  rw [href,hgauss,hpow]
  have key : exp (logRef k y)*exp (-a*(3*Count n - observed y)) =
      exp (-(3*T.card/2*log (2*π)) - observed y/2)*exp (logRatio a k y)*exp (-(3*Count k/2*log t)) := by
    rw [← exp_add,← exp_add,← exp_add]; congr 1; unfold logRatio; ring
  unfold toldData
  calc _ = (exp (logRef k y)*exp (-a*(3*Count n - observed y)))*((∏ i, chance a (y i))*Φ y) := by ring
    _ = _ := by rw [key]; ring

end KacRelaxation.Tell
