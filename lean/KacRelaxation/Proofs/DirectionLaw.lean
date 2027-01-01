-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.ShellSplit
public import KacRelaxation.Proofs.NormalForm
public import KacRelaxation.Proofs.TellLaw
public import KacRelaxation.Proofs.FastShell

@[expose] public section
noncomputable section
open Real Set MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KacRelaxation.Fast

/-- Polar coordinates. -/
lemma polar_split {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] [Nontrivial F] {H : F → ℝ → ℝ≥0∞} (hH : Measurable (Function.uncurry H)) :
    ∫⁻ x : F, H (‖x‖⁻¹ • x) ‖x‖ = ∫⁻ s, ∫⁻ r, H (s : Metric.sphere (0:F) 1) (r : Ioi (0:ℝ))
      ∂(Measure.volumeIoiPow (Module.finrank ℝ F-1)) ∂(volume : Measure F).toSphere := by
  let μ : Measure F := volume
  have hm : Measurable fun x : Metric.sphere (0:F) 1 × Ioi (0:ℝ) => H x.1 x.2 :=
    hH.comp ((measurable_subtypeVal.comp measurable_fst).prodMk (measurable_subtypeVal.comp measurable_snd))
  calc ∫⁻ x : F, H (‖x‖⁻¹ • x) ‖x‖ = ∫⁻ x in ({0}ᶜ : Set F), H (‖x‖⁻¹ • x) ‖x‖ ∂μ := by
        rw [restrict_compl_singleton]
    _ = ∫⁻ x : ({0}ᶜ : Set F), H (‖(x:F)‖⁻¹ • (x:F)) ‖(x:F)‖ ∂(μ.comap (↑)) :=
        (lintegral_subtype_comap (measurableSet_singleton _).compl fun x => H (‖x‖⁻¹ • x) ‖x‖).symm
    _ = ∫⁻ x, H x.1 x.2 ∂(μ.toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ F-1))) := by
        rw [← μ.measurePreserving_homeomorphUnitSphereProd.lintegral_comp_emb (Homeomorph.measurableEmbedding _)]
        simp
    _ = _ := lintegral_prod _ hm.aemeasurable

/-- For a law with a radial density the direction does not depend on the length. -/
lemma polar_indep {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] [Nontrivial F] {H : F → ℝ → ℝ≥0∞} (hH : Measurable (Function.uncurry H))
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) (hfin : ∫⁻ x : F, g ‖x‖ ≠ ∞) :
    (∫⁻ x : F, g ‖x‖)*(∫⁻ x : F, g ‖x‖*H (‖x‖⁻¹ • x) ‖x‖) =
      ∫⁻ x : F, g ‖x‖*∫⁻ y : F, g ‖y‖*H (‖x‖⁻¹ • x) ‖y‖ := by
  let σ := (volume : Measure F).toSphere
  let τ := Measure.volumeIoiPow (Module.finrank ℝ F-1)
  have hW : ∫⁻ x : F, g ‖x‖ = σ univ*∫⁻ r, g (r : Ioi (0:ℝ)) ∂τ := by
    rw [polar_split (H:=fun _ r => g r) (hg.comp measurable_snd),lintegral_const,mul_comm]
  have hL : Measurable (Function.uncurry fun (s : F) (r : ℝ) => g r*H s r) := (hg.comp measurable_snd).mul hH
  have hI (s : F) : ∫⁻ y : F, g ‖y‖*H s ‖y‖ = σ univ*∫⁻ r, g (r : Ioi (0:ℝ))*H s r ∂τ := by
    have h1 : Measurable fun r : ℝ => g r*H s r := hL.comp (measurable_const.prodMk measurable_id)
    rw [polar_split (H:=fun _ r => g r*H s r) (h1.comp measurable_snd),lintegral_const,mul_comm]
  have hK : Measurable fun s : F => ∫⁻ y : F, g ‖y‖*H s ‖y‖ := by
    have h1 : Measurable fun q : F × F => g ‖q.2‖*H q.1 ‖q.2‖ :=
      hL.comp (measurable_fst.prodMk measurable_snd.norm)
    exact h1.lintegral_prod_right'
  have hR : Measurable (Function.uncurry fun (s : F) (r : ℝ) => g r*∫⁻ y : F, g ‖y‖*H s ‖y‖) :=
    (hg.comp measurable_snd).mul (hK.comp measurable_fst)
  rw [polar_split hL,polar_split hR]
  have hs : σ univ ≠ ∞ := measure_ne_top _ _
  rw [← lintegral_const_mul' _ _ hfin]
  refine lintegral_congr fun s => ?_
  have hgs : Measurable fun r : Ioi (0:ℝ) => g r := hg.comp measurable_subtypeVal
  rw [hI s,lintegral_mul_const _ hgs,hW]
  ring

variable {n : ℕ}

/-- For independent normal velocities the direction of the centred vector is independent of the
momentum and of the energy. -/
theorem direction_law : Direction := by
  intro n Φ hΦ
  have hN : 0 < Count n := by unfold Count; positivity
  have h2 : 2 ≤ n+2 := by omega
  obtain ⟨f,t,hmp,hf,hft,ht0,ht2⟩ := split_map (n+2) h2
  let F := EuclideanSpace ℝ (Fin (3*(n+2)-3))
  have hnt : Nontrivial F := by
    have : Nonempty (Fin (3*(n+2)-3)) := ⟨⟨0,by omega⟩⟩
    infer_instance
  have hrad : Measurable (gasRadial (n:=n)) := radial_meas n
  -- density of the free law in the orthogonal coordinates
  let g : ℝ → ℝ≥0∞ := fun r => ENNReal.ofReal (exp (-r^2/2))
  have hg : Measurable g := by unfold g; fun_prop
  let c : ℝ := ((2*π)^(-(3/2):ℝ))^(n+2)
  have hc : 0 < c := by positivity
  let A : V → ℝ≥0∞ := fun p => ENNReal.ofReal c*g ‖p‖
  have hA : Measurable A := (hg.comp measurable_norm).const_mul _
  have hdens (x : Gas n) : ENNReal.ofReal (∏ i, Tell.gauss (x i)) = ENNReal.ofReal (c*exp (-energy x/2)) := by
    congr 1
    unfold Tell.gauss c energy
    rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,← exp_sum]
    congr 2
    rw [neg_div,Finset.sum_div,← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hfree (Ψ : Gas n → ℝ≥0∞) (hΨ : Measurable Ψ) :
      ∫⁻ x, Ψ x ∂free n = ∫⁻ p : V, A p*∫⁻ y : F, g ‖y‖*Ψ (f (p,y)) := by
    have h1 : free n = volume.withDensity fun x : Gas n => ENNReal.ofReal (c*exp (-energy x/2)) := by
      rw [← funext hdens]
      exact Tell.pi_density (I:=Idx n) Tell.normal_density
    have hm1 : Measurable fun x : Gas n => ENNReal.ofReal (c*exp (-energy x/2)) := by
      have := energy_meas (n:=n)
      fun_prop
    have hmf : Measurable fun a : V × F => ((fun x : Gas n => ENNReal.ofReal (c*exp (-energy x/2)))*Ψ) (f a) :=
      (hm1.mul hΨ).comp hmp.measurable
    rw [h1,lintegral_withDensity_eq_lintegral_mul _ hm1 hΨ,← hmp.lintegral_comp (hm1.mul hΨ),
      Measure.volume_eq_prod,lintegral_prod _ hmf.aemeasurable]
    refine lintegral_congr fun p => ?_
    have hAp : A p ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    rw [← lintegral_const_mul' _ _ hAp]
    refine lintegral_congr fun y => ?_
    have he : energy (f (p,y) : Gas n) = ‖p‖^2+‖y‖^2 := (hf (p,y)).2
    simp only [Pi.mul_apply]
    rw [he,← mul_assoc]
    congr 1
    unfold A g
    rw [← ENNReal.ofReal_mul hc.le,← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [mul_assoc,← exp_add]
    congr 2
    ring
  have hroot : √(Count n) ≠ 0 := (sqrt_pos.mpr hN).ne'
  have hdir (p : V) (y : F) : gasRadial (f (p,y) : Gas n) = √(3*Count n) • (t (‖y‖⁻¹ • y) : Gas n) := by
    have hcen : center (f (p,y) : Gas n) = t y := by
      funext i
      unfold center
      rw [(hf (p,y)).1,hft,smul_smul]
      have : (Count n)⁻¹*√(Count n) = (√(Count n))⁻¹ := by
        field_simp
        exact sq_sqrt hN.le
      change (√(Count n))⁻¹ • p+t y i-((Count n)⁻¹*√(Count n)) • p = t y i
      rw [this]; abel
    funext i
    change (√(3*Count n)/√(energy (center (f (p,y) : Gas n)))) • center (f (p,y) : Gas n) i = _
    have he : energy (t y : Gas n) = ‖y‖^2 := ht2 y
    rw [hcen,he,sqrt_sq (norm_nonneg _),map_smul,Pi.smul_apply,Pi.smul_apply,smul_smul,div_eq_mul_inv]
  let v₀ : F → Gas n := fun s => √(3*Count n) • (t s : Gas n)
  have ht : Measurable (fun s : F => (t s : Gas n)) := t.continuous_of_finiteDimensional.measurable
  have hv₀ : Measurable v₀ := (measurable_const_smul (√(3*Count n))).comp ht
  let S : V → ℝ → V × ℝ := fun p r => (√(Count n) • p,‖p‖^2+r^2)
  have hS (p : V) (y : F) : ((∑ i, f (p,y) i,energy (f (p,y) : Gas n)) : V × ℝ) = S p ‖y‖ :=
    Prod.ext (hf (p,y)).1 (hf (p,y)).2
  have hSm : Measurable (Function.uncurry S) := by unfold S Function.uncurry; fun_prop
  have hsum : Measurable fun x : Gas n => ((∑ i, x i,energy x) : V × ℝ) :=
    (Finset.measurable_fun_sum _ fun i _ => measurable_pi_apply i).prodMk energy_meas
  let W := ∫⁻ y : F, g ‖y‖
  have hone : (∫⁻ p : V, A p)*W = 1 := by
    have h1 := hfree (fun _ => 1) measurable_const
    have hp : IsProbabilityMeasure (free n) := by unfold free; infer_instance
    rw [lintegral_const,measure_univ,mul_one] at h1
    rw [h1,← lintegral_mul_const _ hA]
    exact lintegral_congr fun p => by simp only [mul_one]; rfl
  have hW0 : W ≠ ∞ := fun h => by
    rw [h] at hone
    rcases eq_or_ne (∫⁻ p : V, A p) 0 with h0 | h0
    · rw [h0,zero_mul] at hone; exact zero_ne_one hone
    · rw [ENNReal.mul_top h0] at hone; exact ENNReal.top_ne_one hone
  have hAi : ∫⁻ p : V, A p ≠ ∞ := fun h => by
    rw [h] at hone
    rcases eq_or_ne W 0 with h0 | h0
    · rw [h0,mul_zero] at hone; exact zero_ne_one hone
    · rw [ENNReal.top_mul h0] at hone; exact ENNReal.top_ne_one hone
  -- the left side
  have hleft : ∫⁻ x, Φ (gasRadial x) (∑ i, x i,energy x) ∂free n =
      ∫⁻ p : V, A p*∫⁻ y : F, g ‖y‖*Φ (v₀ (‖y‖⁻¹ • y)) (S p ‖y‖) := by
    rw [hfree (fun x => Φ (gasRadial x) (∑ i, x i,energy x)) (hΦ.comp (hrad.prodMk hsum))]
    refine lintegral_congr fun p => ?_
    congr 1
    refine lintegral_congr fun y => ?_
    rw [hdir,hS]
  -- the inner mean on the right side
  have hin (v : Gas n) : ∫⁻ x, Φ v (∑ i, x i,energy x) ∂free n =
      ∫⁻ p : V, A p*∫⁻ y : F, g ‖y‖*Φ v (S p ‖y‖) := by
    rw [hfree (fun x => Φ v (∑ i, x i,energy x)) (hΦ.comp (measurable_const.prodMk hsum))]
    refine lintegral_congr fun p => ?_
    congr 1
    exact lintegral_congr fun y => by rw [hS]
  have hjoint : Measurable fun q : (Gas n × V) × F => g ‖q.2‖*Φ q.1.1 (S q.1.2 ‖q.2‖) := by
    refine (hg.comp measurable_snd.norm).mul (hΦ.comp ((measurable_fst.comp measurable_fst).prodMk ?_))
    exact hSm.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd.norm)
  have hj2 : Measurable fun q : Gas n × V => A q.2*∫⁻ y : F, g ‖y‖*Φ q.1 (S q.2 ‖y‖) :=
    (hA.comp measurable_snd).mul hjoint.lintegral_prod_right'
  have hΨ : Measurable fun v : Gas n => ∫⁻ x, Φ v (∑ i, x i,energy x) ∂free n := by
    rw [funext hin]
    exact hj2.lintegral_prod_right'
  have hright : ∫⁻ v, ∫⁻ y, Φ v (∑ i, y i,energy y) ∂free n ∂πN n =
      (∫⁻ p : V, A p)*∫⁻ y : F, g ‖y‖*∫⁻ p : V, A p*∫⁻ z : F, g ‖z‖*Φ (v₀ (‖y‖⁻¹ • y)) (S p ‖z‖) := by
    have h1 : πN n = (free n).map gasRadial := rfl
    rw [h1,lintegral_map hΨ hrad,hfree (fun x => ∫⁻ y, Φ (gasRadial x) (∑ i, y i,energy y) ∂free n) (hΨ.comp hrad),
      ← lintegral_mul_const _ hA]
    refine lintegral_congr fun p => ?_
    congr 1
    refine lintegral_congr fun y => ?_
    rw [hdir,hin]
  rw [hleft,hright]
  have hswap : ∫⁻ y : F, g ‖y‖*∫⁻ p : V, A p*∫⁻ z : F, g ‖z‖*Φ (v₀ (‖y‖⁻¹ • y)) (S p ‖z‖) =
      ∫⁻ p : V, A p*(W*∫⁻ y : F, g ‖y‖*Φ (v₀ (‖y‖⁻¹ • y)) (S p ‖y‖)) := by
    have hd : Measurable fun y : F => v₀ (‖y‖⁻¹ • y) := hv₀.comp (measurable_norm.inv.smul measurable_id)
    have hgt (y : F) : g ‖y‖ ≠ ∞ := ENNReal.ofReal_ne_top
    have hAt (p : V) : A p ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    simp_rw [← lintegral_const_mul' _ _ (hgt _)]
    rw [lintegral_lintegral_swap]
    · refine lintegral_congr fun p => ?_
      have hH : Measurable (Function.uncurry fun (s : F) (r : ℝ) => Φ (v₀ s) (S p r)) :=
        hΦ.comp ((hv₀.comp measurable_fst).prodMk (hSm.comp (measurable_const.prodMk measurable_snd)))
      rw [polar_indep hH hg hW0,← lintegral_const_mul' _ _ (hAt p)]
      refine lintegral_congr fun y => ?_
      ring
    · have h1 : Measurable fun q : (F × V) × F => ((v₀ (‖q.1.1‖⁻¹ • q.1.1),q.1.2),q.2) :=
        ((hd.comp (measurable_fst.comp measurable_fst)).prodMk (measurable_snd.comp measurable_fst)).prodMk measurable_snd
      have h2 : Measurable fun q : F × V => ∫⁻ z : F, g ‖z‖*Φ (v₀ (‖q.1‖⁻¹ • q.1)) (S q.2 ‖z‖) :=
        (hjoint.comp h1).lintegral_prod_right'
      exact ((hg.comp measurable_fst.norm).mul ((hA.comp measurable_snd).mul h2)).aemeasurable
  rw [hswap]
  have e1 (p : V) : A p*(W*∫⁻ y : F, g ‖y‖*Φ (v₀ (‖y‖⁻¹ • y)) (S p ‖y‖)) =
      W*(A p*∫⁻ y : F, g ‖y‖*Φ (v₀ (‖y‖⁻¹ • y)) (S p ‖y‖)) := by ring
  simp_rw [e1]
  rw [lintegral_const_mul' _ _ hW0,← mul_assoc,hone,one_mul]

end KacRelaxation.Fast
