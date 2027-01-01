-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.DirectionLaw
public import KacRelaxation.Proofs.LimitPair

@[expose] public section
noncomputable section
open Real Set MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KacRelaxation.Fast

/-- A mean over the uniform direction, as a mean over a normal vector. -/
lemma angular_mean {φ : V → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ u, φ u ∂angular = ∫⁻ x : V, ENNReal.ofReal (bell x)*φ (‖x‖⁻¹ • x) := by
  have hm : Measurable fun v : V => ‖v‖⁻¹ • v := measurable_norm.inv.smul measurable_id
  have h1 : stdGaussian V = volume.withDensity fun v => ENNReal.ofReal (bell v) := Tell.normal_density
  unfold angular
  rw [lintegral_map hφ hm,h1]
  exact lintegral_withDensity_eq_lintegral_mul _ bell_meas (hφ.comp hm)

/-- In polar coordinates the direction can be replaced by an independent uniform direction. -/
theorem radial_mean {H : V → ℝ → ℝ≥0∞} (hH : Measurable (Function.uncurry H)) :
    ∫⁻ x : V, H (‖x‖⁻¹ • x) ‖x‖ = ∫⁻ x : V, ∫⁻ u, H u ‖x‖ ∂angular := by
  let σ := (volume : Measure V).toSphere
  let τ := Measure.volumeIoiPow (Module.finrank ℝ V-1)
  let g : ℝ → ℝ≥0∞ := fun r => ENNReal.ofReal ((2*π)^(-(3/2):ℝ)*exp (-r^2/2))
  have hg : Measurable g := by unfold g; fun_prop
  let B := ∫⁻ r, g (r : Ioi (0:ℝ)) ∂τ
  have hmean (φ : V → ℝ≥0∞) (hφ : Measurable φ) : ∫⁻ u, φ u ∂angular = B*∫⁻ s, φ (s : Metric.sphere (0:V) 1) ∂σ := by
    have h1 : Measurable (Function.uncurry fun (s : V) (r : ℝ) => g r*φ s) :=
      (hg.comp measurable_snd).mul (hφ.comp measurable_fst)
    have hgs : Measurable fun r : Ioi (0:ℝ) => g r := hg.comp measurable_subtypeVal
    have hφs : Measurable fun s : Metric.sphere (0:V) 1 => φ s := hφ.comp measurable_subtypeVal
    rw [angular_mean hφ]
    change ∫⁻ x : V, g ‖x‖*φ (‖x‖⁻¹ • x) = _
    rw [polar_split h1,← lintegral_const_mul _ hφs]
    exact lintegral_congr fun s => lintegral_mul_const _ hgs
  have hone : B*σ univ = 1 := by
    have _ : IsProbabilityMeasure angular := angle_probability
    have h1 := hmean (fun _ => 1) measurable_const
    rw [lintegral_const,lintegral_const,measure_univ,one_mul,one_mul] at h1
    exact h1.symm
  have hin : Measurable fun r : ℝ => ∫⁻ u, H u r ∂angular := by
    have _ : IsProbabilityMeasure angular := angle_probability
    have h1 : Measurable fun q : ℝ × V => H q.2 q.1 := hH.comp (measurable_snd.prodMk measurable_fst)
    exact h1.lintegral_prod_right'
  have hHs : Measurable fun q : Ioi (0:ℝ) × Metric.sphere (0:V) 1 => H q.2 q.1 :=
    hH.comp ((measurable_subtypeVal.comp measurable_snd).prodMk (measurable_subtypeVal.comp measurable_fst))
  have hB : B ≠ ∞ := fun h => by
    rw [h] at hone
    rcases eq_or_ne (σ univ) 0 with h0 | h0
    · rw [h0,mul_zero] at hone; exact zero_ne_one hone
    · rw [ENNReal.top_mul h0] at hone; exact ENNReal.top_ne_one hone
  rw [polar_split hH,polar_split (H:=fun _ r => ∫⁻ u, H u r ∂angular) (hin.comp measurable_snd),lintegral_const]
  have h2 (r : Ioi (0:ℝ)) : ∫⁻ u, H u r ∂angular = B*∫⁻ s, H (s : Metric.sphere (0:V) 1) r ∂σ :=
    hmean (fun u => H u r) (hH.comp (measurable_id.prodMk measurable_const))
  simp_rw [h2]
  rw [lintegral_const_mul' _ _ hB,mul_right_comm,hone,one_mul]
  exact lintegral_lintegral_swap (hHs.comp (measurable_snd.prodMk measurable_fst)).aemeasurable

lemma angular_neg {φ : V → ℝ≥0∞} (hφ : Measurable φ) : ∫⁻ u, φ (-u) ∂angular = ∫⁻ u, φ u ∂angular := by
  have h := angular_isometry (LinearIsometryEquiv.neg ℝ (E := V))
  have h1 := lintegral_map (μ:=angular) hφ h.measurable
  rw [h.map_eq] at h1
  exact h1.symm

lemma post_half (p r u : V) : post ((1/2:ℝ) • p-r) ((1/2:ℝ) • p+r) u = (1/2:ℝ) • p+‖r‖ • u ∧
    post ((1/2:ℝ) • p-r) ((1/2:ℝ) • p+r) (-u) = (1/2:ℝ) • p-‖r‖ • u := by
  have hv : ((1/2:ℝ) • p-r)-((1/2:ℝ) • p+r) = (-2:ℝ) • r := by module
  have hn : ‖((1/2:ℝ) • p-r)-((1/2:ℝ) • p+r)‖ = 2*‖r‖ := by rw [hv,norm_smul]; norm_num
  unfold post
  rw [hn]
  constructor <;> module

/-- Two independent normal velocities keep their law when they collide with a uniform direction. -/
theorem pair_law {h : V × V → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ v, ∫⁻ w, h (v,w) ∂normal ∂normal =
      ∫⁻ v, ∫⁻ w, ∫⁻ u, h (post v w u,post v w (-u)) ∂angular ∂normal ∂normal := by
  have _ : IsProbabilityMeasure angular := angle_probability
  have hd : normal = volume.withDensity fun v => ENNReal.ofReal (bell v) := Tell.normal_density
  have hpost : Measurable fun q : (V × V) × V => ((post q.1.1 q.1.2 q.2,post q.1.1 q.1.2 (-q.2)) : V × V) := by
    unfold post; fun_prop
  let h' : V × V → ℝ≥0∞ := fun q => ∫⁻ u, h (post q.1 q.2 u,post q.1 q.2 (-u)) ∂angular
  have hh' : Measurable h' := (hh.comp hpost).lintegral_prod_right'
  -- momentum and half difference
  have hcoord (k : V × V → ℝ≥0∞) (hk : Measurable k) : ∫⁻ v, ∫⁻ w, k (v,w) ∂normal ∂normal =
      ∫⁻ p : V, ∫⁻ r : V, ENNReal.ofReal (bell ((1/2:ℝ) • p-r)*bell ((1/2:ℝ) • p+r))*k ((1/2:ℝ) • p-r,(1/2:ℝ) • p+r) := by
    let K : V × V → ℝ≥0∞ := fun q => ENNReal.ofReal (bell q.1*bell q.2)*k q
    have hK : Measurable K := by
      have h1 : Measurable bell := by unfold bell; fun_prop
      exact ((h1.comp measurable_fst).mul (h1.comp measurable_snd)).ennreal_ofReal.mul hk
    have h1 : ∫⁻ v, ∫⁻ w, k (v,w) ∂normal ∂normal = ∫⁻ v : V, ∫⁻ w : V, K (v,w) := by
      have hin : Measurable fun v : V => ∫⁻ w, k (v,w) ∂normal := by
        have : IsProbabilityMeasure normal := by unfold normal; infer_instance
        exact hk.lintegral_prod_right'
      rw [hd] at hin ⊢
      rw [lintegral_withDensity_eq_lintegral_mul _ bell_meas hin]
      refine lintegral_congr fun v => ?_
      have hkv : Measurable fun w : V => k (v,w) := hk.comp (measurable_const.prodMk measurable_id)
      rw [Pi.mul_apply,lintegral_withDensity_eq_lintegral_mul _ bell_meas hkv,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun w => ?_
      unfold K
      rw [Pi.mul_apply,ENNReal.ofReal_mul (bell_pos v).le,mul_assoc]
    have hKs : Measurable fun q : V × V => K (q.2-q.1,q.1) :=
      hK.comp ((measurable_snd.sub measurable_fst).prodMk measurable_fst)
    rw [h1,lintegral_lintegral_swap hK.aemeasurable]
    have h2 (w : V) : ∫⁻ v : V, K (v,w) = ∫⁻ p : V, K (p-w,w) :=
      (lintegral_sub_right_eq_self (fun v : V => K (v,w)) w).symm
    simp_rw [h2]
    rw [lintegral_lintegral_swap hKs.aemeasurable]
    refine lintegral_congr fun p => ?_
    rw [← lintegral_add_left_eq_self (fun w : V => K (p-w,w)) ((1/2:ℝ) • p)]
    refine lintegral_congr fun r => ?_
    have a1 : p-((1/2:ℝ) • p+r) = (1/2:ℝ) • p-r := by module
    rw [a1]
  change _ = ∫⁻ v, ∫⁻ w, h' (v,w) ∂normal ∂normal
  rw [hcoord h hh,hcoord h' hh']
  refine lintegral_congr fun p => ?_
  have hbell (r : V) : bell ((1/2:ℝ) • p-r)*bell ((1/2:ℝ) • p+r) =
      ((2*π)^(-(3/2):ℝ))^2*exp (-(‖p‖^2/2+2*‖r‖^2)/2) := by
    rw [bell_mul,norm_sub_sq_real,norm_add_sq_real,norm_smul]
    congr 3
    norm_num
    ring
  let G : ℝ → ℝ≥0∞ := fun r => ENNReal.ofReal (((2*π)^(-(3/2):ℝ))^2*exp (-(‖p‖^2/2+2*r^2)/2))
  have hG : Measurable G := by unfold G; fun_prop
  let H : V → ℝ → ℝ≥0∞ := fun s r => G r*h ((1/2:ℝ) • p-r • s,(1/2:ℝ) • p+r • s)
  have hH : Measurable (Function.uncurry H) := by
    refine (hG.comp measurable_snd).mul (hh.comp ?_)
    fun_prop
  have hleft (r : V) : ENNReal.ofReal (bell ((1/2:ℝ) • p-r)*bell ((1/2:ℝ) • p+r))*h ((1/2:ℝ) • p-r,(1/2:ℝ) • p+r) =
      H (‖r‖⁻¹ • r) ‖r‖ := by
    have e : ‖r‖ • ‖r‖⁻¹ • r = r := by
      rcases eq_or_ne r 0 with h0 | h0
      · rw [h0,smul_zero,smul_zero]
      · exact smul_inv_smul₀ (norm_ne_zero_iff.mpr h0) r
    unfold H G
    rw [hbell,e]
  have hright (r : V) : ∫⁻ u, H u ‖r‖ ∂angular =
      ENNReal.ofReal (bell ((1/2:ℝ) • p-r)*bell ((1/2:ℝ) • p+r))*h' ((1/2:ℝ) • p-r,(1/2:ℝ) • p+r) := by
    have hm : Measurable fun u : V => H u ‖r‖ := hH.of_uncurry_right
    rw [← angular_neg hm,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun u => ?_
    obtain ⟨e1,e2⟩ := post_half p r u
    unfold H G
    rw [e1,e2,hbell,smul_neg,sub_neg_eq_add,← sub_eq_add_neg]
  simp_rw [hleft]
  rw [radial_mean hH]
  exact lintegral_congr hright

variable {n : ℕ} {i j : Idx n}

lemma change_update (hij : i ≠ j) (x : Gas n) (a b u : V) :
    changePair i j (Function.update (Function.update x i a) j b) u =
      Function.update (Function.update x i (post a b u)) j (post a b (-u)) := by
  have h1 : Function.update (Function.update x i a) j b i = a := by
    rw [Function.update_of_ne hij,Function.update_self]
  have h2 : Function.update (Function.update x i a) j b j = b := Function.update_self _ _ _
  unfold changePair
  rw [h1,h2]
  funext k
  by_cases hj : k = j
  · subst hj; simp only [Function.update_self]
  by_cases hi : k = i
  · subst hi; simp only [Function.update_of_ne hij,Function.update_self]
  simp only [Function.update_of_ne hj,Function.update_of_ne hi]

/-- Independent normal velocities keep their law when one pair collides with a uniform direction. -/
theorem many_law (hij : i ≠ j) {g : Gas n → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, g x ∂free n = ∫⁻ x, ∫⁻ u, g (changePair i j x u) ∂angular ∂free n := by
  have _ : IsProbabilityMeasure angular := angle_probability
  have _ : IsProbabilityMeasure normal := by unfold normal; infer_instance
  let g' : Gas n → ℝ≥0∞ := fun x => ∫⁻ u, g (changePair i j x u) ∂angular
  have hg' : Measurable g' := (hg.comp (gas_change_meas i j)).lintegral_prod_right'
  have hpair (k : Gas n → ℝ≥0∞) (hk : Measurable k) (x : Gas n) :
      (∫⋯∫⁻_{i,j}, k ∂fun _ : Idx n => normal) x =
        ∫⁻ a, ∫⁻ b, k (Function.update (Function.update x i a) j b) ∂normal ∂normal := by
    rw [lmarginal_insert _ hk (by simpa using hij)]
    refine lintegral_congr fun a => ?_
    rw [lmarginal_singleton]
  refine lintegral_eq_of_lmarginal_eq {i,j} hg hg' (funext fun x => ?_)
  rw [hpair g hg x,hpair g' hg' x]
  have hup : Measurable fun q : V × V => Function.update (Function.update x i q.1) j q.2 := by
    refine Measurable.of_eval fun k => ?_
    by_cases hj : k = j
    · subst hj; simp only [Function.update_self]; exact measurable_snd
    by_cases hi : k = i
    · subst hi; simp only [Function.update_of_ne hij,Function.update_self]; exact measurable_fst
    simp only [Function.update_of_ne hj,Function.update_of_ne hi]
    exact measurable_const
  rw [pair_law (h:=fun q : V × V => g (Function.update (Function.update x i q.1) j q.2)) (hg.comp hup)]
  refine lintegral_congr fun a => lintegral_congr fun b => lintegral_congr fun u => ?_
  rw [change_update hij]

/-- A collision with a uniform direction preserves the uniform law on the shell. -/
theorem shell_law (hij : i ≠ j) {g : Gas n → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, g x ∂πN n = ∫⁻ x, ∫⁻ u, g (changePair i j x u) ∂angular ∂πN n := by
  have _ : IsProbabilityMeasure angular := angle_probability
  have hm : Measurable fun x : Gas n => ∫⁻ u, g (changePair i j x u) ∂angular :=
    (hg.comp (gas_change_meas i j)).lintegral_prod_right'
  have h1 : πN n = (free n).map gasRadial := rfl
  rw [h1,lintegral_map hg (radial_meas n),lintegral_map hm (radial_meas n),
    many_law hij (g:=fun x => g (gasRadial x)) (hg.comp (radial_meas n))]
  refine lintegral_congr fun x => lintegral_congr_ae ?_
  filter_upwards [angular_unit] with u hu
  exact congrArg g (radial_change hij x hu)

end KacRelaxation.Fast
