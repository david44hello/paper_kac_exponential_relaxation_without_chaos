-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.FastLimit
public import KacRelaxation.Proofs.LimitLower
public import KacRelaxation.Proofs.TellLaw
public import KacRelaxation.Proofs.PruneResult

@[expose] public section
noncomputable section
open Real Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation.Shell

open Fast
variable {n : ℕ}

/-- The density of independent normal velocities is at most one. -/
lemma free_volume (A : Set (Gas n)) (hA : MeasurableSet A) : free n A ≤ volume A := by
  have h := Tell.pi_density (I:=Idx n) Tell.normal_density
  change (Measure.pi fun _ : Idx n => normal) A ≤ _
  rw [h,withDensity_apply _ hA]
  refine (lintegral_mono (g:=fun _ => 1) fun x => ?_).trans (by rw [setLIntegral_one])
  rw [← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal (Finset.prod_le_one₀ (fun i _ => (Tell.gauss_pos _).le) fun i _ => ?_)
  unfold Tell.gauss
  refine mul_le_one₀ ?_ (exp_pos _).le (exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖x i‖]))
  exact rpow_le_one_of_one_le_of_nonpos (by linarith [pi_gt_three]) (by norm_num)

/-- A scaled and shifted state of the shell has the direction of that state. -/
lemma radial_shift {v : Gas n} (hv : v ∈ shellSet n) {a : ℝ} (ha : 0 < a) (p : V) :
    gasRadial (a • v+fun _ => p) = v := by
  have hN : 0 < Count n := by unfold Count; positivity
  have hsum : ∑ j, (a • v+fun _ => p : Gas n) j = Count n • p := by
    simp only [Pi.add_apply,Pi.smul_apply]
    rw [Finset.sum_add_distrib,← Finset.smul_sum,hv.2,smul_zero,zero_add,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,← Nat.cast_smul_eq_nsmul ℝ]
  have hc : center (a • v+fun _ => p : Gas n) = a • v := by
    funext i
    unfold center
    rw [hsum,inv_smul_smul₀ hN.ne']
    simp
  have he : energy (a • v) = a^2*(3*Count n) := by
    rw [← hv.1]
    unfold energy
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [Pi.smul_apply,norm_smul,mul_pow,norm_eq_abs,sq_abs]
  funext i
  change (√(3*Count n)/√(energy (center (a • v+fun _ => p : Gas n)))) • center (a • v+fun _ => p : Gas n) i = v i
  have e4 : √(a^2*(3*Count n)) = a*√(3*Count n) := by rw [sqrt_mul (sq_nonneg a),sqrt_sq ha.le]
  rw [hc,he,e4,Pi.smul_apply,smul_smul]
  have h3 : √(3*Count n) ≠ 0 := (sqrt_pos.mpr (by positivity)).ne'
  have : √(3*Count n)/(a*√(3*Count n))*a = 1 := by field_simp
  rw [this,one_smul]

/-- The law on the shell is bounded near a point by the volume of the cone over a set. -/
theorem shell_chart (dir : Direction) {y : Gas n} {W : Set (Gas n)} (hW : W ∈ 𝓝 y) :
    ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∃ W' ∈ 𝓝 y, MeasurableSet W' ∧ ∀ S : Set (Gas n), MeasurableSet S →
      πN n (S ∩ W') ≤ K*volume (gasRadial ⁻¹' S ∩ W) := by
  have hN : 2 ≤ Count n := by unfold Count; push_cast; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  have hN0 : 0 < Count n := by linarith
  obtain ⟨c,hc,hlow⟩ := limit_lower
  obtain ⟨δ₀,hδ₀,hlow⟩ := hlow n
  obtain ⟨O,hO,hOo,hyO⟩ := mem_nhds_iff.mp hW
  have hcont : Continuous (Function.uncurry (rebuild (n:=n))) := by
    refine continuous_pi fun i => ?_
    unfold Function.uncurry rebuild
    fun_prop
  have h0 : rebuild y ((0:V),3*Count n) = y := by
    have h3 : √(3*Count n) ≠ 0 := (sqrt_pos.mpr (by positivity)).ne'
    funext i
    change (Count n)⁻¹ • (0:V) + (√(3*Count n-(Count n)⁻¹*‖(0:V)‖^2)/√(3*Count n)) • y i = y i
    rw [norm_zero,zero_pow (by norm_num),mul_zero,sub_zero,div_self h3,one_smul,smul_zero,zero_add]
  have hpre : (Function.uncurry (rebuild (n:=n))) ⁻¹' O ∈ 𝓝 (y,((0:V),3*Count n)) :=
    hcont.continuousAt.preimage_mem_nhds (by
      change O ∈ 𝓝 (rebuild y ((0:V),3*Count n))
      rw [h0]; exact hOo.mem_nhds hyO)
  obtain ⟨U₁,hU₁,U₂,hU₂,hsub⟩ := mem_nhds_prod_iff.mp hpre
  obtain ⟨δ₁,hδ₁,hball⟩ := Metric.mem_nhds_iff.mp hU₂
  obtain ⟨W',hW'1,hW'o,hyW'⟩ := mem_nhds_iff.mp hU₁
  let δ := min 1 (min δ₀ δ₁)
  have hδ : 0 < δ := lt_min one_pos (lt_min hδ₀ hδ₁)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hz : free n (shell n δ) ≠ 0 := by
    have h1 := hlow δ hδ ((min_le_right _ _).trans (min_le_left _ _))
    exact ((ENNReal.ofReal_pos.mpr (by positivity)).trans_le h1).ne'
  have hfin : free n (shell n δ) ≠ ∞ := by unfold free; exact measure_ne_top _ _
  refine ⟨(free n (shell n δ))⁻¹,ENNReal.inv_ne_top.mpr hz,W',hW'o.mem_nhds hyW',hW'o.measurableSet,fun S hS => ?_⟩
  let R : Set (V × ℝ) := {p | ‖p.1‖ < δ ∧ |p.2-3*Count n| < δ}
  have hR : MeasurableSet R := by
    have h1 : Measurable (fun p : V × ℝ => ‖p.1‖) := by fun_prop
    have h2 : Measurable (fun p : V × ℝ => |p.2-3*Count n|) := (measurable_snd.sub_const _).abs
    exact (measurableSet_lt h1 measurable_const).inter (measurableSet_lt h2 measurable_const)
  let Φ : Gas n → V × ℝ → ℝ≥0∞ := fun v p => (S ∩ W').indicator 1 v*R.indicator 1 p
  have hSW : MeasurableSet (S ∩ W') := hS.inter hW'o.measurableSet
  have hΦ : Measurable (Function.uncurry Φ) :=
    ((measurable_one.indicator hSW).comp measurable_fst).mul ((measurable_one.indicator hR).comp measurable_snd)
  have hd := dir n Φ hΦ
  have hrad : Measurable (gasRadial (n:=n)) := radial_meas n
  have hA : MeasurableSet (gasRadial ⁻¹' S ∩ O) := (hrad hS).inter hOo.measurableSet
  have hright : (∫⁻ v, ∫⁻ y, Φ v (∑ i, y i,energy y) ∂free n ∂πN n) = πN n (S ∩ W')*free n (shell n δ) := by
    have h1 (v : Gas n) : (∫⁻ y, Φ v (∑ i, y i,energy y) ∂free n) = (S ∩ W').indicator 1 v*free n (shell n δ) := by
      have hne : (S ∩ W').indicator (1 : Gas n → ℝ≥0∞) v ≠ ∞ := by
        by_cases hv : v ∈ S ∩ W'
        · rw [indicator_of_mem hv]; exact ENNReal.one_ne_top
        · rw [indicator_of_notMem hv]; exact ENNReal.zero_ne_top
      unfold Φ
      rw [lintegral_const_mul' _ _ hne]
      congr 1
      exact lintegral_indicator_one (Fast.shell_meas n δ)
    simp_rw [h1]
    rw [lintegral_mul_const' _ _ hfin,lintegral_indicator_one hSW]
  have hleft : (∫⁻ x, Φ (gasRadial x) (∑ i, x i,energy x) ∂free n) ≤ free n (gasRadial ⁻¹' S ∩ O) := by
    rw [← lintegral_indicator_one hA]
    refine lintegral_mono fun x => ?_
    by_cases hx : x ∈ shell n δ
    · by_cases hv : gasRadial x ∈ S ∩ W'
      · have hxA : x ∈ gasRadial ⁻¹' S ∩ O := by
          refine ⟨hv.1,?_⟩
          have hs : 0 < scale x := by
            have he := energy_center x
            have h1 := (abs_lt.mp hx.2).1
            have h2 : ‖∑ i, x i‖^2 ≤ 1 := by
              have := hx.1.le.trans hδ1
              nlinarith [norm_nonneg (∑ i, x i)]
            have h3 : (Count n)⁻¹*‖∑ i, x i‖^2 ≤ 1 := by
              have : (Count n)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
              calc (Count n)⁻¹*‖∑ i, x i‖^2 ≤ 1*1 := mul_le_mul this h2 (by positivity) (by norm_num)
                _ = 1 := one_mul 1
            have h4 : 0 < energy (center x) := by rw [he]; linarith
            unfold scale
            exact div_pos (sqrt_pos.mpr (by positivity)) (sqrt_pos.mpr h4)
          have h5 : (gasRadial x,((∑ i, x i),energy x)) ∈ U₁ ×ˢ U₂ := by
            refine ⟨hW'1 hv.2,hball ?_⟩
            rw [Metric.mem_ball,Prod.dist_eq]
            have h6 : δ ≤ δ₁ := (min_le_right _ _).trans (min_le_right _ _)
            exact max_lt (by rw [dist_zero_right]; exact hx.1.trans_le h6) (hx.2.trans_le h6)
          have h7 := hsub h5
          change rebuild (gasRadial x) (∑ i, x i,energy x) ∈ O at h7
          rwa [rebuild_radial x hs] at h7
        rw [indicator_of_mem hxA]
        have hxR : ((∑ i, x i),energy x) ∈ R := hx
        unfold Φ
        rw [indicator_of_mem hv,indicator_of_mem hxR]
        simp
      · unfold Φ
        rw [indicator_of_notMem hv,zero_mul]
        exact zero_le
    · have hxR : ((∑ i, x i),energy x) ∉ R := hx
      unfold Φ
      rw [indicator_of_notMem hxR,mul_zero]
      exact zero_le
  rw [hright] at hd
  have h1 : πN n (S ∩ W')*free n (shell n δ) ≤ volume (gasRadial ⁻¹' S ∩ W) :=
    (hd ▸ hleft).trans ((free_volume _ hA).trans (measure_mono (inter_subset_inter_right _ hO)))
  rw [mul_comm (free n (shell n δ))⁻¹,← div_eq_mul_inv]
  exact (ENNReal.le_div_iff_mul_le (Or.inl hz) (Or.inl hfin)).mpr h1

end KacRelaxation.Shell
