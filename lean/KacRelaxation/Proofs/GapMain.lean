-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.GapLower
public import KacRelaxation.Proofs.GapShell
public import KacRelaxation.Proofs.DirectionLaw

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology InnerProductGeometry
open scoped ENNReal

namespace KacRelaxation.Shell

variable {n : ℕ} {γ : ℝ} {b k : Kernel} {u : Gas n → ℝ}

/-- Two states are linked by the collision flow. -/
theorem flow_local (h : CollisionGeometry) (angle : AxisAngleFormula)
    (hk : Angular k) (hs : SphereGap k) (hγ : 0 ≤ γ) {x : Gas n} (hx : x ∈ shellSet n) :
    ∃ y ∈ shellSet n, Linked (πN n) (fun u => ∑ e : Label n, flow γ k (e 0) (e 1) (gapSq u)) x y := by
  obtain ⟨ε,hε,w,y,hy,c₀,hc₀,U,hU,W,hW,hlow⟩ := walk_lower Fast.direction_law angle hx
  obtain ⟨C,hC,hturn⟩ := turn_flow (n:=n) h hk hs hγ hε
  obtain ⟨O,hO,hOo,hxO⟩ := _root_.mem_nhds_iff.mp hU
  let c := min c₀ 1
  have hc0 : c ≠ 0 := (lt_min (pos_iff_ne_zero.mpr hc₀) one_pos).ne'
  have hc1 : c ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  let M : ℝ≥0∞ := 2^w.length*(w.length*C)
  have hM : M ≠ ∞ := ENNReal.mul_ne_top (ENNReal.pow_ne_top (by norm_num)) (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hC)
  refine ⟨y,hy,O,hOo.mem_nhds hxO,W,hW,M/c,ENNReal.div_ne_top hM hc0,fun u hu => ?_⟩
  set Q := ∑ e : Label n, flow γ k (e 0) (e 1) (gapSq u)
  have h1 : c*between (πN n) O W u ≤ ∫⁻ p, walk ε w (gapSq u p) p ∂πN n := by
    unfold between
    rw [← lintegral_const_mul' _ _ hc1]
    refine le_trans ?_ (setLIntegral_le_lintegral O _)
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem hOo.measurableSet,ae_restrict_of_ae (gas_shell n)] with p hp hps
    refine (mul_le_mul' (min_le_left _ _) le_rfl).trans (hlow p (hO hp) hps (gapSq u p) ?_)
    exact (gapSq_meas hu).comp (measurable_const.prodMk measurable_id)
  have h2 : (w.map fun e => turnCost ε e u).sum ≤ w.length*(C*Q) := by
    have h3 := List.sum_le_length_nsmul (w.map fun e => turnCost ε e u) (C*Q) (fun t ht => by
      obtain ⟨e,_,rfl⟩ := List.mem_map.mp ht
      refine (hturn e u hu).trans (mul_le_mul' le_rfl ?_)
      exact Finset.single_le_sum (f:=fun e : Label n => flow γ k (e 0) (e 1) (gapSq u)) (fun _ _ => zero_le)
        (Finset.mem_univ e))
    rwa [List.length_map,nsmul_eq_mul] at h3
  have h4 : c*between (πN n) O W u ≤ M*Q := by
    refine h1.trans ((walk_cost h ε hu w).trans ((mul_le_mul' le_rfl h2).trans (le_of_eq ?_)))
    unfold M
    ring
  change _ ≤ M/c*Q
  rw [ENNReal.mul_comm_div,← mul_div_assoc]
  refine (ENNReal.le_div_iff_mul_le (Or.inl hc0) (Or.inl hc1)).mpr ?_
  rw [mul_comm]
  exact h4

/-- The variance is at most the mean square difference of two independent copies. -/
lemma variance_double {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {g : Ω → ℝ}
    (hg : Measurable g) (h2 : Integrable (fun x => (g x)^2) μ) :
    ENNReal.ofReal (∫ x, (g x-∫ y, g y ∂μ)^2 ∂μ) ≤ ∫⁻ p, ∫⁻ q, ENNReal.ofReal ((g p-g q)^2) ∂μ ∂μ := by
  have hg2 : MemLp g 2 μ := (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).mpr h2
  have h1 : Integrable g μ := hg2.integrable (by norm_num)
  set m := ∫ y, g y ∂μ
  have hexp (a : ℝ) : Integrable (fun q => (a-g q)^2) μ ∧ ∫ q, (a-g q)^2 ∂μ = a^2-2*a*m+∫ q, (g q)^2 ∂μ := by
    have e1 : (fun q => (a-g q)^2) = fun q => (a^2-2*a*g q)+(g q)^2 := funext fun q => by ring
    have i1 : Integrable (fun q => a^2-2*a*g q) μ := (integrable_const _).sub (h1.const_mul _)
    rw [e1]
    refine ⟨i1.add h2,?_⟩
    rw [integral_add i1 h2,integral_sub (integrable_const _) (h1.const_mul _),integral_const_mul,integral_const]
    simp [m]
  have hvar : m^2 ≤ ∫ q, (g q)^2 ∂μ := by
    have h3 : 0 ≤ ∫ q, (m-g q)^2 ∂μ := integral_nonneg fun q => sq_nonneg _
    rw [(hexp m).2] at h3
    nlinarith
  have hint : Integrable (fun x => (g x-m)^2) μ := by
    refine (hexp m).1.congr (ae_of_all _ fun q => ?_)
    change (m-g q)^2 = (g q-m)^2
    ring
  rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun x => sq_nonneg _)]
  refine lintegral_mono fun p => ?_
  rw [← ofReal_integral_eq_lintegral_ofReal (hexp (g p)).1 (ae_of_all _ fun x => sq_nonneg _),(hexp (g p)).2]
  exact ENNReal.ofReal_le_ofReal (by nlinarith)

/-- Only the values of the kernel for angles between zero and π occur in the jumps. -/
lemma jumps_congr (hb : ∀ θ ∈ Icc 0 π, b θ = k θ) (x : Gas n) : jumps n γ b x = jumps n γ k x := by
  unfold jumps
  refine Finset.sum_congr rfl fun e _ => ?_
  unfold pairJump
  congr 1
  congr 1
  funext s
  unfold rate
  rw [hb _ ⟨angle_nonneg _ _,angle_le_pi _ _⟩]

/-- Lemma 4.7, the spectral gap for a fixed number of particles, for every number of particles.
The constant can depend on the number of particles. -/
theorem fixed_gap (h : CollisionGeometry) (angle : AxisAngleFormula) (hγ : 0 ≤ γ)
    (hb : EvenProfile b) (n : ℕ) : ∃ A : ℝ, 0 < A ∧ Gap (πN n) (jumps n γ b) A := by
  have hp := gas_probability n
  obtain ⟨d,hd,_,hd0,⟨x,hx,hdx⟩,hbd⟩ := hb
  let k : Kernel := fun θ => d (cos θ)
  have hkc : Continuous k := hd.comp continuous_cos
  have hk : Angular k := ⟨hkc.measurable,fun θ _ => hd0 _⟩
  have hs : SphereGap k := sphere_gap hkc (t:=arccos x) (arccos_nonneg _) (arccos_le_pi _) (by
    change 0 < d (cos (arccos x))
    rw [cos_arccos hx.1.le hx.2.le]
    exact hdx)
  obtain ⟨C,hC,hall⟩ := link_all (πN n) (shellSet n) (compact_shell n) (shell_connected n) (gas_shell n)
    (fun x hx U hU => shell_support hx hU) _ (fun x hx => flow_local h angle hk hs hγ hx)
  refine ⟨C.toReal+1,by positivity,fun u hu hu2 => ?_⟩
  refine (variance_double hu hu2).trans ((hall u hu).trans ?_)
  have e1 : (∫⁻ x, ∫⁻ y, ENNReal.ofReal ((u y-u x)^2) ∂jumps n γ b x ∂πN n) =
      ∑ e : Label n, flow γ k (e 0) (e 1) (gapSq u) := by
    rw [← jump_form hk hu]
    exact lintegral_congr fun x => by rw [jumps_congr hbd]
  rw [e1]
  refine mul_le_mul' ?_ le_rfl
  calc C = ENNReal.ofReal C.toReal := (ENNReal.ofReal_toReal hC).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith)

/-- The case of at most four particles that the static estimates use. -/
theorem continuous_gap (h : CollisionGeometry) (angle : AxisAngleFormula) : ContinuousGap :=
  fun _ hγ _ _ hb n _ => fixed_gap h angle hγ hb n

end KacRelaxation.Shell
