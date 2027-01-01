-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.GapCap
public import KacRelaxation.Proofs.GapChart
public import KacRelaxation.Proofs.LinkChain
public import KacRelaxation.Proofs.WordLocal

@[expose] public section
noncomputable section
open Real Set MeasureTheory ProbabilityTheory Filter Topology Metric InnerProductGeometry
open scoped ENNReal

namespace KacRelaxation.Shell

variable {n : ℕ}

instance normal_open : (stdGaussian V).IsOpenPosMeasure := by
  constructor
  intro U hU hne h0
  have h1 : stdGaussian V = volume.withDensity fun v => ENNReal.ofReal (Fast.bell v) := Tell.normal_density
  rw [h1,withDensity_apply _ hU.measurableSet,lintegral_eq_zero_iff Fast.bell_meas] at h0
  have h2 : ∀ᵐ v ∂(volume.restrict U : Measure V), False := by
    filter_upwards [h0] with v hv
    exact (ENNReal.ofReal_pos.mpr (Fast.bell_pos v)).ne' hv
  rw [ae_iff] at h2
  simp only [not_false_eq_true,ofPred_true,Measure.restrict_apply_univ] at h2
  exact (hU.measure_pos volume hne).ne' h2

/-- An open part of the image has a positive measure if the map is continuous at one point over it. -/
lemma map_positive {X Y : Type} [TopologicalSpace X] [MeasurableSpace X] [TopologicalSpace Y] [MeasurableSpace Y]
    {μ : Measure X} [μ.IsOpenPosMeasure] {f : X → Y} (hf : Measurable f) {x : X} (hc : ContinuousAt f x)
    {U : Set Y} (hU : U ∈ 𝓝 (f x)) : μ.map f U ≠ 0 := by
  have h1 : μ (f ⁻¹' U) ≠ 0 := (Measure.measure_pos_of_mem_nhds μ (hc.preimage_mem_nhds hU)).ne'
  exact ((pos_iff_ne_zero.mpr h1).trans_le (Measure.le_map_apply hf.aemeasurable U)).ne'

lemma shell_fixed {x : Gas n} (hx : x ∈ shellSet n) : gasRadial x = x := by
  have h := radial_shift hx one_pos 0
  rw [one_smul] at h
  have e : (x+fun _ => (0:V)) = x := add_zero x
  rwa [e] at h

lemma radial_continuous {x : Gas n} (hx : energy (center x) ≠ 0) : ContinuousAt (gasRadial (n:=n)) x := by
  have hc : Continuous (center (n:=n)) := by unfold center; fun_prop
  have he : Continuous fun x : Gas n => √(energy (center x)) := by
    unfold energy
    exact (continuous_finsetSum _ fun i _ => (((continuous_apply i).comp hc).norm.pow 2)).sqrt
  have hs : √(energy (center x)) ≠ 0 := by
    have h0 : 0 ≤ energy (center x) := by unfold energy; positivity
    exact (sqrt_pos.mpr (lt_of_le_of_ne h0 hx.symm)).ne'
  refine continuousAt_pi.mpr fun i => ?_
  exact (continuousAt_const.div he.continuousAt hs).smul ((continuous_apply i).comp hc).continuousAt

lemma shell_center {x : Gas n} (hx : x ∈ shellSet n) : center x = x := by
  funext i
  unfold center
  rw [hx.2,smul_zero,sub_zero]

/-- Each open part of the shell has a positive probability. -/
theorem shell_support {x : Gas n} (hx : x ∈ shellSet n) {U : Set (Gas n)} (hU : U ∈ 𝓝 x) : πN n U ≠ 0 := by
  have hN : 0 < Count n := by unfold Count; positivity
  have hopen : (Measure.pi fun _ : Idx n => stdGaussian V).IsOpenPosMeasure := Measure.pi.isOpenPosMeasure _
  refine map_positive (μ:=Measure.pi fun _ : Idx n => stdGaussian V) (Fast.radial_meas n) (x:=x) (radial_continuous ?_) ?_
  · rw [shell_center hx,hx.1]; positivity
  · rwa [shell_fixed hx]

/-- Removal of the mean, as a linear map. -/
def centerMap (n : ℕ) : Gas n →ₗ[ℝ] Gas n where
  toFun := center
  map_add' x y := by
    funext i
    simp only [center,Pi.add_apply,Finset.sum_add_distrib,smul_add]
    abel
  map_smul' c x := by
    funext i
    simp only [center,Pi.smul_apply,← Finset.smul_sum,RingHom.id_apply,smul_sub]
    rw [smul_comm]

/-- The shell is connected. -/
theorem shell_connected (n : ℕ) : IsPreconnected (shellSet n) := by
  have hN : 0 < Count n := by unfold Count; positivity
  let K := LinearMap.ker (centerMap n)
  have hrank : 1 < Module.rank ℝ (Gas n ⧸ K) := by
    rw [(centerMap n).quotKerEquivRange.rank_eq]
    let T : V →ₗ[ℝ] LinearMap.range (centerMap n) :=
      (centerMap n).rangeRestrict.comp (LinearMap.single ℝ (fun _ : Idx n => V) 0)
    have hT : Function.Injective T := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      have h1 : center (Pi.single 0 v : Gas n) = 0 := congrArg Subtype.val hv
      have h2 := congrFun h1 1
      unfold center at h2
      rw [Finset.sum_pi_single' (0:Idx n) v Finset.univ] at h2
      simp only [Finset.mem_univ,ite_true,Pi.zero_apply,Pi.single_eq_of_ne (Fin.zero_ne_one (n:=n)).symm,zero_sub,
        neg_eq_zero] at h2
      exact (smul_eq_zero.mp h2).resolve_left (inv_ne_zero hN.ne')
    refine lt_of_lt_of_le ?_ (LinearMap.rank_le_of_injective T hT)
    rw [rank_eq_card_basis (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,Fintype.card_fin]
    norm_num
  have hc := (isConnected_compl_of_one_lt_codim hrank).isPreconnected
  have hne {x : Gas n} (hx : x ∈ (K : Set (Gas n))ᶜ) : energy (center x) ≠ 0 := by
    intro h
    refine hx (LinearMap.mem_ker.mpr ?_)
    change center x = 0
    unfold energy at h
    funext i
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg ‖center x j‖).mp h i (Finset.mem_univ i)
    exact norm_eq_zero.mp (pow_eq_zero_iff (by norm_num) |>.mp h1)
  have himage : gasRadial '' (K : Set (Gas n))ᶜ = shellSet n := by
    ext v
    constructor
    · rintro ⟨x,hx,rfl⟩
      have h0 : 0 < energy (center x) :=
        lt_of_le_of_ne (by unfold energy; positivity) (hne hx).symm
      have hcs : ∑ i, center x i = 0 := by
        simp only [center,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin]
        rw [← Nat.cast_smul_eq_nsmul ℝ,smul_smul]
        change (∑ i, x i)-(Count n*(Count n)⁻¹) • ∑ i, x i = 0
        rw [mul_inv_cancel₀ hN.ne',one_smul,sub_self]
      constructor
      · calc energy (gasRadial x) = (√(3*Count n)/√(energy (center x)))^2*energy (center x) := by
              simp only [energy,gasRadial,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,Finset.mul_sum]
          _ = _ := by rw [div_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt h0.le,div_mul_cancel₀ _ h0.ne']
      · simp only [gasRadial,← Finset.smul_sum,hcs,smul_zero]
    · intro hv
      refine ⟨v,fun h => ?_,shell_fixed hv⟩
      have h1 : center v = 0 := LinearMap.mem_ker.mp h
      have h2 := hv.1
      rw [← shell_center hv,h1] at h2
      have h3 : energy (0 : Gas n) = 0 := by unfold energy; simp
      rw [h3] at h2
      linarith
  rw [← himage]
  exact hc.image _ fun x hx => (radial_continuous (hne hx)).continuousWithinAt

lemma normal_exists {x : V} (hx : x ≠ 0) : ∃ e : V, e ≠ 0 ∧ inner ℝ x e = 0 := by
  have hf3 : Fact (Module.finrank ℝ V = 2+1) := ⟨by rw [finrank_euclideanSpace,Fintype.card_fin]⟩
  have hf : Module.finrank ℝ (Submodule.span ℝ ({x} : Set V))ᗮ = 2 := Submodule.finrank_orthogonal_span_singleton hx
  have hne : (Submodule.span ℝ ({x} : Set V))ᗮ ≠ ⊥ := fun h => by
    rw [h,finrank_bot] at hf
    omega
  obtain ⟨e,he,he0⟩ := (Submodule.ne_bot_iff _).mp hne
  exact ⟨e,he0,Submodule.mem_orthogonal_singleton_iff_inner_right.mp he⟩

/-- A unit vector at a given angle. -/
lemma angle_partner {x : V} (hx1 : ‖x‖ = 1) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ π) :
    ∃ y : V, ‖y‖ = 1 ∧ angle x y = t := by
  have hx0 : x ≠ 0 := norm_pos_iff.mp (by rw [hx1]; norm_num)
  obtain ⟨e,he0,he⟩ := normal_exists hx0
  let e' := ‖e‖⁻¹ • e
  have he1 : ‖e'‖ = 1 := by
    unfold e'
    rw [norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ (norm_ne_zero_iff.mpr he0)]
  have he2 : inner ℝ x e' = 0 := by unfold e'; rw [real_inner_smul_right,he,mul_zero]
  have hy1 : ‖cos t • x+sin t • e'‖ = 1 := by
    have h1 : ‖cos t • x+sin t • e'‖^2 = 1 := by
      rw [norm_add_sq_real,norm_smul,norm_smul,hx1,he1,real_inner_smul_left,real_inner_smul_right,he2,
        mul_one,mul_one,norm_eq_abs,norm_eq_abs,sq_abs,sq_abs]
      nlinarith [sin_sq_add_cos_sq t]
    nlinarith [norm_nonneg (cos t • x+sin t • e')]
  refine ⟨_,hy1,?_⟩
  have h1 : inner ℝ x (cos t • x+sin t • e') = cos t := by
    rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,he2,real_inner_self_eq_norm_sq,hx1]
    ring
  unfold angle
  rw [h1,hx1,hy1,mul_one,div_one,arccos_cos ht0 ht1]

/-- Mean square difference on the sphere with a weight that depends on the angle. -/
def sphereForm (k : Kernel) (g : V → ℝ) : ℝ≥0∞ :=
  ∫⁻ p, ∫⁻ q, ENNReal.ofReal (k (angle p q))*ENNReal.ofReal ((g p-g q)^2) ∂angular ∂angular

lemma sphere_positive {x : V} (hx1 : ‖x‖ = 1) {U : Set V} (hU : U ∈ 𝓝 x) : angular U ≠ 0 := by
  have hx0 : ‖x‖ ≠ 0 := by rw [hx1]; norm_num
  have hm : Measurable fun v : V => ‖v‖⁻¹ • v := measurable_norm.inv.smul measurable_id
  refine map_positive (μ:=stdGaussian V) hm (x:=x) ((continuous_norm.continuousAt.inv₀ hx0).smul continuousAt_id) ?_
  change U ∈ 𝓝 (‖x‖⁻¹ • x)
  rw [hx1,inv_one,one_smul]
  exact hU

/-- A weight with a positive lower bound on a box controls the mean square difference on that box. -/
lemma weight_between {μ : Measure V} (κ : V → V → ℝ≥0∞) {c : ℝ≥0∞} (hc0 : c ≠ 0) (hc : c ≠ ∞) {U W : Set V}
    (hU : MeasurableSet U) (hW : MeasurableSet W) (h : ∀ p ∈ U, ∀ q ∈ W, c ≤ κ p q) (g : V → ℝ) :
    between μ U W g ≤ c⁻¹*∫⁻ p, ∫⁻ q, κ p q*ENNReal.ofReal ((g p-g q)^2) ∂μ ∂μ := by
  have h1 : c*between μ U W g ≤ ∫⁻ p, ∫⁻ q, κ p q*ENNReal.ofReal ((g p-g q)^2) ∂μ ∂μ := by
    unfold between
    rw [← lintegral_const_mul' _ _ hc]
    refine (setLIntegral_mono' hU fun p hp => ?_).trans (setLIntegral_le_lintegral _ _)
    rw [← lintegral_const_mul' _ _ hc]
    refine (setLIntegral_mono' hW fun q hq => ?_).trans (setLIntegral_le_lintegral _ _)
    exact mul_le_mul' (h p hp q hq) le_rfl
  rw [mul_comm c⁻¹,← div_eq_mul_inv]
  refine (ENNReal.le_div_iff_mul_le (Or.inl hc0) (Or.inl hc)).mpr ?_
  rw [mul_comm]
  exact h1

lemma angle_box {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] {k : ℝ → ℝ} (hk : Continuous k)
    {x y : G} (hx0 : x ≠ 0) (hy0 : y ≠ 0) {r : ℝ}
    (hr : r < k (angle x y)) : ∃ U W : Set G, IsOpen U ∧ x ∈ U ∧ IsOpen W ∧ y ∈ W ∧
      ∀ p ∈ U, ∀ q ∈ W, r < k (angle p q) := by
  have hang : ContinuousAt (fun p : G × G => angle p.1 p.2) (x,y) := continuousAt_angle hx0 hy0
  have hcont : ContinuousAt (fun p : G × G => k (angle p.1 p.2)) (x,y) := hk.continuousAt.comp hang
  have hnear : ∀ᶠ p : G × G in 𝓝 (x,y), r < k (angle p.1 p.2) := hcont.eventually_const_lt hr
  obtain ⟨U,W,hU,hxU,hW,hyW,h⟩ := mem_nhds_prod_iff'.mp hnear
  refine ⟨U,W,hU,hxU,hW,hyW,fun p hp q hq => ?_⟩
  have h1 : (p,q) ∈ {p : G × G | r < k (angle p.1 p.2)} := h (Set.mk_mem_prod hp hq)
  exact h1

lemma sphere_local {k : Kernel} (hk : Continuous k) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ π) (hkt : 0 < k t)
    {x : V} (hx1 : ‖x‖ = 1) : ∃ y : V, ‖y‖ = 1 ∧ Linked angular (sphereForm k) x y := by
  obtain ⟨y,hy1,hang⟩ := angle_partner hx1 ht0 ht1
  have hx0 : x ≠ 0 := norm_pos_iff.mp (by rw [hx1]; norm_num)
  have hy0 : y ≠ 0 := norm_pos_iff.mp (by rw [hy1]; norm_num)
  obtain ⟨U,W,hU,hxU,hW,hyW,h⟩ := angle_box hk hx0 hy0 (r:=k t/2) (by rw [hang]; linarith)
  have hq : 0 < ENNReal.ofReal (k t/2) := ENNReal.ofReal_pos.mpr (by linarith)
  refine ⟨y,hy1,U,hU.mem_nhds hxU,W,hW.mem_nhds hyW,(ENNReal.ofReal (k t/2))⁻¹,ENNReal.inv_ne_top.mpr hq.ne',
    fun u _ => ?_⟩
  exact weight_between (fun p q => ENNReal.ofReal (k (angle p q))) hq.ne' ENNReal.ofReal_ne_top hU.measurableSet
    hW.measurableSet (fun p hp q hq => ENNReal.ofReal_le_ofReal (h p hp q hq).le) u

/-- A continuous kernel that is positive at one angle controls the variance on the sphere of directions. -/
theorem sphere_gap {k : Kernel} (hk : Continuous k) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ π) (hkt : 0 < k t) :
    SphereGap k := by
  have hp := angle_probability
  have hrank : 1 < Module.rank ℝ V := by
    rw [rank_eq_card_basis (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,Fintype.card_fin]
    norm_num
  have hone {x : V} (hx : x ∈ sphere (0:V) 1) : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx
  have hae : ∀ᵐ x ∂angular, x ∈ sphere (0:V) 1 := by
    filter_upwards [angular_unit] with x hx
    exact mem_sphere_zero_iff_norm.mpr hx
  have hloc : ∀ x ∈ sphere (0:V) 1, ∃ y ∈ sphere (0:V) 1, Linked angular (sphereForm k) x y := fun x hx => by
    obtain ⟨y,hy,h⟩ := sphere_local hk ht0 ht1 hkt (hone hx)
    exact ⟨y,mem_sphere_zero_iff_norm.mpr hy,h⟩
  exact link_all angular (sphere (0:V) 1) (isCompact_sphere _ _) (isPreconnected_sphere hrank _ _)
    hae (fun x hx U hU => sphere_positive (hone hx) hU) (sphereForm k) hloc

end KacRelaxation.Shell
