-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.FastProduction
public import KacRelaxation.Proofs.EntropyBasic
public import KacRelaxation.Proofs.Pair

@[expose] public section
noncomputable section
open Real Set MeasureTheory ProbabilityTheory InnerProductGeometry
open scoped ENNReal

namespace KacRelaxation.Fast

variable {n : ℕ} {δ γ d B : ℝ} {b : Kernel} {i j : Idx n} {f : Gas n → ℝ}

/-- For independent normal velocities the direction of the centred vector is independent of the
momentum and of the energy. -/
def Direction : Prop :=
  ∀ (n : ℕ) (Φ : Gas n → V × ℝ → ℝ≥0∞), Measurable (Function.uncurry Φ) →
    (∫⁻ x, Φ (gasRadial x) (∑ i, x i,energy x) ∂free n) =
      ∫⁻ v, ∫⁻ y, Φ v (∑ i, y i,energy y) ∂free n ∂πN n

/-- A thin shell around the sphere with momentum zero and energy 3N. -/
def shell (n : ℕ) (δ : ℝ) : Set (Gas n) := {x | ‖∑ i, x i‖ < δ ∧ |energy x - 3*Count n| < δ}

/-- The density of the uniform law on the shell. -/
def ref (n : ℕ) (δ : ℝ) (x : Gas n) : ℝ≥0∞ :=
  (shell n δ).indicator (fun _ => (free n (shell n δ))⁻¹) x

/-- A density on the sphere, extended to the shell. -/
def lift (δ : ℝ) (f : Gas n → ℝ) (x : Gas n) : ℝ≥0∞ :=
  ENNReal.ofReal (f (gasRadial x)) * ref n δ x

lemma energy_meas : Measurable (fun x : Gas n => energy x) := by unfold energy; fun_prop

lemma radial_meas (n : ℕ) : Measurable (gasRadial (n:=n)) := by
  unfold gasRadial energy center
  apply Measurable.of_eval
  intro i
  fun_prop

lemma shell_meas (n : ℕ) (δ : ℝ) : MeasurableSet (shell n δ) := by
  have h1 : Measurable (fun x : Gas n => ‖∑ i, x i‖) := by fun_prop
  have h2 : Measurable (fun x : Gas n => |energy x - 3*Count n|) :=
    (energy_meas.sub_const _).abs
  exact (measurableSet_lt h1 measurable_const).inter (measurableSet_lt h2 measurable_const)

lemma ref_meas (n : ℕ) (δ : ℝ) : Measurable (ref n δ) := measurable_const.indicator (shell_meas n δ)

lemma lift_meas (δ : ℝ) (hf : Measurable f) : Measurable (lift δ f) :=
  (hf.comp (radial_meas n)).ennreal_ofReal.mul (ref_meas n δ)

lemma shell_change (hij : i ≠ j) (x : Gas n) {u : V} (hu : ‖u‖ = 1) :
    changePair i j x u ∈ shell n δ ↔ x ∈ shell n δ := by
  obtain ⟨h1,h2⟩ := gas_conservation i j hij x u hu
  change ‖∑ k, changePair i j x u k‖ < δ ∧ _ ↔ _
  rw [h2,h1]; rfl

lemma ref_change (hij : i ≠ j) (x : Gas n) {u : V} (hu : ‖u‖ = 1) :
    ref n δ (changePair i j x u) = ref n δ x := by
  unfold ref
  by_cases h : x ∈ shell n δ
  · rw [indicator_of_mem h,indicator_of_mem ((shell_change hij x hu).mpr h)]
  · rw [indicator_of_notMem h,indicator_of_notMem fun h' => h ((shell_change hij x hu).mp h')]

lemma center_change (hij : i ≠ j) (x : Gas n) {u : V} (hu : ‖u‖ = 1) :
    center (changePair i j x u) = changePair i j (center x) u := by
  have hs := (gas_conservation i j hij x u hu).2
  have hp (a b m w : V) : post a b w - m = post (a-m) (b-m) w := by
    unfold post
    rw [sub_sub_sub_cancel_right]
    module
  funext k
  change changePair i j x u k - (Count n)⁻¹ • ∑ j', changePair i j x u j' = _
  rw [hs]
  by_cases h1 : k = j
  · subst h1; simp only [changePair,Function.update_self]; exact hp _ _ _ _
  by_cases h2 : k = i
  · subst h2; simp only [changePair,Function.update_of_ne h1,Function.update_self]; exact hp _ _ _ _
  simp only [changePair,Function.update_of_ne h1,Function.update_of_ne h2]; rfl

def scale (x : Gas n) : ℝ := √(3*Count n)/√(energy (center x))

lemma scale_change (hij : i ≠ j) (x : Gas n) {u : V} (hu : ‖u‖ = 1) :
    scale (changePair i j x u) = scale x := by
  unfold scale
  rw [center_change hij x hu,(gas_conservation i j hij (center x) u hu).1]

lemma radial_eq (x : Gas n) (k : Idx n) : gasRadial x k = scale x • center x k := rfl

lemma scale_nonneg (x : Gas n) : 0 ≤ scale x := by unfold scale; positivity

lemma post_scale {c : ℝ} (hc : 0 ≤ c) (a b u : V) : post (c • a) (c • b) u = c • post a b u := by
  unfold post
  rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg hc]
  module

/-- The projection to the sphere commutes with the collisions. -/
lemma radial_change (hij : i ≠ j) (x : Gas n) {u : V} (hu : ‖u‖ = 1) :
    gasRadial (changePair i j x u) = changePair i j (gasRadial x) u := by
  funext k
  rw [radial_eq,scale_change hij x hu,center_change hij x hu]
  by_cases h1 : k = j
  · subst h1; simp only [changePair,Function.update_self,radial_eq]
    exact (post_scale (scale_nonneg x) _ _ _).symm
  by_cases h2 : k = i
  · subst h2; simp only [changePair,Function.update_of_ne h1,Function.update_self,radial_eq]
    exact (post_scale (scale_nonneg x) _ _ _).symm
  simp only [changePair,Function.update_of_ne h1,Function.update_of_ne h2,radial_eq]

lemma rate_radial (γ : ℝ) (b : Kernel) (i j : Idx n) (x : Gas n) (u : V) (hx : 0 < scale x) :
    rate γ b (gasRadial x i) (gasRadial x j) u = scale x^γ * rate γ b (x i) (x j) u := by
  have h : gasRadial x i - gasRadial x j = scale x • (x i - x j) := by
    rw [radial_eq,radial_eq,← smul_sub]
    unfold center
    rw [sub_sub_sub_cancel_right]
  unfold rate
  rw [h,angle_smul_left_of_pos _ _ hx,norm_smul,Real.norm_eq_abs,abs_of_pos hx,
    mul_rpow hx.le (norm_nonneg _),mul_assoc]

/-- The generator on the sphere and the one for free velocities. -/
lemma generator_radial (γ : ℝ) (b : Kernel) (f : Gas n → ℝ) (x : Gas n) (hx : 0 < scale x) :
    gasGenerator γ b f (gasRadial x) =
      scale x^γ * gasGenerator γ b (fun y => f (gasRadial y)) x := by
  unfold gasGenerator
  rw [mul_left_comm]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [angular_unit] with u hu
  rw [rate_radial γ b i j x u hx,radial_change (Finset.mem_Ioi.mp hj).ne x hu]
  ring

lemma energy_center (x : Gas n) : energy (center x) = energy x - (Count n)⁻¹*‖∑ i, x i‖^2 := by
  have hN : Count n ≠ 0 := by unfold Count; positivity
  have h (i : Idx n) : ‖center x i‖^2 = ‖x i‖^2 - 2*(Count n)⁻¹*inner ℝ (x i) (∑ j, x j) +
      ((Count n)⁻¹)^2*‖∑ j, x j‖^2 := by
    unfold center
    rw [norm_sub_sq_real,inner_smul_right,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
    ring
  unfold energy
  simp only [h]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,← sum_inner,
    real_inner_self_eq_norm_sq,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  change _ - _ + Count n * _ = _
  field_simp
  ring

/-- On the shell the scale is close to 1. -/
lemma scale_near (hδ : 0 < δ) (hδ1 : δ ≤ 1) {x : Gas n} (hx : x ∈ shell n δ) :
    0 < scale x ∧ |scale x^2 - 1| ≤ δ := by
  have hN : 2 ≤ Count n := by unfold Count; push_cast; linarith [n.cast_nonneg (α:=ℝ)]
  obtain ⟨h1,h2⟩ := hx
  obtain ⟨h3,h4⟩ := abs_lt.mp h2
  have h5 : (Count n)⁻¹*‖∑ i, x i‖^2 ≤ δ := by
    have a1 : (Count n)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have a2 : ‖∑ i, x i‖^2 ≤ δ := by nlinarith [norm_nonneg (∑ i, x i)]
    calc _ ≤ 1*‖∑ i, x i‖^2 := mul_le_mul_of_nonneg_right a1 (sq_nonneg _)
      _ ≤ δ := by linarith
  have h6 : 0 ≤ (Count n)⁻¹*‖∑ i, x i‖^2 := by positivity
  have he := energy_center x
  have hE : 4 ≤ energy (center x) := by linarith
  have hE0 : 0 < energy (center x) := by linarith
  have hs : scale x^2 = 3*Count n/energy (center x) := by
    unfold scale
    rw [div_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt hE0.le]
  refine ⟨by unfold scale; positivity,?_⟩
  rw [hs,div_sub_one hE0.ne',abs_div,abs_of_pos hE0,div_le_iff₀ hE0]
  have : |3*Count n - energy (center x)| ≤ 2*δ := abs_le.mpr ⟨by linarith,by linarith⟩
  nlinarith

lemma scale_power (hγ : 0 ≤ γ) (hg : γ ≤ 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1) {x : Gas n}
    (hx : x ∈ shell n δ) : |scale x^γ - 1| ≤ δ := by
  obtain ⟨h0,h1⟩ := scale_near hδ hδ1 hx
  refine le_trans ?_ h1
  have h2 : scale x^2 = scale x^(2:ℝ) := by rw [← rpow_natCast]; norm_num
  rw [h2]
  rcases le_total 1 (scale x) with h | h
  · have a1 := one_le_rpow h hγ
    have a2 := rpow_le_rpow_of_exponent_le h (show γ ≤ 2 by linarith)
    rw [abs_of_nonneg (by linarith),abs_of_nonneg (by linarith)]
    linarith
  · have a1 := rpow_le_one h0.le h hγ
    have a2 := rpow_le_rpow_of_exponent_ge h0 h (show γ ≤ 2 by linarith)
    rw [abs_of_nonpos (by linarith),abs_of_nonpos (by linarith)]
    linarith

lemma shell_energy (hδ1 : δ ≤ 1) {x : Gas n} (hx : x ∈ shell n δ) : energy x ≤ 4*Count n := by
  have hN : 2 ≤ Count n := by unfold Count; push_cast; linarith [n.cast_nonneg (α:=ℝ)]
  linarith [(abs_lt.mp hx.2).2]

lemma ref_ne {x : Gas n} (h : ref n δ x ≠ 0) : x ∈ shell n δ := by
  by_contra hn; exact h (indicator_of_notMem hn _)

lemma ref_mem {x : Gas n} (h : x ∈ shell n δ) : ref n δ x ≠ 0 := by
  rw [ref,indicator_of_mem h]
  exact ENNReal.inv_ne_zero.mpr (measure_ne_top _ _)

lemma ref_le (x : Gas n) : ref n δ x ≤ (free n (shell n δ))⁻¹ := indicator_le_self' (fun _ _ => zero_le) x

lemma lift_zero (hd : 0 < d) (hf : ∀ v, d ≤ f v) (x : Gas n) : lift δ f x = 0 ↔ ref n δ x = 0 := by
  have : ENNReal.ofReal (f (gasRadial x)) ≠ 0 := (ENNReal.ofReal_pos.mpr (hd.trans_le (hf _))).ne'
  unfold lift
  simp [this]

lemma lift_conserved (hd : 0 < d) (hf : ∀ v, d ≤ f v) : Conserved (lift (n:=n) δ f) :=
  fun i j hij x u hu => by
    rw [lift_zero hd hf,lift_zero hd hf,ref_change hij x hu]

lemma lift_contained (hδ1 : δ ≤ 1) : Contained (lift (n:=n) δ f) := fun _x hx =>
  shell_energy hδ1 (ref_ne (right_ne_zero_of_mul hx))

lemma lift_upper (hf : ∀ v, f v ≤ B) (x : Gas n) : lift δ f x ≤ ENNReal.ofReal B * ref n δ x :=
  mul_le_mul' (ENNReal.ofReal_le_ofReal (hf _)) le_rfl

lemma lift_lower (hf : ∀ v, d ≤ f v) (x : Gas n) : ENNReal.ofReal d * ref n δ x ≤ lift δ f x :=
  mul_le_mul' (ENNReal.ofReal_le_ofReal (hf _)) le_rfl

/-- On the shell the projection has the uniform law of the sphere. -/
lemma lift_mean (h : Direction) (hpos : free n (shell n δ) ≠ 0) {Φ : Gas n → ℝ≥0∞}
    (hΦ : Measurable Φ) :
    (∫⁻ x, Φ (gasRadial x) * ref n δ x ∂free n) = ∫⁻ v, Φ v ∂πN n := by
  let S : Set (V × ℝ) := {p | ‖p.1‖ < δ ∧ |p.2 - 3*Count n| < δ}
  have hS : MeasurableSet S := by
    have h1 : Measurable (fun p : V × ℝ => ‖p.1‖) := by fun_prop
    have h2 : Measurable (fun p : V × ℝ => |p.2 - 3*Count n|) :=
      (measurable_snd.sub_const _).abs
    exact (measurableSet_lt h1 measurable_const).inter (measurableSet_lt h2 measurable_const)
  let g : V × ℝ → ℝ≥0∞ := S.indicator fun _ => (free n (shell n δ))⁻¹
  have hg : Measurable g := measurable_const.indicator hS
  have hr (x : Gas n) : ref n δ x = g (∑ i, x i,energy x) := by
    unfold ref g
    by_cases hx : x ∈ shell n δ
    · rw [indicator_of_mem hx,indicator_of_mem (show (∑ i, x i,energy x) ∈ S from hx)]
    · rw [indicator_of_notMem hx,indicator_of_notMem (show (∑ i, x i,energy x) ∉ S from hx)]
  have h1 := h n (fun v p => Φ v * g p) ((hΦ.comp measurable_fst).mul (hg.comp measurable_snd))
  have h2 : (∫⁻ y, ref n δ y ∂free n) = 1 := by
    unfold ref
    rw [lintegral_indicator_const (shell_meas n δ),ENNReal.inv_mul_cancel hpos (measure_ne_top _ _)]
  simp only [← hr] at h1
  rw [h1]
  refine lintegral_congr fun v => ?_
  rw [lintegral_const_mul _ (ref_meas n δ),h2,mul_one]

lemma ref_mass (hpos : free n (shell n δ) ≠ 0) : (∫⁻ y, ref n δ y ∂free n) = 1 := by
  unfold ref
  rw [lintegral_indicator_const (shell_meas n δ),ENNReal.inv_mul_cancel hpos (measure_ne_top _ _)]

lemma ref_finite (hpos : free n (shell n δ) ≠ 0) (x : Gas n) : ref n δ x ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.inv_ne_top.mpr hpos) (ref_le x)

lemma rel_mul {a r : ℝ≥0∞} (ha : a ≠ ∞) (hr : r ≠ ∞) : rel (a*r) r = r*rel a 1 := by
  rcases eq_or_ne r 0 with h0 | h0
  · rw [h0,mul_zero,rel_self,zero_mul]
  have hr0 : 0 < r.toReal := ENNReal.toReal_pos h0 hr
  rw [rel_of fun h => absurd h h0,rel_of fun h => absurd h one_ne_zero]
  nth_rewrite 3 [← ENNReal.ofReal_toReal hr]
  rw [← ENNReal.ofReal_mul hr0.le,ENNReal.toReal_mul,cost_eta hr0,cost_eta (by norm_num)]
  congr 1
  rw [mul_div_assoc,div_self hr0.ne',mul_one]
  simp

/-- The relative entropy on the shell is the entropy on the sphere. -/
lemma lift_entropy (h : Direction) (hpos : free n (shell n δ) ≠ 0) (hf : Measurable f) :
    (∫⁻ x, rel (lift δ f x) (ref n δ x) ∂free n) =
      ∫⁻ v, rel (ENNReal.ofReal (f v)) 1 ∂πN n := by
  have hm : Measurable (fun v => rel (ENNReal.ofReal (f v)) 1) :=
    rel_meas.comp (hf.ennreal_ofReal.prodMk measurable_const)
  rw [← lift_mean h hpos hm]
  refine lintegral_congr fun x => ?_
  unfold lift
  rw [rel_mul ENNReal.ofReal_ne_top (ref_finite hpos x),mul_comm]

lemma entropy_sphere {F : Gas n → ℝ} (hF : Density (πN n) F) (hd : 0 < d) (hf : Measurable f)
    (h1 : ∀ v, d ≤ f v) (h2 : ∀ v, f v ≤ B) (he : f =ᵐ[πN n] F) :
    (∫⁻ v, rel (ENNReal.ofReal (f v)) 1 ∂πN n) = ENNReal.ofReal (H (πN n) F) := by
  let _ := gas_probability n
  have hf0 (v : Gas n) : 0 < f v := hd.trans_le (h1 v)
  have hfi : Integrable f (πN n) := (density_integrable hF).congr he.symm
  have hlog : Integrable (fun v => f v*log (f v)) (πN n) := by
    refine (integrable_const (B*(|log d|+|log B|))).mono'
      (hf.mul (measurable_log.comp hf)).aestronglyMeasurable (ae_of_all _ fun v => ?_)
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (hf0 v)]
    have hB : 0 < B := (hf0 v).trans_le (h2 v)
    refine mul_le_mul (h2 v) ?_ (abs_nonneg _) hB.le
    have a1 := log_le_log hd (h1 v)
    have a2 := log_le_log (hf0 v) (h2 v)
    refine abs_le.mpr ⟨?_,?_⟩
    · linarith [neg_abs_le (log d),abs_nonneg (log B)]
    · linarith [le_abs_self (log B),abs_nonneg (log d)]
  have hr (v : Gas n) : rel (ENNReal.ofReal (f v)) 1 = ENNReal.ofReal (cost (f v) 1) := by
    rw [rel_of fun h => absurd h one_ne_zero,ENNReal.toReal_ofReal (hf0 v).le,ENNReal.toReal_one]
  have hci : Integrable (fun v => cost (f v) 1) (πN n) := by
    unfold cost
    simp only [log_one,mul_zero,sub_zero]
    exact (hlog.sub hfi).add (integrable_const 1)
  simp only [hr]
  rw [← ofReal_integral_eq_lintegral_ofReal hci (ae_of_all _ fun v =>
    cost_nonneg (hf0 v).le zero_le_one fun h => absurd h one_ne_zero)]
  congr 1
  have i1 : Integrable (fun v => f v*log (f v) - f v) (πN n) := hlog.sub hfi
  have hm : (∫ v, f v ∂πN n) = 1 := (integral_congr_ae he).trans hF.mass
  unfold cost
  simp only [log_one,mul_zero,sub_zero]
  rw [integral_add i1 (integrable_const 1),integral_sub hlog hfi,hm]
  simp only [integral_const,probReal_univ,smul_eq_mul,mul_one,sub_add_cancel]
  unfold H
  exact integral_congr_ae (he.mono fun v hv => by dsimp only; rw [hv])

end KacRelaxation.Fast
