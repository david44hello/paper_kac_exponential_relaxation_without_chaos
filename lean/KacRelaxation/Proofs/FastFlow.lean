-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.FastShell

@[expose] public section
noncomputable section
open Real Set MeasureTheory ProbabilityTheory InnerProductGeometry
open scoped ENNReal

namespace KacRelaxation.Fast

variable {n : ℕ} {l δ γ d A B C₀ : ℝ} {b : Kernel} {i j : Idx n} {f : Gas n → ℝ}

/-- A signed mean as a difference of two means in [0,∞]. -/
lemma real_split {α : Type*} [MeasurableSpace α] {m : Measure α} {G : α → ℝ≥0∞} {ψ : α → ℝ}
    (hG : Measurable G) (hGf : ∀ x, G x ≠ ∞) (hψ : Measurable ψ)
    (hfin : (∫⁻ x, G x * ENNReal.ofReal |ψ x| ∂m) ≠ ∞) :
    Integrable (fun x => (G x).toReal*ψ x) m ∧
      (∫ x, (G x).toReal*ψ x ∂m) = (∫⁻ x, G x * ENNReal.ofReal (ψ x) ∂m).toReal -
        (∫⁻ x, G x * ENNReal.ofReal (-ψ x) ∂m).toReal := by
  have hm : Measurable (fun x => (G x).toReal*ψ x) := hG.ennreal_toReal.mul hψ
  have he (x : α) (y : ℝ) : ENNReal.ofReal ((G x).toReal*y) = G x * ENNReal.ofReal y := by
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_toReal (hGf x)]
  have hi : Integrable (fun x => (G x).toReal*ψ x) m := by
    refine ⟨hm.aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_norm]
    refine lt_of_le_of_lt (le_of_eq (lintegral_congr fun x => ?_)) hfin.lt_top
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg ENNReal.toReal_nonneg,he]
  refine ⟨hi,?_⟩
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi]
  congr 2
  · exact lintegral_congr fun x => he x _
  · refine lintegral_congr fun x => ?_
    rw [← mul_neg]
    exact he x _

lemma split_finite {α : Type*} [MeasurableSpace α] {m : Measure α} {G : α → ℝ≥0∞} {ψ : α → ℝ}
    (hfin : (∫⁻ x, G x * ENNReal.ofReal |ψ x| ∂m) ≠ ∞) :
    (∫⁻ x, G x * ENNReal.ofReal (ψ x) ∂m) ≠ ∞ ∧ (∫⁻ x, G x * ENNReal.ofReal (-ψ x) ∂m) ≠ ∞ :=
  ⟨ne_top_of_le_ne_top hfin (lintegral_mono fun x =>
      mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (le_abs_self _))),
    ne_top_of_le_ne_top hfin (lintegral_mono fun x =>
      mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (neg_le_abs _)))⟩

variable {Φ Ψ : Gas n → Gas n → ℝ≥0∞}

lemma flux_prod (hb : Angular b) (hΦ : Measurable (Function.uncurry Φ)) :
    flux γ b i j Φ = ∫⁻ p, hit γ b i j p.1 p.2 * Φ p.1 (changePair i j p.1 p.2)
      ∂(free n).prod angular := by
  let _ := angle_probability
  exact (lintegral_prod (fun p : Gas n × V => hit γ b i j p.1 p.2 * Φ p.1 (changePair i j p.1 p.2))
    (flux_joint hb γ i j hΦ).aemeasurable).symm

lemma flux_mono (h : ∀ x u, ‖u‖ = 1 → hit γ b i j x u * Φ x (changePair i j x u) ≤
    hit γ b i j x u * Ψ x (changePair i j x u)) : flux γ b i j Φ ≤ flux γ b i j Ψ :=
  lintegral_mono fun x => lintegral_mono_ae (angular_unit.mono fun u hu => h x u hu)

lemma flux_unit (h : ∀ x u, ‖u‖ = 1 → Φ x (changePair i j x u) = Ψ x (changePair i j x u)) :
    flux γ b i j Φ = flux γ b i j Ψ :=
  lintegral_congr fun x => lintegral_congr_ae (angular_unit.mono fun u hu => by
    dsimp only; rw [h x u hu])

/-- Largest rate of one pair for a state on the shell. -/
def topRate (n : ℕ) (γ A : ℝ) : ℝ := (√(8*Count n))^γ*A

lemma topRate_nonneg (hA : 0 ≤ A) : 0 ≤ topRate n γ A := by unfold topRate; positivity

lemma rate_top (hγ : 0 ≤ γ) (hA : ∀ θ ∈ Icc (0:ℝ) π, b θ ≤ A) (hb : Angular b) (hij : i ≠ j)
    {x : Gas n} (hx : energy x ≤ 4*Count n) (u : V) :
    rate γ b (x i) (x j) u ≤ topRate n γ A := by
  have hθ : angle (x i - x j) u ∈ Icc (0:ℝ) π := ⟨angle_nonneg _ _,angle_le_pi _ _⟩
  have h2 : ‖x i‖^2 + ‖x j‖^2 ≤ energy x := by
    have := Finset.sum_le_sum_of_subset_of_nonneg (s:={i,j}) (t:=Finset.univ)
      (f:=fun k => ‖x k‖^2) (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
    rwa [Finset.sum_pair hij] at this
  have h1 : ‖x i - x j‖ ≤ √(8*Count n) := by
    refine Real.le_sqrt_of_sq_le ?_
    have a1 := norm_sub_le (x i) (x j)
    have a2 : ‖x i - x j‖^2 ≤ (‖x i‖+‖x j‖)^2 := pow_le_pow_left₀ (norm_nonneg _) a1 2
    nlinarith [sq_nonneg (‖x i‖-‖x j‖)]
  exact mul_le_mul (rpow_le_rpow (norm_nonneg _) h1 hγ) (hA _ hθ) (hb.2 _ hθ) (by positivity)

lemma hit_top (hγ : 0 ≤ γ) (hA : ∀ θ ∈ Icc (0:ℝ) π, b θ ≤ A) (hb : Angular b) (hij : i ≠ j)
    {x : Gas n} (hx : energy x ≤ 4*Count n) (u : V) :
    hit γ b i j x u ≤ ENNReal.ofReal (topRate n γ A) :=
  ENNReal.ofReal_le_ofReal (rate_top hγ hA hb hij hx u)

/-- The conditional mean is monotone and linear. -/
lemma hide_mono {F G : Gas n → ℝ≥0∞} (h : ∀ x, F x ≤ G x) (J : Finset (Idx n)) (x : Gas n) :
    hide l J F x ≤ hide l J G x := lintegral_mono fun _ => h _

lemma hide_const {G : Gas n → ℝ≥0∞} (hG : Measurable G) (c : ℝ≥0∞) (J : Finset (Idx n)) (x : Gas n) :
    hide l J (fun y => c*G y) x = c*hide l J G x :=
  lintegral_const_mul _ ((hG.comp (mix_right l x)).comp measurable_updateFinset)

lemma seen_order (hf : Measurable f) (h1 : ∀ v, d ≤ f v) (h2 : ∀ v, f v ≤ B) (x : Gas n) :
    ENNReal.ofReal d * seen l (ref n δ) x ≤ seen l (lift δ f) x ∧
      seen l (lift δ f) x ≤ ENNReal.ofReal B * seen l (ref n δ) x := by
  unfold seen
  rw [← hide_const (ref_meas n δ),← hide_const (ref_meas n δ)]
  exact ⟨hide_mono (lift_lower h1) _ x,hide_mono (lift_upper h2) _ x⟩

/-- Logarithm of the density of the fast data. -/
def logSeen (l δ : ℝ) (f : Gas n → ℝ) (x : Gas n) : ℝ := log (seen l (lift δ f) x).toReal

lemma logSeen_meas (hl : 0 < l) (hf : Measurable f) : Measurable (logSeen l δ f) :=
  measurable_log.comp (hide_meas ∅ hl (lift_meas δ hf)).ennreal_toReal

lemma logSeen_sees (l δ : ℝ) (f : Gas n → ℝ) (φ : ℝ → ℝ≥0∞) :
    Sees l ∅ (fun x => φ (logSeen l δ f x)) := fun x y h => by
  have he : seen l (lift δ f) x = seen l (lift δ f) y := hide_sees l ∅ _ x y h
  change φ (log (seen l (lift δ f) x).toReal) = φ (log (seen l (lift δ f) y).toReal)
  rw [he]

def logBound (d B C₀ : ℝ) : ℝ := C₀*(|log d|+|log B|)+(1+C₀^2)

lemma mul_log_bound {y : ℝ} (hy : 0 ≤ y) : y*|log y| ≤ 1+y^2 := by
  rcases hy.eq_or_lt with h | hy
  · rw [← h]; simp
  rcases le_total 1 y with h | h
  · rw [abs_of_nonneg (log_nonneg h)]
    have := mul_le_mul_of_nonneg_left (log_le_self hy.le) hy.le
    nlinarith
  · rw [abs_of_nonpos (log_nonpos hy.le h),← log_inv]
    have h1 := mul_le_mul_of_nonneg_left (log_le_self (inv_pos.mpr hy).le) hy.le
    rw [mul_inv_cancel₀ hy.ne'] at h1
    nlinarith [sq_nonneg y]

/-- The logarithm of the density of the data is integrable on the shell, uniformly. -/
lemma log_mean (hl : 0 < l) (hf : Measurable f) (hd : 0 < d) (h1 : ∀ v, d ≤ f v)
    (h2 : ∀ v, f v ≤ B) (hC : 1 ≤ C₀) (hR : ∀ x, seen l (ref n δ) x ≤ ENNReal.ofReal C₀) :
    (∫⁻ x, ref n δ x * ENNReal.ofReal |logSeen l δ f x| ∂free n) ≤
      ENNReal.ofReal (logBound d B C₀) := by
  have hℓ : Measurable (fun x => ENNReal.ofReal |logSeen l δ f x|) := by
    have := logSeen_meas (δ:=δ) hl hf
    exact (this.abs).ennreal_ofReal
  have hB : 0 < B := hd.trans_le ((h1 0).trans (h2 0))
  rw [hide_mean hl (ref_meas n δ) hℓ (logSeen_sees l δ f fun y => ENNReal.ofReal |y|)]
  refine (lintegral_mono (g:=fun _ => ENNReal.ofReal (logBound d B C₀)) fun x => ?_).trans_eq
    (by simp)
  obtain ⟨o1,o2⟩ := seen_order (l:=l) (δ:=δ) hf h1 h2 x
  have hy := hR x
  dsimp only
  rcases eq_or_ne (seen l (ref n δ) x) 0 with h0 | h0
  · change seen l (ref n δ) x * _ ≤ _
    rw [h0,zero_mul]; exact zero_le
  have hyf : seen l (ref n δ) x ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hy
  have hgf : seen l (lift δ f) x ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hyf) o2
  let y := (seen l (ref n δ) x).toReal
  let g := (seen l (lift δ f) x).toReal
  have hy0 : 0 < y := ENNReal.toReal_pos h0 hyf
  have hyC : y ≤ C₀ := ENNReal.toReal_le_of_le_ofReal (by linarith) hy
  have g1 : d*y ≤ g := by
    have := ENNReal.toReal_mono hgf o1
    rwa [ENNReal.toReal_mul,ENNReal.toReal_ofReal hd.le] at this
  have g2 : g ≤ B*y := by
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hyf) o2
    rwa [ENNReal.toReal_mul,ENNReal.toReal_ofReal hB.le] at this
  have hg0 : 0 < g := (mul_pos hd hy0).trans_le g1
  have l1 := log_le_log (mul_pos hd hy0) g1
  have l2 := log_le_log hg0 g2
  rw [log_mul hd.ne' hy0.ne'] at l1
  rw [log_mul hB.ne' hy0.ne'] at l2
  have l3 : |log g| ≤ (|log d|+|log B|)+|log y| := abs_le.mpr
    ⟨by linarith [neg_abs_le (log d),neg_abs_le (log y),abs_nonneg (log B)],
      by linarith [le_abs_self (log B),le_abs_self (log y),abs_nonneg (log d)]⟩
  change seen l (ref n δ) x * ENNReal.ofReal |log g| ≤ _
  rw [← ENNReal.ofReal_toReal hyf,← ENNReal.ofReal_mul hy0.le]
  refine ENNReal.ofReal_le_ofReal ?_
  have m1 := mul_le_mul_of_nonneg_left l3 hy0.le
  have m2 := mul_log_bound hy0.le
  have m3 := mul_le_mul_of_nonneg_right hyC (show 0 ≤ |log d|+|log B| by positivity)
  have m4 : y^2 ≤ C₀^2 := pow_le_pow_left₀ hy0.le hyC 2
  change y*|log g| ≤ _
  unfold logBound
  linarith

lemma logBound_nonneg (hC : 1 ≤ C₀) : 0 ≤ logBound d B C₀ := by unfold logBound; positivity

lemma ref_invariant (δ : ℝ) (φ : Gas n → ℝ≥0∞) (hij : i ≠ j) :
    flux γ b i j (fun x y => ref n δ y * φ y) = flux γ b i j (fun x y => ref n δ x * φ y) :=
  flux_unit fun x u hu => by rw [ref_change hij x hu]

/-- Total flux with the logarithm before or after the collision. -/
lemma flux_log (h : FreeCollision) (hij : i ≠ j) (hγ : 0 ≤ γ) (hA : ∀ θ ∈ Icc (0:ℝ) π, b θ ≤ A)
    (hb : Angular b) (hδ1 : δ ≤ 1) {φ : Gas n → ℝ≥0∞} (hφ : Measurable φ) :
    flux γ b i j (fun x _ => ref n δ x * φ x) ≤
      ENNReal.ofReal (topRate n γ A) * ∫⁻ x, ref n δ x * φ x ∂free n ∧
    flux γ b i j (fun x y => ref n δ x * φ y) ≤
      ENNReal.ofReal (topRate n γ A) * ∫⁻ x, ref n δ x * φ x ∂free n := by
  let _ := angle_probability
  have hm : Measurable (fun x => ref n δ x * φ x) := (ref_meas n δ).mul hφ
  have h1 : flux γ b i j (fun x _ => ref n δ x * φ x) ≤
      ENNReal.ofReal (topRate n γ A) * ∫⁻ x, ref n δ x * φ x ∂free n := by
    rw [← lintegral_const_mul _ hm]
    refine lintegral_mono fun x => ?_
    refine (lintegral_mono (g:=fun _ => ENNReal.ofReal (topRate n γ A) * (ref n δ x * φ x))
      fun u => ?_).trans_eq (by simp)
    rcases eq_or_ne (ref n δ x) 0 with h0 | h0
    · dsimp only; rw [h0]; simp
    exact mul_le_mul' (hit_top hγ hA hb hij (shell_energy hδ1 (ref_ne h0)) u) le_rfl
  refine ⟨h1,?_⟩
  rw [← ref_invariant δ φ hij]
  have hm2 : Measurable (Function.uncurry fun (x _y : Gas n) => ref n δ x * φ x) :=
    hm.comp measurable_fst
  rwa [flux_swap h hij hb hm2] at h1

def weight (γ : ℝ) (x : Gas n) : ℝ≥0∞ := ENNReal.ofReal (scale x^γ)

lemma weight_meas (γ : ℝ) : Measurable (weight (n:=n) γ) := by
  have h : Measurable (fun x : Gas n => scale x) := by
    unfold scale energy center
    fun_prop
  exact (h.pow_const γ).ennreal_ofReal

lemma weight_bounds (hγ : 0 ≤ γ) (hg : γ ≤ 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1) {x : Gas n}
    (hx : x ∈ shell n δ) : ENNReal.ofReal (1-δ) ≤ weight γ x ∧ weight γ x ≤ ENNReal.ofReal (1+δ) := by
  obtain ⟨h1,h2⟩ := abs_le.mp (scale_power hγ hg hδ hδ1 hx)
  exact ⟨ENNReal.ofReal_le_ofReal (by linarith),ENNReal.ofReal_le_ofReal (by linarith)⟩

end KacRelaxation.Fast
