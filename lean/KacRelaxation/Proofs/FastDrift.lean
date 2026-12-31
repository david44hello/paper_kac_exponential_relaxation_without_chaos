-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.FastFlow

@[expose] public section
noncomputable section
open Real Set MeasureTheory ProbabilityTheory InnerProductGeometry
open scoped ENNReal

namespace KacRelaxation.Fast

variable {n : ℕ} {l δ γ d A B C₀ : ℝ} {b : Kernel} {i j : Idx n} {f : Gas n → ℝ}

/-- Growth and loss of the logarithm in the collisions of one pair. -/
def growth (l δ γ : ℝ) (b : Kernel) (f : Gas n → ℝ) (i j : Idx n) : ℝ≥0∞ :=
  flux γ b i j (fun x y => lift δ f x * up (seen l (lift δ f) x) (seen l (lift δ f) y))
def losses (l δ γ : ℝ) (b : Kernel) (f : Gas n → ℝ) (i j : Idx n) : ℝ≥0∞ :=
  flux γ b i j (fun x y => lift δ f x * up (seen l (lift δ f) y) (seen l (lift δ f) x))

/-- A common bound for both. -/
def fluxBound (n : ℕ) (γ d A B C₀ : ℝ) : ℝ := 2*B*topRate n γ A*logBound d B C₀

structure Setting (n : ℕ) (l δ γ d A B C₀ : ℝ) (b : Kernel) (f : Gas n → ℝ) : Prop where
  hc : FreeCollision
  hb : Angular b
  hA0 : 0 ≤ A
  hA : ∀ θ ∈ Icc (0:ℝ) π, b θ ≤ A
  hγ : 0 ≤ γ
  hg : γ ≤ 1
  hδ : 0 < δ
  hδ1 : δ ≤ 1
  hpos : free n (shell n δ) ≠ 0
  hl : 0 < l
  hf : Measurable f
  hd : 0 < d
  h1 : ∀ v, d ≤ f v
  h2 : ∀ v, f v ≤ B
  hC : 1 ≤ C₀
  hR : ∀ x, seen l (ref n δ) x ≤ ENNReal.ofReal C₀

variable (s : Setting n l δ γ d A B C₀ b f)
include s

lemma Setting.B0 : 0 < B := s.hd.trans_le ((s.h1 0).trans (s.h2 0))

lemma Setting.logs_after (hij : i ≠ j) : flux γ b i j (fun x y => ref n δ x * ENNReal.ofReal |logSeen l δ f y|) ≤
    ENNReal.ofReal (topRate n γ A*logBound d B C₀) := by
  have hφ : Measurable (fun x => ENNReal.ofReal |logSeen l δ f x|) :=
    ((logSeen_meas s.hl s.hf).abs).ennreal_ofReal
  refine (flux_log s.hc hij s.hγ s.hA s.hb s.hδ1 hφ).2.trans ?_
  rw [ENNReal.ofReal_mul (topRate_nonneg s.hA0)]
  exact mul_le_mul' le_rfl (log_mean s.hl s.hf s.hd s.h1 s.h2 s.hC s.hR)

lemma Setting.logs_before (hij : i ≠ j) : flux γ b i j (fun x _ => ref n δ x * ENNReal.ofReal |logSeen l δ f x|) ≤
    ENNReal.ofReal (topRate n γ A*logBound d B C₀) := by
  have hφ : Measurable (fun x => ENNReal.ofReal |logSeen l δ f x|) :=
    ((logSeen_meas s.hl s.hf).abs).ennreal_ofReal
  refine (flux_log s.hc hij s.hγ s.hA s.hb s.hδ1 hφ).1.trans ?_
  rw [ENNReal.ofReal_mul (topRate_nonneg s.hA0)]
  exact mul_le_mul' le_rfl (log_mean s.hl s.hf s.hd s.h1 s.h2 s.hC s.hR)

/-- Any function below the logarithms at the two states has a finite flux. -/
lemma Setting.flux_le (hij : i ≠ j) {Φ : Gas n → Gas n → ℝ≥0∞}
    (h : ∀ x y, Φ x y ≤ ENNReal.ofReal B * (ref n δ x *
      (ENNReal.ofReal |logSeen l δ f x| + ENNReal.ofReal |logSeen l δ f y|))) :
    flux γ b i j Φ ≤ ENNReal.ofReal (fluxBound n γ d A B C₀) := by
  have hφ : Measurable (fun x => ENNReal.ofReal |logSeen l δ f x|) :=
    ((logSeen_meas s.hl s.hf).abs).ennreal_ofReal
  have m1 : Measurable (Function.uncurry fun x _y : Gas n =>
      ref n δ x * ENNReal.ofReal |logSeen l δ f x|) :=
    ((ref_meas n δ).mul hφ).comp measurable_fst
  have m2 : Measurable (Function.uncurry fun x y : Gas n =>
      ref n δ x * ENNReal.ofReal |logSeen l δ f y|) :=
    ((ref_meas n δ).comp measurable_fst).mul (hφ.comp measurable_snd)
  have m3 : Measurable (Function.uncurry fun x y : Gas n =>
      ref n δ x * ENNReal.ofReal |logSeen l δ f x| +
        ref n δ x * ENNReal.ofReal |logSeen l δ f y|) := m1.add m2
  have hB := s.B0
  calc flux γ b i j Φ ≤ flux γ b i j (fun x y => ENNReal.ofReal B *
        (ref n δ x * ENNReal.ofReal |logSeen l δ f x| +
          ref n δ x * ENNReal.ofReal |logSeen l δ f y|)) :=
        flux_mono fun x u _ => mul_le_mul' le_rfl ((h _ _).trans_eq (by rw [mul_add]))
    _ = ENNReal.ofReal B * (flux γ b i j (fun x _ => ref n δ x * ENNReal.ofReal |logSeen l δ f x|) +
          flux γ b i j (fun x y => ref n δ x * ENNReal.ofReal |logSeen l δ f y|)) := by
        rw [flux_const s.hb m3,flux_add s.hb m1]
    _ ≤ _ := by
        have hn : 0 ≤ topRate n γ A*logBound d B C₀ :=
          mul_nonneg (topRate_nonneg s.hA0) (logBound_nonneg s.hC)
        refine (mul_le_mul' le_rfl (add_le_add (s.logs_before hij) (s.logs_after hij))).trans ?_
        rw [← ENNReal.ofReal_add hn hn,← ENNReal.ofReal_mul hB.le]
        refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
        unfold fluxBound
        ring

omit s in
lemma up_le (p q : ℝ≥0∞) : up p q ≤ ENNReal.ofReal |log p.toReal| + ENNReal.ofReal |log q.toReal| := by
  unfold up
  rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  linarith [le_abs_self (log q.toReal),neg_abs_le (log p.toReal)]

lemma Setting.flux_up (hij : i ≠ j) :
    growth l δ γ b f i j ≤ ENNReal.ofReal (fluxBound n γ d A B C₀) ∧
      losses l δ γ b f i j ≤ ENNReal.ofReal (fluxBound n γ d A B C₀) := by
  constructor
  · refine s.flux_le hij fun x y => ?_
    refine (mul_le_mul' (lift_upper s.h2 x) (up_le _ _)).trans (le_of_eq ?_)
    unfold logSeen; ring
  · refine s.flux_le hij fun x y => ?_
    refine (mul_le_mul' (lift_upper s.h2 x) (up_le _ _)).trans (le_of_eq ?_)
    unfold logSeen; ring

/-- The part of one pair in the derivative of the entropy. -/
def pairPart (l δ γ : ℝ) (b : Kernel) (f : Gas n → ℝ) (i j : Idx n) (p : Gas n × V) : ℝ :=
  rate γ b (p.1 i) (p.1 j) p.2 * (f (gasRadial (changePair i j p.1 p.2)) - f (gasRadial p.1)) *
    ((ref n δ p.1).toReal * scale p.1^γ * logSeen l δ f p.1)

omit s in
lemma toReal_weight (x : Gas n) : (weight γ x).toReal = scale x^γ :=
  ENNReal.toReal_ofReal (rpow_nonneg (scale_nonneg x) _)

/-- One pair: the entropy flux as a difference of growth and loss, with the weight of the shell. -/
lemma Setting.pair_flux (hij : i ≠ j) :
    Integrable (pairPart l δ γ b f i j) ((free n).prod angular) ∧
    (∫ p, pairPart l δ γ b f i j p ∂(free n).prod angular) ≤
      (1+δ)*(growth l δ γ b f i j).toReal - (1-δ)*(losses l δ γ b f i j).toReal := by
  let _ := angle_probability
  let P := (free n).prod angular
  let T := fun p : Gas n × V => changePair i j p.1 p.2
  let ℓ := logSeen l δ f
  let G := lift (n:=n) δ f
  let w := weight (n:=n) γ
  let ρ := ref n δ
  have hB := s.B0
  have hT : Measurable T := gas_change_meas i j
  have hℓ : Measurable ℓ := logSeen_meas s.hl s.hf
  have hG : Measurable G := lift_meas δ s.hf
  have hw : Measurable w := weight_meas γ
  have hρ : Measurable ρ := ref_meas n δ
  have hF : Measurable (fun x : Gas n => ENNReal.ofReal (f (gasRadial x))) :=
    (s.hf.comp (radial_meas n)).ennreal_ofReal
  have hw2 (x : Gas n) (hx : ρ x ≠ 0) : w x ≤ ENNReal.ofReal (1+δ) :=
    (weight_bounds s.hγ s.hg s.hδ s.hδ1 (ref_ne hx)).2
  have hhm : Measurable (fun p : Gas n × V => hit γ b i j p.1 p.2) := hit_meas s.hb γ i j
  -- two weights
  let Φ₁ := fun x y : Gas n => w x * (ρ x * ENNReal.ofReal (f (gasRadial y)))
  let Φ₂ := fun x _y : Gas n => w x * G x
  have m₁ : Measurable (Function.uncurry Φ₁) :=
    (hw.comp measurable_fst).mul ((hρ.comp measurable_fst).mul (hF.comp measurable_snd))
  have m₂ : Measurable (Function.uncurry Φ₂) := (hw.mul hG).comp measurable_fst
  let H₁ := fun p : Gas n × V => hit γ b i j p.1 p.2 * Φ₁ p.1 (T p)
  let H₂ := fun p : Gas n × V => hit γ b i j p.1 p.2 * Φ₂ p.1 (T p)
  have hH₁ : Measurable H₁ := flux_joint s.hb γ i j m₁
  have hH₂ : Measurable H₂ := flux_joint s.hb γ i j m₂
  have hρf (x : Gas n) : ρ x ≠ ∞ := ref_finite s.hpos x
  have hH₁f (p) : H₁ p ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top (hρf _) ENNReal.ofReal_ne_top))
  have hH₂f (p) : H₂ p ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hρf _)))
  let c := ENNReal.ofReal (1+δ)
  have b₁ (x y) : Φ₁ x y ≤ c*(ENNReal.ofReal B*ρ x) := by
    rcases eq_or_ne (ρ x) 0 with h0 | h0
    · unfold Φ₁; rw [h0]; simp
    refine mul_le_mul' (hw2 x h0) ?_
    rw [mul_comm]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (s.h2 _)) le_rfl
  have b₂ (x y) : Φ₂ x y ≤ c*(ENNReal.ofReal B*ρ x) := by
    rcases eq_or_ne (ρ x) 0 with h0 | h0
    · have : G x = 0 := by change _ * ref n δ x = 0; rw [show ref n δ x = 0 from h0,mul_zero]
      unfold Φ₂; rw [this]; simp
    exact mul_le_mul' (hw2 x h0) (lift_upper s.h2 x)
  -- finite absolute fluxes
  have fin {Φ : Gas n → Gas n → ℝ≥0∞} (hΦ : Measurable (Function.uncurry Φ))
      (bΦ : ∀ x y, Φ x y ≤ c*(ENNReal.ofReal B*ρ x)) {ψ : Gas n → Gas n → ℝ}
      (hψ : Measurable (Function.uncurry ψ))
      (bψ : ∀ x y, |ψ x y| ≤ |ℓ x| + |ℓ y|) :
      (∫⁻ p, hit γ b i j p.1 p.2 * Φ p.1 (T p) * ENNReal.ofReal |ψ p.1 (T p)| ∂P) ≠ ∞ := by
    have mψ : Measurable (Function.uncurry fun x y => ENNReal.ofReal |ψ x y|) :=
      (hψ.abs).ennreal_ofReal
    have m3 : Measurable (Function.uncurry fun x y => Φ x y * ENNReal.ofReal |ψ x y|) := hΦ.mul mψ
    have m4 : Measurable (Function.uncurry fun x y => ENNReal.ofReal B * (ρ x *
        (ENNReal.ofReal |ℓ x| + ENNReal.ofReal |ℓ y|))) := by
      have a1 : Measurable (fun x => ENNReal.ofReal |ℓ x|) := (hℓ.abs).ennreal_ofReal
      exact measurable_const.mul ((hρ.comp measurable_fst).mul
        ((a1.comp measurable_fst).add (a1.comp measurable_snd)))
    have e : (∫⁻ p, hit γ b i j p.1 p.2 * Φ p.1 (T p) * ENNReal.ofReal |ψ p.1 (T p)| ∂P) =
        flux γ b i j (fun x y => Φ x y * ENNReal.ofReal |ψ x y|) := by
      rw [flux_prod s.hb m3]
      exact lintegral_congr fun p => mul_assoc _ _ _
    rw [e]
    have h1 : flux γ b i j (fun x y => Φ x y * ENNReal.ofReal |ψ x y|) ≤
        c * flux γ b i j (fun x y => ENNReal.ofReal B * (ρ x *
          (ENNReal.ofReal |ℓ x| + ENNReal.ofReal |ℓ y|))) := by
      rw [← flux_const s.hb m4]
      refine flux_mono fun x u _ => mul_le_mul' le_rfl ?_
      have h2 : ENNReal.ofReal |ψ x (changePair i j x u)| ≤
          ENNReal.ofReal |ℓ x| + ENNReal.ofReal |ℓ (changePair i j x u)| := by
        rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (bψ _ _)
      refine (mul_le_mul' (bΦ x _) h2).trans (le_of_eq ?_)
      ring
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (s.flux_le hij fun x y => le_rfl))) h1
  have hℓ1 : Measurable (Function.uncurry fun x _y : Gas n => ℓ x) := hℓ.comp measurable_fst
  have hℓ2 : Measurable (Function.uncurry fun _x y : Gas n => ℓ y) := hℓ.comp measurable_snd
  have hℓd : Measurable (Function.uncurry fun x y : Gas n => ℓ y - ℓ x) := hℓ2.sub hℓ1
  have pT {ψ : Gas n → Gas n → ℝ} (hψ : Measurable (Function.uncurry ψ)) :
      Measurable (fun p : Gas n × V => ψ p.1 (T p)) := hψ.comp (measurable_fst.prodMk hT)
  have F₁ := fin m₁ b₁ hℓ1 fun x y => le_add_of_nonneg_right (abs_nonneg _)
  have F₂ := fin m₂ b₂ hℓ2 fun x y => le_add_of_nonneg_left (abs_nonneg _)
  have F₃ := fin m₂ b₂ hℓ1 fun x y => le_add_of_nonneg_right (abs_nonneg _)
  have F₄ := fin m₂ b₂ hℓd fun x y => by
    rw [add_comm]; exact abs_sub _ _
  obtain ⟨i₁,e₁⟩ := real_split (m:=P) hH₁ hH₁f (pT hℓ1) F₁
  obtain ⟨i₂,e₂⟩ := real_split (m:=P) hH₂ hH₂f (pT hℓ2) F₂
  obtain ⟨i₃,e₃⟩ := real_split (m:=P) hH₂ hH₂f (pT hℓ1) F₃
  obtain ⟨i₄,e₄⟩ := real_split (m:=P) hH₂ hH₂f (pT hℓd) F₄
  -- exchange of the two states
  have swap (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
      (∫⁻ p, H₁ p * g (ℓ p.1) ∂P) = ∫⁻ p, H₂ p * g (ℓ (T p)) ∂P := by
    have ma : Measurable (Function.uncurry fun x y : Gas n => Φ₁ x y * g (ℓ x)) :=
      m₁.mul ((hg.comp hℓ).comp measurable_fst)
    have mb : Measurable (Function.uncurry fun x y : Gas n => Φ₂ x y * g (ℓ y)) :=
      m₂.mul ((hg.comp hℓ).comp measurable_snd)
    have ea : (∫⁻ p, H₁ p * g (ℓ p.1) ∂P) = flux γ b i j (fun x y => Φ₁ x y * g (ℓ x)) := by
      rw [flux_prod s.hb ma]; exact lintegral_congr fun p => mul_assoc _ _ _
    have eb : (∫⁻ p, H₂ p * g (ℓ (T p)) ∂P) = flux γ b i j (fun x y => Φ₂ x y * g (ℓ y)) := by
      rw [flux_prod s.hb mb]; exact lintegral_congr fun p => mul_assoc _ _ _
    rw [ea,eb,flux_swap s.hc hij s.hb ma]
    refine flux_unit fun x u hu => ?_
    change w (changePair i j x u) * (ρ (changePair i j x u) * _) * _ =
      w x * (_ * ρ x) * _
    have r1 : ρ (changePair i j x u) = ρ x := ref_change hij x hu
    have r2 : w (changePair i j x u) = w x := by
      change ENNReal.ofReal _ = ENNReal.ofReal _
      rw [scale_change hij x hu]
    rw [r1,r2,mul_comm (ρ x)]
  have hsw : (∫ p, (H₁ p).toReal*ℓ p.1 ∂P) = ∫ p, (H₂ p).toReal*ℓ (T p) ∂P := by
    rw [e₁,e₂]
    have s1 : (∫⁻ p, H₁ p * ENNReal.ofReal (ℓ p.1) ∂P) = ∫⁻ p, H₂ p * ENNReal.ofReal (ℓ (T p)) ∂P :=
      swap ENNReal.ofReal ENNReal.measurable_ofReal
    have s2 : (∫⁻ p, H₁ p * ENNReal.ofReal (-ℓ p.1) ∂P) =
        ∫⁻ p, H₂ p * ENNReal.ofReal (-ℓ (T p)) ∂P :=
      swap (fun y => ENNReal.ofReal (-y)) (ENNReal.measurable_ofReal.comp measurable_neg)
    rw [s1,s2]
  -- the integrand
  have hpt (p : Gas n × V) : pairPart l δ γ b f i j p =
      (H₁ p).toReal*ℓ p.1 - (H₂ p).toReal*ℓ p.1 := by
    have t1 : (H₁ p).toReal = rate γ b (p.1 i) (p.1 j) p.2 *
        (scale p.1^γ * ((ρ p.1).toReal * f (gasRadial (T p)))) := by
      change (hit γ b i j p.1 p.2 * (weight γ p.1 * (ρ p.1 * ENNReal.ofReal _))).toReal = _
      rw [ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_mul,toReal_weight,
        ENNReal.toReal_ofReal (s.hd.le.trans (s.h1 _)),hit,
        ENNReal.toReal_ofReal (rate_nonneg s.hb _ _ _ _)]
    have t2 : (H₂ p).toReal = rate γ b (p.1 i) (p.1 j) p.2 *
        (scale p.1^γ * (f (gasRadial p.1) * (ρ p.1).toReal)) := by
      change (hit γ b i j p.1 p.2 * (weight γ p.1 * (ENNReal.ofReal _ * ρ p.1))).toReal = _
      rw [ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_mul,toReal_weight,
        ENNReal.toReal_ofReal (s.hd.le.trans (s.h1 _)),hit,
        ENNReal.toReal_ofReal (rate_nonneg s.hb _ _ _ _)]
    rw [t1,t2]
    unfold pairPart
    ring
  have hpe : pairPart l δ γ b f i j = fun p => (H₁ p).toReal*ℓ p.1 - (H₂ p).toReal*ℓ p.1 :=
    funext hpt
  rw [hpe]
  refine ⟨i₁.sub i₃,?_⟩
  have e5 : (∫ p, ((H₁ p).toReal*ℓ p.1 - (H₂ p).toReal*ℓ p.1) ∂P) =
      ∫ p, (H₂ p).toReal*(ℓ (T p) - ℓ p.1) ∂P := by
    rw [integral_sub i₁ i₃,hsw,← integral_sub i₂ i₃]
    exact integral_congr_ae (Filter.Eventually.of_forall fun p => by dsimp only; ring)
  rw [e5,e₄]
  -- the weight of the shell
  have mu1 : Measurable (Function.uncurry fun x y : Gas n => G x * up (seen l G x) (seen l G y)) := by
    have hs : Measurable (seen l G) := hide_meas ∅ s.hl hG
    exact (hG.comp measurable_fst).mul
      (up_meas.comp ((hs.comp measurable_fst).prodMk (hs.comp measurable_snd)))
  have mu2 : Measurable (Function.uncurry fun x y : Gas n => G x * up (seen l G y) (seen l G x)) := by
    have hs : Measurable (seen l G) := hide_meas ∅ s.hl hG
    exact (hG.comp measurable_fst).mul
      (up_meas.comp ((hs.comp measurable_snd).prodMk (hs.comp measurable_fst)))
  have hGρ (x : Gas n) (h : G x ≠ 0) : ρ x ≠ 0 := right_ne_zero_of_mul h
  have u1 : (∫⁻ p, H₂ p * ENNReal.ofReal (ℓ (T p) - ℓ p.1) ∂P) ≤
      ENNReal.ofReal (1+δ) * growth l δ γ b f i j := by
    unfold growth
    rw [← flux_const s.hb mu1,flux_prod s.hb (measurable_const.mul mu1)]
    refine lintegral_mono fun p => ?_
    change hit γ b i j p.1 p.2 * (w p.1 * G p.1) * _ ≤ hit γ b i j p.1 p.2 * (_ * (G p.1 * _))
    rw [mul_assoc]
    refine mul_le_mul' le_rfl ?_
    rw [mul_assoc]
    rcases eq_or_ne (G p.1) 0 with h0 | h0
    · rw [h0]; simp
    exact mul_le_mul' (hw2 _ (hGρ _ h0)) le_rfl
  have u2 : ENNReal.ofReal (1-δ) * losses l δ γ b f i j ≤
      ∫⁻ p, H₂ p * ENNReal.ofReal (-(ℓ (T p) - ℓ p.1)) ∂P := by
    unfold losses
    rw [← flux_const s.hb mu2,flux_prod s.hb (measurable_const.mul mu2)]
    refine lintegral_mono fun p => ?_
    change hit γ b i j p.1 p.2 * (_ * (G p.1 * _)) ≤ hit γ b i j p.1 p.2 * (w p.1 * G p.1) * _
    rw [mul_assoc (hit γ b i j p.1 p.2)]
    refine mul_le_mul' le_rfl ?_
    rw [mul_assoc]
    rcases eq_or_ne (G p.1) 0 with h0 | h0
    · rw [h0]; simp
    refine mul_le_mul' (weight_bounds s.hγ s.hg s.hδ s.hδ1 (ref_ne (hGρ _ h0))).1
      (mul_le_mul' le_rfl (le_of_eq ?_))
    unfold up ℓ logSeen
    congr 1
    ring
  obtain ⟨f1,f2⟩ := s.flux_up hij
  have t1 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top f1)) u1
  have t2 := ENNReal.toReal_mono (split_finite F₄).2 u2
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by linarith [s.hδ])] at t1
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by linarith [s.hδ1])] at t2
  exact sub_le_sub t1 t2

end KacRelaxation.Fast
