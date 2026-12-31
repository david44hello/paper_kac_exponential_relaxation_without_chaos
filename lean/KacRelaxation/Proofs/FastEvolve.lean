-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.FastDrift
public import KacRelaxation.Proofs.FastTime

@[expose] public section
noncomputable section
open Real Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation.Fast

variable {n : ℕ} {l L δ γ d A B C₀ ε τ : ℝ} {b : Kernel} {i j : Idx n} {f f' : Gas n → ℝ}

/-- Information of the fast data as a real number. -/
def level (l δ : ℝ) (f : Gas n → ℝ) : ℝ := (info l (lift δ f)).toReal

lemma lift_real (hd : 0 < d) (h1 : ∀ v, d ≤ f v) (x : Gas n) :
    (lift δ f x).toReal = f (gasRadial x) * (ref n δ x).toReal := by
  unfold lift
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (hd.le.trans (h1 _))]

lemma cost_growth {a : ℝ} (ha : 0 ≤ a) : cost a 1 ≤ a^2+1 := by
  unfold cost
  rw [log_one]
  have := mul_le_mul_of_nonneg_left (log_le_self ha) ha
  nlinarith

lemma cost_step {g g' : ℝ} (hg : 0 ≤ g) (hg' : 0 ≤ g') (h : g = 0 → g' = 0) :
    cost g 1 - cost g' 1 ≤ g*log g - g'*log g := by
  have := cost_nonneg hg' hg h
  unfold cost at this ⊢
  rw [log_one]
  linarith

lemma info_real {G : Gas n → ℝ≥0∞} {B' : ℝ≥0∞} (hl : 0 < l) (hG : Measurable G) (hB : B' ≠ ∞)
    (hGB : ∀ x, G x ≤ B') : info l G ≠ ∞ ∧
      Integrable (fun x => cost (seen l G x).toReal 1) (free n) ∧
      (info l G).toReal = ∫ x, cost (seen l G x).toReal 1 ∂free n := by
  have hg : Measurable (seen l G) := hide_meas ∅ hl hG
  have hg0 (x) : 0 ≤ (seen l G x).toReal := ENNReal.toReal_nonneg
  have hgB (x) : (seen l G x).toReal ≤ B'.toReal := ENNReal.toReal_mono hB (hide_le ∅ hl hGB x)
  have hc0 (x) : 0 ≤ cost (seen l G x).toReal 1 :=
    cost_nonneg (hg0 x) zero_le_one fun h => absurd h one_ne_zero
  have hm : Measurable (fun x => cost (seen l G x).toReal 1) := by
    have := hg.ennreal_toReal
    unfold cost
    exact (((this.mul (measurable_log.comp this)).sub (this.mul_const _)).sub this).add_const 1
  have hi : Integrable (fun x => cost (seen l G x).toReal 1) (free n) := by
    refine (integrable_const (B'.toReal^2+1)).mono' hm.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (hc0 x)]
    refine (cost_growth (hg0 x)).trans ?_
    have := pow_le_pow_left₀ (hg0 x) (hgB x) 2
    linarith
  have he : info l G = ENNReal.ofReal (∫ x, cost (seen l G x).toReal 1 ∂free n) := by
    rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hc0)]
    exact lintegral_congr fun x => by
      rw [rel_of fun h => absurd h one_ne_zero,ENNReal.toReal_one]
  exact ⟨by rw [he]; exact ENNReal.ofReal_ne_top,hi,by
    rw [he,ENNReal.toReal_ofReal (integral_nonneg hc0)]⟩

lemma lift_finite (hpos : free n (shell n δ) ≠ 0) (h2 : ∀ v, f v ≤ B) :
    ENNReal.ofReal B * (free n (shell n δ))⁻¹ ≠ ∞ ∧
      ∀ x, lift δ f x ≤ ENNReal.ofReal B * (free n (shell n δ))⁻¹ :=
  ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.inv_ne_top.mpr hpos),
    fun x => (lift_upper h2 x).trans (mul_le_mul' le_rfl (ref_le x))⟩

variable (s : Setting n l δ γ d A B C₀ b f)
include s

/-- A second density in the same bounds, against the logarithm of the first. -/
lemma Setting.mean_log (hf' : Measurable f') (h1' : ∀ v, d ≤ f' v) (h2' : ∀ v, f' v ≤ B) :
    Integrable (fun x => (lift δ f' x).toReal*logSeen l δ f x) (free n) ∧
    Integrable (fun x => (seen l (lift δ f') x).toReal*logSeen l δ f x) (free n) ∧
    (∫ x, (seen l (lift δ f') x).toReal*logSeen l δ f x ∂free n) =
      ∫ x, (lift δ f' x).toReal*logSeen l δ f x ∂free n := by
  have hG : Measurable (lift (n:=n) δ f') := lift_meas δ hf'
  obtain ⟨hBf,hGB⟩ := lift_finite s.hpos h2'
  have hGf (x) : lift δ f' x ≠ ∞ := ne_top_of_le_ne_top hBf (hGB x)
  have hg : Measurable (seen l (lift (n:=n) δ f')) := hide_meas ∅ s.hl hG
  have hgf (x) : seen l (lift δ f') x ≠ ∞ := ne_top_of_le_ne_top hBf (hide_le ∅ s.hl hGB x)
  have hℓ := logSeen_meas (δ:=δ) s.hl s.hf
  have tr (φ : ℝ → ℝ≥0∞) (hφ : Measurable φ) :
      (∫⁻ x, lift δ f' x * φ (logSeen l δ f x) ∂free n) =
        ∫⁻ x, seen l (lift δ f') x * φ (logSeen l δ f x) ∂free n :=
    hide_mean s.hl hG (hφ.comp hℓ) (logSeen_sees l δ f φ)
  have ma : Measurable (fun y : ℝ => ENNReal.ofReal |y|) :=
    ENNReal.measurable_ofReal.comp measurable_id.abs
  have fa : (∫⁻ x, lift δ f' x * ENNReal.ofReal |logSeen l δ f x| ∂free n) ≠ ∞ := by
    have hm : Measurable (fun x => ref n δ x * ENNReal.ofReal |logSeen l δ f x|) :=
      (ref_meas n δ).mul (ma.comp hℓ)
    refine ne_top_of_le_ne_top (b:=ENNReal.ofReal B * ENNReal.ofReal (logBound d B C₀))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) ?_
    refine le_trans ?_ (mul_le_mul' le_rfl (log_mean s.hl s.hf s.hd s.h1 s.h2 s.hC s.hR))
    rw [← lintegral_const_mul _ hm]
    refine lintegral_mono fun x => ?_
    rw [← mul_assoc]
    exact mul_le_mul' (lift_upper h2' x) le_rfl
  have fb : (∫⁻ x, seen l (lift δ f') x * ENNReal.ofReal |logSeen l δ f x| ∂free n) ≠ ∞ := by
    have : (∫⁻ x, lift δ f' x * ENNReal.ofReal |logSeen l δ f x| ∂free n) =
        ∫⁻ x, seen l (lift δ f') x * ENNReal.ofReal |logSeen l δ f x| ∂free n :=
      tr (fun y => ENNReal.ofReal |y|) ma
    rwa [this] at fa
  obtain ⟨i1,e1⟩ := real_split hG hGf hℓ fa
  obtain ⟨i2,e2⟩ := real_split hg hgf hℓ fb
  refine ⟨i1,i2,?_⟩
  have t1 : (∫⁻ x, lift δ f' x * ENNReal.ofReal (logSeen l δ f x) ∂free n) =
      ∫⁻ x, seen l (lift δ f') x * ENNReal.ofReal (logSeen l δ f x) ∂free n :=
    tr ENNReal.ofReal ENNReal.measurable_ofReal
  have t2 : (∫⁻ x, lift δ f' x * ENNReal.ofReal (-logSeen l δ f x) ∂free n) =
      ∫⁻ x, seen l (lift δ f') x * ENNReal.ofReal (-logSeen l δ f x) ∂free n :=
    tr (fun y => ENNReal.ofReal (-y)) (ENNReal.measurable_ofReal.comp measurable_neg)
  rw [e1,e2,t1,t2]

/-- Convexity: the change of the information is bounded by the change of the density against the
logarithm at the later time. -/
lemma Setting.level_change (hf' : Measurable f') (h1' : ∀ v, d ≤ f' v) (h2' : ∀ v, f' v ≤ B) :
    Integrable (fun x => (ref n δ x).toReal*(f (gasRadial x)-f' (gasRadial x))*logSeen l δ f x)
      (free n) ∧
    level l δ f - level l δ f' ≤
      ∫ x, (ref n δ x).toReal*(f (gasRadial x)-f' (gasRadial x))*logSeen l δ f x ∂free n := by
  obtain ⟨a1,a2,a3⟩ := s.mean_log s.hf s.h1 s.h2
  obtain ⟨b1,b2,b3⟩ := s.mean_log hf' h1' h2'
  obtain ⟨hBf,hGB⟩ := lift_finite s.hpos s.h2
  obtain ⟨hBf',hGB'⟩ := lift_finite s.hpos h2'
  obtain ⟨_,c1,c2⟩ := info_real s.hl (lift_meas δ s.hf) hBf hGB
  obtain ⟨_,c3,c4⟩ := info_real s.hl (lift_meas δ hf') hBf' hGB'
  have he (x : Gas n) : (ref n δ x).toReal*(f (gasRadial x)-f' (gasRadial x))*logSeen l δ f x =
      (lift δ f x).toReal*logSeen l δ f x - (lift δ f' x).toReal*logSeen l δ f x := by
    rw [lift_real s.hd s.h1,lift_real s.hd h1']; ring
  simp only [he]
  refine ⟨a1.sub b1,?_⟩
  unfold level
  rw [c2,c4,← integral_sub c1 c3,integral_sub a1 b1,← a3,← b3,← integral_sub a2 b2]
  refine integral_mono (c1.sub c3) (a2.sub b2) fun x => ?_
  refine cost_step ENNReal.toReal_nonneg ENNReal.toReal_nonneg fun h0 => ?_
  have hgf : seen l (lift δ f) x ≠ ∞ := ne_top_of_le_ne_top hBf (hide_le ∅ s.hl hGB x)
  have h1 : seen l (lift δ f) x = 0 := (ENNReal.toReal_eq_zero_iff _).mp h0 |>.resolve_right hgf
  have h2 := (seen_order (l:=l) (δ:=δ) s.hf s.h1 s.h2 x).1
  rw [h1] at h2
  have h3 : seen l (ref n δ) x = 0 := (mul_eq_zero.mp (le_antisymm h2 zero_le)).resolve_left
    (ENNReal.ofReal_pos.mpr s.hd).ne'
  have h4 := (seen_order (l:=l) (δ:=δ) hf' h1' h2' x).2
  rw [h3,mul_zero] at h4
  rw [le_antisymm h4 zero_le]; rfl

omit s in
lemma radial_ae {P : Gas n → Prop} (h : ∀ᵐ v ∂πN n, P v) : ∀ᵐ x ∂free n, P (gasRadial x) :=
  ae_of_ae_map (radial_meas n).aemeasurable h

lemma Setting.log_total : Integrable (fun x => (ref n δ x).toReal*|logSeen l δ f x|) (free n) ∧
    (∫ x, (ref n δ x).toReal*|logSeen l δ f x| ∂free n) ≤ logBound d B C₀ := by
  have hℓ := logSeen_meas (δ:=δ) s.hl s.hf
  have h := log_mean s.hl s.hf s.hd s.h1 s.h2 s.hC s.hR
  have hfin : (∫⁻ x, ref n δ x * ENNReal.ofReal |(|logSeen l δ f x|)| ∂free n) ≠ ∞ := by
    simp only [abs_abs]
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
  obtain ⟨i1,e1⟩ := real_split (ref_meas n δ) (ref_finite s.hpos) hℓ.abs hfin
  refine ⟨i1,?_⟩
  rw [e1]
  have : 0 ≤ (∫⁻ x, ref n δ x * ENNReal.ofReal (-|logSeen l δ f x|) ∂free n).toReal :=
    ENNReal.toReal_nonneg
  have h2 := ENNReal.toReal_le_of_le_ofReal (logBound_nonneg s.hC) h
  linarith

/-- Two close densities have close information. -/
lemma Setting.level_close (hf' : Measurable f') (h1' : ∀ v, d ≤ f' v) (h2' : ∀ v, f' v ≤ B)
    (h : ∀ᵐ v ∂πN n, |f v - f' v| ≤ ε) :
    level l δ f - level l δ f' ≤ ε*logBound d B C₀ := by
  let _ := gas_probability n
  have hε : 0 ≤ ε := by
    obtain ⟨v,hv⟩ := h.exists
    exact (abs_nonneg _).trans hv
  obtain ⟨i1,e1⟩ := s.level_change hf' h1' h2'
  obtain ⟨i2,e2⟩ := s.log_total
  refine e1.trans ((integral_mono_ae i1 (i2.const_mul ε) ?_).trans ?_)
  · filter_upwards [radial_ae h] with x hx
    have hr : 0 ≤ (ref n δ x).toReal := ENNReal.toReal_nonneg
    refine (le_abs_self _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg hr]
    have := mul_le_mul_of_nonneg_left hx (mul_nonneg hr (abs_nonneg (logSeen l δ f x)))
    calc _ = (ref n δ x).toReal*|logSeen l δ f x| * |f (gasRadial x)-f' (gasRadial x)| := by ring
      _ ≤ _ := this
      _ = _ := by ring
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left e2 hε

/-- The generator against the logarithm is a sum over the pairs. -/
lemma Setting.drift_sum :
    Integrable (fun x => (ref n δ x).toReal*gasGenerator γ b f (gasRadial x)*logSeen l δ f x)
      (free n) ∧
    (∫ x, (ref n δ x).toReal*gasGenerator γ b f (gasRadial x)*logSeen l δ f x ∂free n) =
      (Count n-1)⁻¹*∑ i, ∑ j ∈ Finset.Ioi i,
        ∫ p, pairPart l δ γ b f i j p ∂(free n).prod angular := by
  let _ := angle_probability
  have hp (i j : Idx n) (hj : j ∈ Finset.Ioi i) := (s.pair_flux (Finset.mem_Ioi.mp hj).ne).1
  have hpt (x : Gas n) : (ref n δ x).toReal*gasGenerator γ b f (gasRadial x)*logSeen l δ f x =
      (Count n-1)⁻¹*∑ i, ∑ j ∈ Finset.Ioi i, ∫ u, pairPart l δ γ b f i j (x,u) ∂angular := by
    by_cases hx : x ∈ shell n δ
    swap
    · have h0 : ref n δ x = 0 := indicator_of_notMem hx _
      unfold pairPart
      simp [h0]
    have hsc := (scale_near s.hδ s.hδ1 hx).1
    rw [generator_radial γ b f x hsc]
    have hin (i j : Idx n) : (∫ u, pairPart l δ γ b f i j (x,u) ∂angular) =
        (∫ u, rate γ b (x i) (x j) u*(f (gasRadial (changePair i j x u)) - f (gasRadial x))
          ∂angular)*((ref n δ x).toReal*scale x^γ*logSeen l δ f x) := by
      rw [← integral_mul_const]; rfl
    simp only [hin,← Finset.sum_mul]
    unfold gasGenerator
    ring
  simp only [hpt]
  have i1 : Integrable (fun x => ∑ i, ∑ j ∈ Finset.Ioi i,
      ∫ u, pairPart l δ γ b f i j (x,u) ∂angular) (free n) :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j hj =>
      (hp i j hj).integral_prod_left
  refine ⟨i1.const_mul _,?_⟩
  rw [integral_const_mul,integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j hj =>
    (hp i j hj).integral_prod_left]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j hj => (hp i j hj).integral_prod_left]
  exact Finset.sum_congr rfl fun j hj => (integral_prod _ (hp i j hj)).symm

/-- One time step: the information changes at most by the entropy flux of the collisions. -/
lemma Setting.level_step_time (hf' : Measurable f') (h1' : ∀ v, d ≤ f' v) (h2' : ∀ v, f' v ≤ B)
    (hτ : 0 ≤ τ) (h : ∀ᵐ v ∂πN n, |f v - f' v - τ*gasGenerator γ b f v| ≤ ε) :
    level l δ f - level l δ f' ≤ τ*((Count n-1)⁻¹*
      ((∑ i, ∑ j ∈ Finset.Ioi i, growth l δ γ b f i j).toReal -
        (∑ i, ∑ j ∈ Finset.Ioi i, losses l δ γ b f i j).toReal +
          δ*(2*(Count n)^2*fluxBound n γ d A B C₀))) + ε*logBound d B C₀ := by
  let _ := gas_probability n
  have hε : 0 ≤ ε := by
    obtain ⟨v,hv⟩ := h.exists
    exact (abs_nonneg _).trans hv
  obtain ⟨i1,e1⟩ := s.level_change hf' h1' h2'
  obtain ⟨i2,e2⟩ := s.log_total
  obtain ⟨i3,e3⟩ := s.drift_sum
  have hN : 0 ≤ (Count n-1)⁻¹ := by
    have : 0 ≤ Count n-1 := by unfold Count; push_cast; linarith [n.cast_nonneg (α:=ℝ)]
    positivity
  have h1 : level l δ f - level l δ f' ≤ τ*(∫ x, (ref n δ x).toReal*
      gasGenerator γ b f (gasRadial x)*logSeen l δ f x ∂free n) + ε*logBound d B C₀ := by
    have i4 : Integrable (fun x => τ*((ref n δ x).toReal*gasGenerator γ b f (gasRadial x)*
        logSeen l δ f x) + ε*((ref n δ x).toReal*|logSeen l δ f x|)) (free n) :=
      (i3.const_mul τ).add (i2.const_mul ε)
    refine e1.trans ((integral_mono_ae i1 i4 ?_).trans ?_)
    · filter_upwards [radial_ae h] with x hx
      have hr : 0 ≤ (ref n δ x).toReal := ENNReal.toReal_nonneg
      let q := f (gasRadial x) - f' (gasRadial x) - τ*gasGenerator γ b f (gasRadial x)
      have a1 : (ref n δ x).toReal*(q*logSeen l δ f x) ≤
          (ref n δ x).toReal*(ε*|logSeen l δ f x|) := by
        refine mul_le_mul_of_nonneg_left ((le_abs_self _).trans ?_) hr
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
      have a2 : (ref n δ x).toReal*(f (gasRadial x)-f' (gasRadial x))*logSeen l δ f x =
          τ*((ref n δ x).toReal*gasGenerator γ b f (gasRadial x)*logSeen l δ f x) +
            (ref n δ x).toReal*(q*logSeen l δ f x) := by unfold q; ring
      rw [a2]
      linarith
    · rw [integral_add (i3.const_mul τ) (i2.const_mul ε),integral_const_mul,integral_const_mul]
      have := mul_le_mul_of_nonneg_left e2 hε
      linarith
  refine h1.trans (add_le_add (mul_le_mul_of_nonneg_left ?_ hτ) le_rfl)
  rw [e3]
  refine mul_le_mul_of_nonneg_left ?_ hN
  have hz : 0 ≤ fluxBound n γ d A B C₀ := by
    have := s.B0
    have := topRate_nonneg (n:=n) (γ:=γ) s.hA0
    have := logBound_nonneg (d:=d) (B:=B) s.hC
    unfold fluxBound; positivity
  have fin (i j : Idx n) (hj : j ∈ Finset.Ioi i) := s.flux_up (Finset.mem_Ioi.mp hj).ne
  have t1 : (∑ i, ∑ j ∈ Finset.Ioi i, growth l δ γ b f i j).toReal =
      ∑ i, ∑ j ∈ Finset.Ioi i, (growth l δ γ b f i j).toReal := by
    rw [ENNReal.toReal_sum fun i _ => ENNReal.sum_ne_top.mpr fun j hj =>
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (fin i j hj).1]
    exact Finset.sum_congr rfl fun i _ => ENNReal.toReal_sum fun j hj =>
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (fin i j hj).1
  have t2 : (∑ i, ∑ j ∈ Finset.Ioi i, losses l δ γ b f i j).toReal =
      ∑ i, ∑ j ∈ Finset.Ioi i, (losses l δ γ b f i j).toReal := by
    rw [ENNReal.toReal_sum fun i _ => ENNReal.sum_ne_top.mpr fun j hj =>
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (fin i j hj).2]
    exact Finset.sum_congr rfl fun i _ => ENNReal.toReal_sum fun j hj =>
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (fin i j hj).2
  have hterm (i j : Idx n) (hj : j ∈ Finset.Ioi i) :
      (∫ p, pairPart l δ γ b f i j p ∂(free n).prod angular) ≤
        (growth l δ γ b f i j).toReal - (losses l δ γ b f i j).toReal +
          δ*(2*fluxBound n γ d A B C₀) := by
    refine (s.pair_flux (Finset.mem_Ioi.mp hj).ne).2.trans ?_
    have a1 := ENNReal.toReal_le_of_le_ofReal hz (fin i j hj).1
    have a2 := ENNReal.toReal_le_of_le_ofReal hz (fin i j hj).2
    have := mul_le_mul_of_nonneg_left (add_le_add a1 a2) s.hδ.le
    linarith
  rw [t1,t2]
  have hcount : (∑ i : Idx n, ∑ _j ∈ Finset.Ioi i, δ*(2*fluxBound n γ d A B C₀)) ≤
      δ*(2*(Count n)^2*fluxBound n γ d A B C₀) := by
    have hq : 0 ≤ δ*(2*fluxBound n γ d A B C₀) := mul_nonneg s.hδ.le (by linarith)
    calc _ ≤ ∑ _i : Idx n, Count n*(δ*(2*fluxBound n γ d A B C₀)) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [Finset.sum_const,nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ hq
          have := Finset.card_le_univ (Finset.Ioi i)
          rw [Fintype.card_fin] at this
          unfold Count
          exact_mod_cast this
      _ = _ := by
          rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
          change Count n*_ = _
          ring
  have := Finset.sum_le_sum fun (i : Idx n) (_ : i ∈ Finset.univ) =>
    Finset.sum_le_sum fun (j : Idx n) (hj : j ∈ Finset.Ioi i) => hterm i j hj
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib] at this hcount ⊢
  linarith

end KacRelaxation.Fast
