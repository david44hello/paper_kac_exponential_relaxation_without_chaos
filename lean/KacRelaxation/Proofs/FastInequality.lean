-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.FastEvolve

@[expose] public section
noncomputable section
open Real Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation.Fast

/-- From steps in time to an inequality on an interval of length 1. -/
lemma time_sum {I J : ℝ → ℝ} {a E K : ℝ} (ha : 0 ≤ a)
    (hI : ∀ s u, 0 ≤ s → 0 ≤ u → |I u - I s| ≤ K*|u-s|)
    (hJ : ∀ s u, 0 ≤ s → 0 ≤ u → |J u - J s| ≤ K*|u-s|)
    (h : ∀ s u, 0 ≤ s → s ≤ u → I u - I s ≤ (u-s)*(E-a*(I u-J u)) + K*(u-s)^2)
    {t : ℝ} (ht : 0 ≤ t) :
    I (t+1) + a*(∫ x in t..(t+1), (I x-J x)) ≤ I t + E := by
  let φ := fun x => I x - J x
  have hφ (s u : ℝ) (hs : 0 ≤ s) (hu : 0 ≤ u) : |φ u - φ s| ≤ 2*K*|u-s| := by
    have e : φ u - φ s = (I u-I s)-(J u-J s) := by unfold φ; ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    have := hI s u hs hu
    have := hJ s u hs hu
    linarith
  have hK : 0 ≤ K := by
    have := hI 0 1 le_rfl zero_le_one
    rw [sub_zero,abs_one,mul_one] at this
    exact (abs_nonneg _).trans this
  have hc : ContinuousOn φ (Ici 0) := by
    refine (LipschitzOnWith.of_dist_le_mul (K:=⟨2*K,by positivity⟩) fun u hu s hs => ?_).continuousOn
    rw [Real.dist_eq,Real.dist_eq]
    exact hφ s u hs hu
  have hii (s u : ℝ) (hs : 0 ≤ s) (hu : 0 ≤ u) : IntervalIntegrable φ volume s u :=
    (hc.mono fun x (hx : x ∈ uIcc s u) => show (0:ℝ) ≤ x from (le_min hs hu).trans hx.1).intervalIntegrable
  have key := Create.small_steps (u:=fun x => I (t+x) + a*∫ y in t..(t+x), φ y) (C:=E)
    (R:=K+a*(2*K)) (T:=1) zero_le_one (fun x y hx hxy hy => by
      have h0x : 0 ≤ t+x := by linarith
      have h0y : 0 ≤ t+y := by linarith
      have h1 := h (t+x) (t+y) h0x (by linarith)
      have e1 : t+y-(t+x) = y-x := by ring
      rw [e1] at h1
      have h2 : (∫ z in t..(t+y), φ z) = (∫ z in t..(t+x), φ z) + ∫ z in (t+x)..(t+y), φ z :=
        (intervalIntegral.integral_add_adjacent_intervals (hii _ _ ht h0x) (hii _ _ h0x h0y)).symm
      have h3 : (∫ z in (t+x)..(t+y), φ z) ≤ (y-x)*(φ (t+y)+2*K*(y-x)) := by
        refine (intervalIntegral.integral_mono_on (by linarith) (hii _ _ h0x h0y)
          intervalIntegrable_const (g:=fun _ => φ (t+y)+2*K*(y-x)) fun z hz => ?_).trans_eq ?_
        · have a1 := hφ (t+y) z h0y (h0x.trans hz.1)
          have a2 : |z-(t+y)| ≤ y-x := by
            rw [abs_of_nonpos (by linarith [hz.2])]; linarith [hz.1]
          have a3 := mul_le_mul_of_nonneg_left a2 (show 0 ≤ 2*K by positivity)
          linarith [le_abs_self (φ z-φ (t+y))]
        · rw [intervalIntegral.integral_const,smul_eq_mul,e1]
      have h4 := mul_le_mul_of_nonneg_left h3 ha
      rw [h2]
      have e2 : I (t+y)-J (t+y) = φ (t+y) := rfl
      rw [e2] at h1
      linarith only [h1,h4])
  simp only [add_zero,intervalIntegral.integral_same,mul_zero,mul_one] at key
  exact key

variable {n : ℕ} {l L δ γ d A B C₀ ε τ c κ S₀ K D : ℝ} {b : Kernel} {f f' : Gas n → ℝ}

/-- Error of one unit of time. -/
def drift (n : ℕ) (l δ γ d A B C₀ K D : ℝ) : ℝ :=
  (Count n-1)⁻¹*(2*((376+72*K)*A*l^(γ/2-1)*Count n*D) + δ*(2*(Count n)^2*fluxBound n γ d A B C₀))

/-- The information of the fast data is lost at a rate of the order l^(γ/2). -/
theorem Setting.decay (s : Setting n l δ γ d A B C₀ b f) (hgeo : CollisionGeometry) (hγ : 0 < γ)
    (he : Escapes γ b l L c) (hc : 0 < c) (hl : 48 ≤ l) (hlL : l ≤ L) (hL : L ≤ 2*l) (h5 : 5 ≤ S₀)
    (hS : 8*A*l^(γ/2)*exp (-S₀/2) ≤ c/8)
    (hκ0 : 0 < κ) (hκ1 : κ ≤ 1/8) (hκ2 : κ ≤ exp (-S₀)/8*(normal (slow 8)).toReal)
    (hK0 : 0 < K) (hK : (∫⁻ z, ENNReal.ofReal (‖z‖^2) ∂slowLaw l) ≤ ENNReal.ofReal K)
    (hD : 0 ≤ D) (hbud : Budget l (lift (n:=n) δ f) D)
    (hf' : Measurable f') (h1' : ∀ v, d ≤ f' v) (h2' : ∀ v, f' v ≤ B)
    (hτ : 0 ≤ τ) (h : ∀ᵐ v ∂πN n, |f v - f' v - τ*gasGenerator γ b f v| ≤ ε) :
    level l δ f - level l δ f' ≤ τ*(drift n l δ γ d A B C₀ K D -
      (Count n-1)⁻¹*(κ*c*Count n)*(level l δ f - level L δ f)) + ε*logBound d B C₀ := by
  let G := lift (n:=n) δ f
  have hl0 := s.hl
  have hA0 := s.hA0
  have hN : 0 < Count n := by unfold Count; positivity
  have hN1 : 0 ≤ (Count n-1)⁻¹ := by
    have : 0 ≤ Count n-1 := by unfold Count; push_cast; linarith [n.cast_nonneg (α:=ℝ)]
    positivity
  obtain ⟨hBf,hGB⟩ := lift_finite s.hpos s.h2
  let B' := max 1 (ENNReal.ofReal B * (free n (shell n δ))⁻¹)
  have hB' : B' ≠ ∞ := (max_lt ENNReal.one_lt_top hBf.lt_top).ne
  have hGB' (x) : G x ≤ B' := (hGB x).trans (le_max_right _ _)
  have hG : Measurable G := lift_meas δ s.hf
  have hp := production (L:=L) (S₀:=S₀) (κ:=κ) (c:=c) s.hc hgeo hγ s.hg s.hA0 s.hA s.hb he hc hl hL h5
    hS hκ0 hκ1 hκ2 hK0 hK hG hB' (le_max_left _ _) hGB' hD hbud (lift_contained s.hδ1)
    (lift_conserved s.hd s.h1)
  have hls := level_step hl0 hlL hG hB' (le_max_left _ _) hGB'
  let S := ∑ i, ∫⁻ x, band l L i x * rel (seen l G x) (seen l G (Function.update x i 0)) ∂free n
  let P := ∑ i, ∑ j ∈ Finset.Ioi i, growth l δ γ b f i j
  let M := ∑ i, ∑ j ∈ Finset.Ioi i, losses l δ γ b f i j
  let q := ENNReal.ofReal (κ*c*Count n)
  let E := 2*((376+72*K)*A*l^(γ/2-1)*Count n*D)
  change P + q*S ≤ M + ENNReal.ofReal E at hp
  change info l G ≤ info L G + S at hls
  have hP : P ≠ ∞ := ENNReal.sum_ne_top.mpr fun i _ => ENNReal.sum_ne_top.mpr fun j hj =>
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (s.flux_up (Finset.mem_Ioi.mp hj).ne).1
  have hM : M ≠ ∞ := ENNReal.sum_ne_top.mpr fun i _ => ENNReal.sum_ne_top.mpr fun j hj =>
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (s.flux_up (Finset.mem_Ioi.mp hj).ne).2
  have hq0 : 0 < κ*c*Count n := by positivity
  have hr : M + ENNReal.ofReal E ≠ ∞ := ENNReal.add_ne_top.mpr ⟨hM,ENNReal.ofReal_ne_top⟩
  have hqS : q*S ≠ ∞ := ne_top_of_le_ne_top hr (le_add_self.trans hp)
  have hSf : S ≠ ∞ := fun h => hqS (by
    rw [h,ENNReal.mul_top (ENNReal.ofReal_pos.mpr hq0).ne'])
  have hE0 : 0 ≤ E := by unfold E; positivity
  have r1 : P.toReal + κ*c*Count n*S.toReal ≤ M.toReal + E := by
    have := ENNReal.toReal_mono hr hp
    rwa [ENNReal.toReal_add hP hqS,ENNReal.toReal_add hM ENNReal.ofReal_ne_top,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hq0.le,ENNReal.toReal_ofReal hE0] at this
  have hiL := (info_real (hl0.trans_le hlL) hG hB' hGB').1
  have r2 : level l δ f - level L δ f ≤ S.toReal := by
    have := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hiL,hSf⟩) hls
    rw [ENNReal.toReal_add hiL hSf] at this
    change (info l G).toReal - (info L G).toReal ≤ _
    linarith
  refine (s.level_step_time hf' h1' h2' hτ h).trans (add_le_add (mul_le_mul_of_nonneg_left ?_ hτ) le_rfl)
  have r3 := mul_le_mul_of_nonneg_left r2 hq0.le
  have r4 : P.toReal - M.toReal + δ*(2*(Count n)^2*fluxBound n γ d A B C₀) ≤
      E + δ*(2*(Count n)^2*fluxBound n γ d A B C₀) - κ*c*Count n*(level l δ f - level L δ f) := by
    linarith
  refine (mul_le_mul_of_nonneg_left r4 hN1).trans_eq ?_
  unfold drift E
  ring

end KacRelaxation.Fast
