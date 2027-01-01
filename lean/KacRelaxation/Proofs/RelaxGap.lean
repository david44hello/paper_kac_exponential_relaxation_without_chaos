-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.RelaxForget
public import KacRelaxation.Proofs.FixedSwap
public import KacRelaxation.Proofs.CutSum
public import KacRelaxation.Proofs.GasSemigroup

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation.Relax

open Tightening Shell
variable {n : ℕ} {γ a m B d Δ : ℝ} {b : Kernel} {i j : Idx n} {u : Gas n → ℝ}

/-- One pair, for a function that does not change when the two velocities are exchanged. -/
lemma pair_compare (γ : ℝ) (hb : Angular b) (hl : Lower b a m) (v w : V) {Θ : V → ℝ≥0∞} (hm : Measurable Θ)
    (hsym : ∀ᵐ s ∂angular, Θ (-s) = Θ s) :
    (∫⁻ s, ENNReal.ofReal (rate γ (capPair a m) v w s)*Θ s ∂angular) ≤
      2*∫⁻ s, ENNReal.ofReal (rate γ b v w s)*Θ s ∂angular := by
  have hr : Measurable (fun s : V => ENNReal.ofReal (rate γ b v w s)) := by
    unfold rate
    exact (measurable_const.mul (hb.1.comp (angle_fixed_measurable _))).ennreal_ofReal
  let G := fun s => ENNReal.ofReal (rate γ b v w s)*Θ s
  have hG : Measurable G := hr.mul hm
  have hn : (∫⁻ s, G s ∂angular) = ∫⁻ s, G (-s) ∂angular := by
    have hneg := angular_isometry (LinearIsometryEquiv.neg ℝ (E := V))
    have hmap := lintegral_map (μ:=angular) hG hneg.measurable
    rw [hneg.map_eq] at hmap
    exact hmap
  have h2 : 2*(∫⁻ s, G s ∂angular) = ∫⁻ s, (G s+G (-s)) ∂angular := by
    rw [lintegral_add_left hG,← hn,two_mul]
  change _ ≤ 2*(∫⁻ s, G s ∂angular)
  rw [h2]
  refine lintegral_mono_ae (hsym.mono fun s hs => ?_)
  change _ ≤ ENNReal.ofReal (rate γ b v w s)*Θ s + ENNReal.ofReal (rate γ b v w (-s))*Θ (-s)
  rw [hs,← add_mul,← ENNReal.ofReal_add (rate_nonneg hb γ _ _ _) (rate_nonneg hb γ _ _ _)]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal (cap_rate_le γ hb hl _ _ _)) le_rfl

lemma flow_compare (h : CollisionGeometry) (γ : ℝ) (hb : Angular b) (hl : Lower b a m)
    (hf : Measurable u) (hs : Symmetric (πN n) u) (hij : i ≠ j) :
    flow γ (capPair a m) i j (fun v w => ENNReal.ofReal (square₂ u v w)) ≤
      2*flow γ b i j (fun v w => ENNReal.ofReal (square₂ u v w)) := by
  let _ := angle_probability
  have hT : Measurable (Function.uncurry fun (x : Gas n) (s : V) =>
      ENNReal.ofReal (square₂ u x (changePair i j x s))) :=
    (((hf.comp measurable_fst).sub (hf.comp (gas_change_meas i j))).pow_const 2).ennreal_ofReal
  have him : Measurable (fun x : Gas n => ∫⁻ s, ENNReal.ofReal (rate γ b (x i) (x j) s) *
      ENNReal.ofReal (square₂ u x (changePair i j x s)) ∂angular) :=
    ((gas_rate_meas i j γ hb).ennreal_ofReal.mul hT).lintegral_prod_right'
  have key : ∀ᵐ x ∂πN n, (∫⁻ s, ENNReal.ofReal (rate γ (capPair a m) (x i) (x j) s) *
      ENNReal.ofReal (square₂ u x (changePair i j x s)) ∂angular) ≤
        2*∫⁻ s, ENNReal.ofReal (rate γ b (x i) (x j) s) *
          ENNReal.ofReal (square₂ u x (changePair i j x s)) ∂angular := by
    filter_upwards [Measure.ae_ae_of_ae_prod (both_gas_states h hij (hs (Equiv.swap i j)))] with x hx
    refine pair_compare γ hb hl (x i) (x j) (Θ:=fun s => ENNReal.ofReal (square₂ u x (changePair i j x s)))
      (hT.comp measurable_prodMk_left) (hx.mono fun s hw => ?_)
    have e1 : u (changePair i j x (-s)) = u (changePair i j x s) := by
      rw [change_swap_neg i j hij]; exact hw.2
    unfold square₂
    rw [e1]
  exact (lintegral_mono_ae key).trans_eq (lintegral_const_mul _ him)

/-- The generator against the function itself. -/
lemma generator_form (h : CollisionGeometry) (hb : Cutoff b) (hγ : 0 ≤ γ) (hu : Measurable u)
    (hB : ∀ v, |u v| ≤ B) : (∫ v, gasGenerator γ b u v*u v ∂πN n) ≤ 0 ∧
      form γ b u = ENNReal.ofReal (-2*∫ v, gasGenerator γ b u v*u v ∂πN n) := by
  let _ := angle_probability
  let _ := gas_probability n
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have h1 : Measurable (fun q : Gas n × Gas n => u q.1) := hu.comp measurable_fst
  have h2 : Measurable (fun q : Gas n × Gas n => u q.2) := hu.comp measurable_snd
  let g := fun v w : Gas n => (u v-u w)*u v
  have hg : Measurable (Function.uncurry g) := (h1.sub h2).mul h1
  have hd (v w : Gas n) : |u v-u w| ≤ 2*B := (abs_sub _ _).trans (by linarith [hB v,hB w])
  have hgb : ∃ Q, ∀ v w, |g v w| ≤ Q := ⟨2*B*B,fun v w => by
    change |(u v-u w)*u v| ≤ _
    rw [abs_mul]; exact mul_le_mul (hd v w) (hB v) (abs_nonneg _) (by positivity)⟩
  have hq : Measurable (Function.uncurry (square₂ u)) := (h1.sub h2).pow_const 2
  have hqb : ∃ Q, ∀ v w, |square₂ u v w| ≤ Q := ⟨(2*B)^2,fun v w => by
    unfold square₂; rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hd v w) 2⟩
  have hsum := gas_generator_sum hb hγ u u hg hgb (ae_of_all _ fun v w => rfl)
  let S := fun i j : Idx n => ∫ p, weighted γ b i j (square₂ u) p ∂(πN n).prod angular
  have hhalf (i j : Idx n) (hj : j ∈ Finset.Ioi i) :
      (∫ p, weighted γ b i j g p ∂(πN n).prod angular) = S i j/2 := by
    have hij := (Finset.mem_Ioi.mp hj).ne
    have h3 := weighted_swap (gas_balance h) hb hγ hij hg hgb
    have i1 := weighted_int hb hγ i j hg hgb
    have i2 := weighted_int hb hγ i j (g:=fun v w => g w v) (hg.comp measurable_swap)
      (by obtain ⟨Q,hQ⟩ := hgb; exact ⟨Q,fun v w => hQ w v⟩)
    have h4 : S i j = (∫ p, weighted γ b i j g p ∂(πN n).prod angular) +
        ∫ p, weighted γ b i j (fun v w => g w v) p ∂(πN n).prod angular := by
      rw [← integral_add i1 i2]
      exact integral_congr_ae (ae_of_all _ fun p => by unfold weighted square₂ g; ring)
    rw [h4,← h3]; ring
  have hS0 (i j : Idx n) : 0 ≤ S i j := integral_nonneg fun p =>
    mul_nonneg (rate_nonneg hb.1 _ _ _ _) (sq_nonneg _)
  have hN : 0 ≤ (Count n-1)⁻¹ := by
    have : 0 ≤ Count n-1 := by unfold Count; push_cast; linarith [n.cast_nonneg (α:=ℝ)]
    positivity
  have e1 : (∫ v, gasGenerator γ b u v*u v ∂πN n) = -((Count n-1)⁻¹*∑ i, ∑ j ∈ Finset.Ioi i, S i j)/2 := by
    rw [hsum,Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => hhalf i j hj]
    simp only [← Finset.sum_div]; ring
  have hSS : 0 ≤ ∑ i, ∑ j ∈ Finset.Ioi i, S i j := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hS0 i j
  have hpos := mul_nonneg hN hSS
  refine ⟨by rw [e1]; linarith,?_⟩
  have e2 : -2*(∫ v, gasGenerator γ b u v*u v ∂πN n) = (Count n-1)⁻¹*∑ i, ∑ j ∈ Finset.Ioi i, S i j := by
    rw [e1]; ring
  rw [e2,ENNReal.ofReal_mul hN,ENNReal.ofReal_sum_of_nonneg fun i _ => Finset.sum_nonneg fun j _ => hS0 i j]
  unfold form
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun j _ => hS0 i j]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← weighted_flow hb.1 γ i j hq]
  exact (ofReal_integral_eq_lintegral_ofReal (weighted_int hb hγ i j hq hqb) (ae_of_all _ fun p =>
    mul_nonneg (rate_nonneg hb.1 _ _ _ _) (sq_nonneg _))).symm

/-- The gap for our kernels, from the printed case. -/
lemma gap_compare (h : CollisionGeometry) (gap : UniformGap) (hγ : 0 < γ) (hg : γ ≤ 1) (hb : Cutoff b) :
    ∃ Δ : ℝ, 0 < Δ ∧ ∀ (n : ℕ) (u : Gas n → ℝ), Measurable u → (∃ B, ∀ v, |u v| ≤ B) →
      Symmetric (πN n) u → (∫ v, u v ∂πN n) = 0 →
      (∫ v, gasGenerator γ b u v*u v ∂πN n) ≤ -Δ*∫ v, u v^2 ∂πN n := by
  obtain ⟨a,m,hl⟩ := hb.2.1
  obtain ⟨Δ,hΔ,hgap⟩ := gap γ hγ hg _ (cap_even hl.1 hl.2.1 hl.2.2.1)
  refine ⟨Δ/4,by positivity,fun n u hu ⟨B,hB⟩ hs h0 => ?_⟩
  obtain ⟨h1,h2⟩ := generator_form h hb hγ.le hu hB
  have h3 := hgap n u hu ⟨B,hB⟩ hs h0
  have h4 : form γ (capPair a m) u ≤ 2*form γ b u := by
    unfold form
    rw [mul_left_comm]
    refine mul_le_mul' le_rfl ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j hj => flow_compare h γ hb.1 hl hu hs (Finset.mem_Ioi.mp hj).ne
  have h5 := h3.trans h4
  have h6 : 2*form γ b u = ENNReal.ofReal (2*(-2*∫ v, gasGenerator γ b u v*u v ∂πN n)) := by
    rw [h2,ENNReal.ofReal_mul zero_le_two]; norm_num
  rw [h6,ENNReal.ofReal_le_ofReal_iff (by linarith)] at h5
  linarith

/-- Decay of the variance along the evolution. -/
theorem variance_decay (h : CollisionGeometry) (gap : UniformGap) (hγ : 0 < γ) (hg : γ ≤ 1) (hb : Cutoff b) :
    ∃ Δ : ℝ, 0 < Δ ∧ ∀ (n : ℕ) (F : ℝ → Gas n → ℝ), CutSolution γ b F → Bdd (πN n) (F 0) →
      (∃ d, 0 < d ∧ ∀ᵐ v ∂πN n, d ≤ F 0 v) → ∀ t, 0 ≤ t →
      (∫ v, (F t v-1)^2 ∂πN n) ≤ exp (-2*Δ*t)*∫ v, (F 0 v-1)^2 ∂πN n := by
  obtain ⟨Δ,hΔ,hgap⟩ := gap_compare h gap hγ hg hb
  refine ⟨Δ,hΔ,fun n F hF ⟨B,hB⟩ ⟨d,hd,hd0⟩ t ht => ?_⟩
  let _ := gas_probability n
  have hdB : d ≤ B := by
    obtain ⟨v,h1,h2⟩ := (hB.and hd0).exists; exact h2.trans h1
  have hB0 : 0 < B := hd.trans_le hdB
  obtain ⟨f,R,hR,hfm,hfb,hfs,hfF,hstep⟩ := good_family h hb hγ.le hF hd hdB hd0 hB
  let g := fun (s : ℝ) v => f s v-1
  have hgm (s) : Measurable (g s) := (hfm s).sub_const 1
  have hgb (s) (v : Gas n) : |g s v| ≤ B+1 := abs_le.mpr
    ⟨by unfold g; linarith [(hfb s v).1],by unfold g; linarith [(hfb s v).2]⟩
  have bi {k : Gas n → ℝ} (hk : Measurable k) {Q : ℝ} (hQ : ∀ᵐ v ∂πN n, |k v| ≤ Q) : Integrable k (πN n) :=
    (integrable_const Q).mono' hk.aestronglyMeasurable hQ
  let y := fun s => ∫ v, g s v^2 ∂πN n
  have hy (s : ℝ) (hs : 0 ≤ s) : (∫ v, (F s v-1)^2 ∂πN n) = y s :=
    integral_congr_ae ((hfF s hs).mono fun v hv => by unfold g; dsimp only; rw [hv])
  have hgen (s : ℝ) : gasGenerator γ b (f s) = gasGenerator γ b (g s) := by
    funext v; unfold gasGenerator g; simp only [sub_sub_sub_cancel_right]
  have hsqi (s : ℝ) : Integrable (fun v => g s v^2) (πN n) := bi ((hgm s).pow_const 2) (Q:=(B+1)^2)
    (ae_of_all _ fun v => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hgb s v) 2)
  have hmean (s : ℝ) (hs : 0 ≤ s) : (∫ v, g s v ∂πN n) = 0 := by
    have hi : Integrable (f s) (πN n) := bi (hfm s) (Q:=B) (ae_of_all _ fun v => by
      rw [abs_of_nonneg (hd.le.trans (hfb s v).1)]; exact (hfb s v).2)
    unfold g
    rw [integral_sub hi (integrable_const 1),integral_congr_ae (hfF s hs),(hF.1.1 s hs).mass]
    simp
  have hgsym (s : ℝ) : Symmetric (πN n) (g s) := fun e => ae_of_all _ fun v => by
    unfold g; rw [hfs s e v]
  obtain ⟨Q,hQ,hnorm⟩ := Create.generator_norm hb hγ.le n
  have hLb (s : ℝ) : ∀ᵐ v ∂πN n, |gasGenerator γ b (g s) v*g s v| ≤ Q*(B+1)*(B+1) :=
    (gas_shell n).mono fun v hv => by
      rw [abs_mul]
      exact mul_le_mul (hnorm _ _ (by linarith) (hgb s) v hv.1) (hgb s v) (abs_nonneg _) (by positivity)
  have hLi (s : ℝ) : Integrable (fun v => gasGenerator γ b (g s) v*g s v) (πN n) :=
    bi ((gas_generator_meas hb.1 γ (hgm s)).mul (hgm s)) (hLb s)
  have key := Near.relax_steps (E:=y) (t₀:=0) (T:=t) (K:=0) (c:=2*Δ)
    (R:=2*R*(B+1)+2*Δ*(R*(2*B+2))) (M:=(B+1)^2) (by positivity) ht (fun s _ _ => by
      have h0 : 0 ≤ y s := integral_nonneg fun v => sq_nonneg _
      rw [sub_zero,abs_of_nonneg h0]
      refine (integral_mono (hsqi s) (integrable_const ((B+1)^2)) fun v => ?_).trans_eq (by simp)
      have := pow_le_pow_left₀ (abs_nonneg _) (hgb s v) 2
      rwa [sq_abs] at this) (fun s r hs hsr hr => by
      obtain ⟨p1,p2⟩ := hstep s r hs hsr
      have hds : 0 ≤ r-s := by linarith
      -- Lipschitz
      have l1 : y s - y r ≤ R*(r-s)*(2*B+2) := by
        have : y s - y r = ∫ v, (g s v^2-g r v^2) ∂πN n := (integral_sub (hsqi s) (hsqi r)).symm
        rw [this]
        refine (integral_mono_ae ((hsqi s).sub (hsqi r)) (integrable_const (R*(r-s)*(2*B+2)))
          (p1.mono fun v hv => ?_)).trans_eq (by simp)
        have e1 : g s v^2-g r v^2 = -(f r v-f s v)*(g s v+g r v) := by unfold g; ring
        change g s v^2-g r v^2 ≤ _
        rw [e1]
        refine (le_abs_self _).trans ?_
        rw [abs_mul,abs_neg]
        refine mul_le_mul hv ((abs_add_le _ _).trans ?_) (abs_nonneg _) (by positivity)
        linarith [hgb s v,hgb r v]
      have l2 : y r - y s ≤ 2*(r-s)*(∫ v, gasGenerator γ b (g r) v*g r v ∂πN n) + 2*R*(B+1)*(r-s)^2 := by
        have : y r - y s = ∫ v, (g r v^2-g s v^2) ∂πN n := (integral_sub (hsqi r) (hsqi s)).symm
        have hRi : Integrable (fun v => 2*(r-s)*(gasGenerator γ b (g r) v*g r v)+2*R*(B+1)*(r-s)^2) (πN n) :=
          ((hLi r).const_mul _).add (integrable_const _)
        rw [this]
        refine (integral_mono_ae ((hsqi r).sub (hsqi s)) hRi (p2.mono fun v hv => ?_)).trans_eq ?_
        · change g r v^2-g s v^2 ≤ 2*(r-s)*(gasGenerator γ b (g r) v*g r v)+2*R*(B+1)*(r-s)^2
          rw [hgen r] at hv
          let e := f r v-f s v-(r-s)*gasGenerator γ b (g r) v
          have e1 : g r v^2-g s v^2 = 2*(r-s)*(gasGenerator γ b (g r) v*g r v)+2*(e*g r v)-(f r v-f s v)^2 := by
            unfold e g; ring
          have e2 : e*g r v ≤ R*(r-s)^2*(B+1) := by
            refine (le_abs_self _).trans ?_
            rw [abs_mul]
            exact mul_le_mul hv (hgb r v) (abs_nonneg _) (by positivity)
          rw [e1]; linarith [sq_nonneg (f r v-f s v)]
        · rw [integral_add ((hLi r).const_mul _) (integrable_const _),integral_const_mul]; simp
      have l3 := hgap n (g r) (hgm r) ⟨B+1,hgb r⟩ (hgsym r) (hmean r (hs.trans hsr))
      have l4 := mul_le_mul_of_nonneg_left l3 (show 0 ≤ 2*(r-s) by linarith)
      have l5 := mul_le_mul_of_nonneg_left l1 (show 0 ≤ 2*Δ*(r-s) by positivity)
      change 2*(r-s)*_ ≤ 2*(r-s)*(-Δ*y r) at l4
      linarith)
  rw [hy t ht,hy 0 le_rfl]
  simp only [sub_zero,zero_add] at key
  refine key.trans (le_of_eq ?_)
  congr 2; ring

/-- The spectral gap in the form that is used in the proof of Theorem 5.1. -/
theorem spectral_gap (h : CollisionGeometry) (gap : UniformGap) (hγ : 0 < γ) (hg : γ ≤ 1) (hb : Cutoff b)
    {P : GasFlow} (hP : ∀ n, Evolution (πN n) (Symmetric (πN n)) (P n) ∧
      ∀ f, Density (πN n) f → Symmetric (πN n) f → CutSolution γ b (fun t => P n t f)) : Spectral P := by
  obtain ⟨Δ,hΔ,hdec⟩ := variance_decay h gap hγ hg hb
  refine ⟨Δ,hΔ,fun n t ht f hf hs => ?_⟩
  let _ := gas_probability n
  have hev := (hP n).1
  have hact := hev.act t ht
  intro m
  have hm : 0 ≤ m := integral_nonneg_of_ae hf.nonneg
  let c := (m+1)⁻¹
  have hc : 0 < c := by positivity
  have hone : Part (πN n) (fun _ => (1:ℝ)) := Part.const zero_le_one
  let f₁ := fun v => f v+1
  have hf₁ : Part (πN n) f₁ := by
    refine ⟨hf.meas.add_const 1,hf.nonneg.mono fun v hv => by change 0 ≤ f v+1; linarith,?_⟩
    obtain ⟨B,hB⟩ := hf.bdd; exact ⟨B+1,hB.mono fun v hv => by change f v+1 ≤ _; linarith⟩
  let g := fun v => c*f₁ v
  have hgp : Part (πN n) g := by
    refine ⟨hf₁.meas.const_mul c,hf₁.nonneg.mono fun v hv => mul_nonneg hc.le hv,?_⟩
    obtain ⟨B,hB⟩ := hf₁.bdd; exact ⟨c*B,hB.mono fun v hv => mul_le_mul_of_nonneg_left hv hc.le⟩
  have hgd : Density (πN n) g := by
    refine ⟨hgp.meas,hgp.nonneg,?_⟩
    unfold g f₁
    rw [integral_const_mul,integral_add hf.integrable (integrable_const 1)]
    simp only [integral_const,probReal_univ,smul_eq_mul,mul_one]
    exact inv_mul_cancel₀ (by positivity)
  have hgs : Symmetric (πN n) g := fun e => (hs e).mono fun v hv => by change c*(f (v ∘ e)+1) = c*(f v+1); rw [hv]
  have hg0 := hev.init g hgd hgs
  have hb0 : Bdd (πN n) (P n 0 g) := by
    obtain ⟨B,hB⟩ := hgp.bdd; exact ⟨B,(hg0.and hB).mono fun v hv => by rw [hv.1]; exact hv.2⟩
  have hd0 : ∀ᵐ v ∂πN n, c ≤ P n 0 g v := (hg0.and hf.nonneg).mono fun v hv => by
    rw [hv.1]; change c ≤ c*(f v+1); nlinarith [hv.2]
  have main := hdec n (fun t => P n t g) ((hP n).2 g hgd hgs) hb0 ⟨c,hc,hd0⟩ t ht
  -- back to f
  have hPg : ∀ᵐ v ∂πN n, P n t g v = c*(P n t f v+1) := by
    have a1 := hact.scale f₁ hf₁ c hc.le
    have a2 := hact.add f (fun _ => 1) hf hone
    have a3 := hact.const (c:=1) zero_le_one
    filter_upwards [a1,a2,a3] with v h1 h2 h3
    change P n t (fun x => c*f₁ x) v = _
    rw [h1]
    change c*P n t (fun x => f x+1) v = _
    rw [h2,h3]
  have hcm : c*(m+1) = 1 := inv_mul_cancel₀ (by positivity)
  have e1 : (∫ v, (P n t g v-1)^2 ∂πN n) = c^2*∫ v, (P n t f v-m)^2 ∂πN n := by
    rw [← integral_const_mul]
    refine integral_congr_ae (hPg.mono fun v hv => ?_)
    dsimp only; rw [hv]
    have : c*(P n t f v+1)-1 = c*(P n t f v-m) := by linear_combination hcm
    rw [this]; ring
  have e2 : (∫ v, (P n 0 g v-1)^2 ∂πN n) = c^2*∫ v, (f v-m)^2 ∂πN n := by
    rw [← integral_const_mul]
    refine integral_congr_ae (hg0.mono fun v hv => ?_)
    dsimp only; rw [hv]
    have : c*(f v+1)-1 = c*(f v-m) := by linear_combination hcm
    change (c*(f v+1)-1)^2 = _
    rw [this]; ring
  rw [e1,e2,mul_left_comm] at main
  exact le_of_mul_le_mul_left main (by positivity)

/-- Theorem 5.1. Exponential relaxation without chaos, for hard potentials with cut-off and all N ≥ 2. -/
theorem exponential_relaxation (gas : GasInputs) (gap : UniformGap) (hγ : 0 < γ) (hg : γ ≤ 1)
    (hb : Cutoff b) : ∃ c : ℝ, 0 < c ∧ Relaxation γ b c :=
  relaxation_from_gap ⟨gas,bounded_semigroup⟩ hγ hg hb fun _ hP => spectral_gap gas.collision gap hγ hg hb hP

end KacRelaxation.Relax
