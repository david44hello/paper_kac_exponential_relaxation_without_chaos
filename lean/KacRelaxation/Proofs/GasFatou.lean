-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.GasIntegrand

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation

variable {n : ℕ} {γ : ℝ} {b : Kernel} {f : Gas n → ℝ}

def StableDiss : Prop :=
  ∀ {x y : ℝ} {X Y ε : ℕ → ℝ}, 0 ≤ x → 0 ≤ y →
    Tendsto X atTop (𝓝 x) → Tendsto Y atTop (𝓝 y) →
    (∀ j, 0 ≤ X j) → (∀ j, 0 ≤ Y j) →
    Tendsto ε atTop (𝓝 0) → (∀ j, 0 < ε j) →
    diss x y ≤ liminf (fun j => regular (ε j) (X j) (Y j)) atTop

private theorem pointwise_liminf (h : CollisionGeometry) (hs : StableDiss)
    {F : ℕ → Gas n → ℝ} {ε : ℕ → ℝ} {B : ℕ → Kernel}
    (hr : ∀ v w u, ∀ᶠ j in atTop, rate γ (B j) v w u = rate γ b v w u)
    (hf : Density (πN n) f) (hF : ∀ j, Density (πN n) (F j))
    (ha : ∀ᵐ v ∂πN n, Tendsto (fun j => F j v) atTop (𝓝 (f v)))
    (he : Tendsto ε atTop (𝓝 0)) (he' : ∀ j, 0 < ε j) :
    ∀ᵐ p ∂(πN n).prod angular, collisionTerm γ b f diss p ≤
      liminf (fun j => collisionTerm γ (B j) (F j) (regular (ε j)) p) atTop := by
  have ht : ∀ᵐ v ∂πN n,
      0 ≤ f v ∧ Tendsto (fun j => F j v) atTop (𝓝 (f v)) ∧ ∀ j, 0 ≤ F j v :=
    hf.nonneg.and (ha.and (ae_all_iff.mpr fun j => (hF j).nonneg))
  have h01 : (0 : Idx n) ≠ 1 := Fin.zero_ne_one
  filter_upwards [both_gas_states h h01 ht] with p hp
  have hd := hs hp.2.1 hp.1.1 hp.2.2.1 hp.1.2.1 hp.2.2.2 hp.1.2.2 he he'
  refine le_trans (mul_le_mul_of_nonneg_left hd
    (show 0 ≤ ENNReal.ofReal (rate γ b (p.1 0) (p.1 1) p.2) from bot_le)) ?_
  rw [← ENNReal.liminf_const_mul_of_ne_top ENNReal.ofReal_ne_top]
  refine liminf_le_liminf ?_
  filter_upwards [hr (p.1 0) (p.1 1) p.2] with j hj
  simp only [collisionTerm, hj, le_refl]

theorem gas_fatou (h : CollisionGeometry) (hs : StableDiss) (hb : Angular b)
    {F : ℕ → Gas n → ℝ} {ε : ℕ → ℝ} {B : ℕ → Kernel}
    (hB : ∀ j, Angular (B j))
    (hr : ∀ v w u, ∀ᶠ j in atTop, rate γ (B j) v w u = rate γ b v w u)
    (hf : Density (πN n) f) (hF : ∀ j, Density (πN n) (F j))
    (hl : Tendsto (fun j => ∫ v, |F j v - f v| ∂πN n) atTop (𝓝 0))
    (he : Tendsto ε atTop (𝓝 0)) (he' : ∀ j, 0 < ε j) :
    gasD γ b f ≤ liminf (fun j => smoothGasD γ (B j) (ε j) (F j)) atTop := by
  let _ := gas_probability n
  let P := (πN n).prod angular
  let T := fun j => collisionTerm γ (B j) (F j) (regular (ε j))
  let U := fun j => ∫⁻ p, T j p ∂P
  obtain ⟨k,hk,hk'⟩ : ∃ k : ℕ → ℕ,
      Tendsto (fun j => U (k j)) atTop (𝓝 (liminf U atTop)) ∧ Tendsto k atTop atTop :=
    exists_seq_tendsto_liminf
  obtain ⟨l,hmono,ha⟩ := Tightening.distOne_subseq hf (fun j => hF (k j)) (hl.comp hk')
  have ht := hk'.comp hmono.tendsto_atTop
  have hp := pointwise_liminf h hs (γ := γ) (b := b)
    (B := fun j => B (k (l j))) (fun v w u => ht.eventually (hr v w u)) hf
    (fun j => hF (k (l j))) ha (he.comp ht) (fun j => he' _)
  have hD : (∫⁻ p, collisionTerm γ b f diss p ∂P) ≤ liminf U atTop := by
    refine (lintegral_mono_ae hp).trans ?_
    refine (lintegral_liminf_le (μ := P) (f := fun j => T (k (l j)))
      (fun j => term_meas _ (hB _) (hF _).meas _)).trans_eq ?_
    exact (hk.comp hmono.tendsto_atTop).liminf_eq
  have hrw (j) : smoothGasD γ (B j) (ε j) (F j) = U j * (4:ℝ≥0∞)⁻¹ := by
    rw [smooth_term γ (hB j) (hF j).meas, div_eq_mul_inv]
  simp only [hrw, gas_term γ hb hf.meas, div_eq_mul_inv]
  rw [ENNReal.liminf_mul_const_of_ne_top (by norm_num : (4 : ℝ≥0∞)⁻¹ ≠ ⊤)]
  rw [mul_comm _ (liminf U atTop)]
  exact mul_le_mul_of_nonneg_right hD bot_le

end KacRelaxation
