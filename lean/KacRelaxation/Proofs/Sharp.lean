-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.LocalRatio
public import KacRelaxation.Proofs.Marginal
public import KacRelaxation.Proofs.MixBasic
public import KacRelaxation.Proofs.MixEntropy
public import KacRelaxation.Proofs.MixELower
public import KacRelaxation.Proofs.MixLog
public import KacRelaxation.Proofs.MixGaussian
public import KacRelaxation.Proofs.MixRatio
public import KacRelaxation.Proofs.GaussianMoment
public import KacRelaxation.Proofs.MixScale
public import KacRelaxation.Proofs.Posterior
public import KacRelaxation.Proofs.SymSum
public import KacRelaxation.Proofs.DissIntegration
public import KacRelaxation.Proofs.RotationInvariant

@[expose] public section
noncomputable section
open Real MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation
namespace Temp

theorem limits (hlocal : LocalInputs) (p : Temp) : p.ZLimit ∧ p.Converges := by
  obtain ⟨s, g, _, _, hs, hg, hsg⟩ := hlocal p
  obtain ⟨h₁, h₂⟩ := local_ratio hs
  exact ⟨normalizer_limit hs hg hsg, marginal_of_ratio hsg hs h₁ h₂⟩

theorem entropy_eventually (p : Temp) (hz : p.ZLimit) (hc : p.Converges)
    {u : ℝ} (hu : u < p.δ * p.T / 2 - 2 * p.δ * p.L) :
    ∀ᶠ n : ℕ in atTop, u ≤ h (σ n) (p.F n) := by
  obtain ⟨h₁, h₂, h₃⟩ := mix_entropy_lower p normal_second p.w_bounds
  have hl := (hc (fun x => log (p.w x)) h₁ h₂).sub hz
  have hu' : u < (∫ x, log (p.w x) ∂p.mix) - -p.α := by
    rw [sub_neg_eq_add]
    exact hu.trans_le ((log_cost p).trans h₃)
  filter_upwards [hl.eventually (lt_mem_nhds hu')] with n hn
  obtain ⟨hZ, hf, hs⟩ := mix_density p n
  rw [entropy_identity p n hZ p.w_bounds hf hs]
  exact le_of_lt hn

theorem production_eventually (p : Temp) (hc : p.Converges) :
    ∀ᶠ n : ℕ in atTop, walkD (p.F n) ≤ ENNReal.ofReal (32 * p.δ * p.L) := by
  obtain ⟨hcont, hint, hpost⟩ := posterior_integral p normal_law p.w_bounds
  have hq := hc p.posterior hcont hint
  rw [hpost] at hq
  have hl : 0 ≤ p.L := Real.log_nonneg ((one_le_div p.hot).mpr
    (by linarith [p.large, p.small]))
  filter_upwards [hq.eventually (gt_mem_nhds (show p.δ < 2 * p.δ by linarith [p.hot]))]
    with n hn
  obtain ⟨hZ, hf, hs⟩ := mix_density p n
  have hfpos (v : Walk n) : 0 ≤ p.F n v := by
    refine div_nonneg (Finset.prod_nonneg fun i _ => ?_) hZ.le
    exact ((p.w_bounds (v i)).1.le.trans (p.w_bounds (v i)).2.1)
  obtain ⟨hm, hnn, hi, he⟩ :=
    coord_pair_integral (p.F n) hf hs hfpos p.posterior hcont
      (fun x => (p.w_bounds x).2.2.2)
  have hr := integrate_pair (p.F n)
    (turn_preserves 0 1 (by exact Fin.zero_ne_one)) angleLaw_probability (4 * p.L)
    (by positivity) _ hm hnn hi (mixture_jump p hZ p.w_bounds)
  refine hr.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [he]
  have hpost' : (∫ v, p.posterior (v 0) * p.F n v ∂σ n) ≤ 2 * p.δ := le_of_lt hn
  nlinarith [mul_le_mul_of_nonneg_left hpost' hl, mul_nonneg p.hot.le hl]

end Temp

/-- Theorem 3.1 from the coarea identities and the density local central limit estimate.
All constants precede the entropy and moment targets. -/
theorem thm_sharp (hlocal : Temp.LocalInputs) {k : ℝ} (hk : 1 < k) : Sharp k := by
  obtain ⟨G, hG, hg⟩ := Temp.mixture_moment hk
  obtain ⟨C, M₀, h₀, hC, hM₀, hh₀, chooseTemp⟩ := Temp.scale_choice hk hG
  refine ⟨C, M₀, h₀, hC, hM₀, hh₀, ?_⟩
  intro u M hu hu' hM
  obtain ⟨p, hlower, hmoment, hcost⟩ := chooseTemp u M hu hu' hM
  obtain ⟨hz, hc⟩ := Temp.limits hlocal p
  obtain ⟨hi, htest⟩ := hg p
  have hφ : Continuous fun x : ℝ => ‖x‖ ^ (2*k) :=
    continuous_norm.rpow_const fun _ => Or.inr (by linarith)
  have hm := (hc _ hφ hi).eventually (gt_mem_nhds (htest.trans_lt hmoment))
  filter_upwards [p.mix_cap hz, p.entropy_eventually hz hc hlower, hm,
    p.production_eventually hc] with n hcap he hmn hd
  obtain ⟨_, hf, hs⟩ := p.mix_density n
  exact ⟨p.F n, hf, hs, hcap, le_of_lt hmn, he, hd.trans (ENNReal.ofReal_le_ofReal hcost)⟩

end KacRelaxation
