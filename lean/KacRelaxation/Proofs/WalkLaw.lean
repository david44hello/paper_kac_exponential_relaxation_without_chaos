-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.PairSlope
public import KacRelaxation.Proofs.TouchFTC
public import KacRelaxation.Proofs.TouchMeas
public import KacRelaxation.Proofs.SmoothLimit
public import KacRelaxation.Proofs.SmoothFatou
public import KacRelaxation.Proofs.DissFatou
public import KacRelaxation.Proofs.WalkMoments

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation

theorem smooth_walk_law {n : ℕ} {F : ℝ → Walk n → ℝ} (hF : WalkSolution F)
    {ε B : ℝ} (he : 0 < ε) (hb : 0 < B)
    (hc : ∀ t, 0 ≤ t → ∀ᵐ v ∂σ n, F t v ≤ B) :
    Dissipates (fun t => smoothH (σ n) ε (F t) / Count n)
      (fun t => smoothWalkD ε (F t)) ∧
    AEMeasurable (fun t => smoothWalkD ε (F t)) (volume.restrict (Ici 0)) := by
  let _ := walk_probability n
  let u (r : ℝ) := smoothH (σ n) ε (F r) / Count n
  have hn (r : ℝ) (hr : 0 ≤ r) : 0 ≤ u r :=
    div_nonneg (smooth_nonneg (hF.1.1 r hr) ⟨B, hc r hr⟩ he) (walk_jump n).freq.le
  have hl := smooth_lipschitz hF he hb hc
  have hs (s : ℝ) (hs : 0 < s) :
      ∃ (m : ℝ → ℝ) (a : ℝ), HasDerivAt m a s ∧ a ≤ 0 ∧
        smoothWalkD ε (F s) = ENNReal.ofReal (-a) ∧
        ∀ t, 0 ≤ t → m t - m s ≤ u t - u s := by
    have hf := hF.1.1 s hs.le
    have hp := (log_test hf.meas he hb).2.1
    have hder := ((test_time hF he hb hp).2 s hs).1
    have hpair := pair_slope he hb hf (hc s hs.le) (walk_symmetry hF s hs.le)
    exact ⟨_, _, hder, hpair.1, hpair.2, test_touch hF he hb hc hs.le⟩
  exact ⟨tangent_integral hl hn hs, tangent_meas hl hs⟩

/-- Entropy dissipation on each closed time interval for bounded initial
densities, including ones that vanish on sets of positive mass. -/
theorem walk_law : WalkEntropyLaw := by
  intro n F K _ hF hcap
  let _ := walk_probability n
  have hc := walk_cap hF hcap
  refine ⟨fun t ht => ⟨hc t ht, walk_symmetry hF t ht⟩, ?_⟩
  let ε := fun j : ℕ => 1 / ((j:ℝ)+1)
  have hε (j : ℕ) : 0 < ε j := by unfold ε; positivity
  have hs (j : ℕ) := smooth_walk_law hF (hε j) (exp_pos (K*Count n)) hc
  refine diss_of_limit (fun j => (hs j).1) ?_ ?_ (fun j => (hs j).2)
  · intro t ht
    exact (smoothH_limit (hF.1.1 t ht) ⟨_, hc t ht⟩).div_const _
  · intro t ht
    exact walk_fatou (hF.1.1 t ht) (fun _ _ hx hy => smoothD_limit hx hy)

theorem all_walk_moments {k : ℝ} (hk : 1 < k) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (F : ℝ → Walk n → ℝ), WalkSolution F →
      ∀ t : ℝ, 0 ≤ t → moment (σ n) (F t) k ≤ C * moment (σ n) (F 0) k := by
  obtain ⟨C, hC, h⟩ := walk_moments hk
  exact ⟨C, hC, fun n F hF t ht => h n F hF t ht (walk_symmetry hF t ht)⟩

/-- Theorem 2.3 from the static estimate of Theorem 2.1. -/
theorem decay_from_linear {k : ℝ} (hk : 1 < k) (hl : WalkLinear) : WalkDecay k :=
  walk_decay_of_linear hk hl walk_law

end KacRelaxation
