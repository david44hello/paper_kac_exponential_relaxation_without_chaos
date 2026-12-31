-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.ClusterMean
public import KacRelaxation.Proofs.GasBalance
public import KacRelaxation.Proofs.Frequency
public import KacRelaxation.Proofs.FlowAdd

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation.Cluster

variable {n : ℕ} {γ t : ℝ} {b : Kernel}

def directed (t : ℝ) (v w : Gas n) :=
  ENNReal.ofReal (trial t v * (log (trial t v) - log (trial t w)))

theorem directed_meas (n : ℕ) (ht : 0 < t) :
    Measurable (Function.uncurry (directed (n := n) t)) := by
  have hf := (trial_box n ht.le).meas
  have h₁ : Measurable (fun z : Gas n × Gas n => trial t z.1) := hf.comp measurable_fst
  have h₂ : Measurable (fun z : Gas n × Gas n => trial t z.2) := hf.comp measurable_snd
  exact (h₁.mul (h₁.log.sub h₂.log)).ennreal_ofReal

theorem directed_ge (v w : Gas n) (ht : 0 < t) :
    diss (trial t w) (trial t v) ≤ directed t v w + directed t w v := by
  have hz := z_pos n ht.le
  have hpos (x : Gas n) : 0 < trial t x := by unfold trial weight; positivity
  by_cases h : trial t w = trial t v
  · rw [diss,if_pos h]
    exact bot_le
  rw [diss, if_neg h, if_neg (not_or.mpr ⟨(hpos w).ne', (hpos v).ne'⟩)]
  unfold directed
  refine le_trans (le_of_eq ?_) ENNReal.ofReal_add_le
  congr 1
  ring

theorem direct_flow (hb : Angular b) (hrev : Balance) (ht : 0 < t) :
    gasD γ b (trial (n := n) t) ≤
      (flow γ b 0 1 (directed (n := n) t) + flow γ b 0 1 (directed (n := n) t)) / 4 := by
  let _ := angle_probability
  let W := fun (v : Gas n) (u : V) => ENNReal.ofReal (rate γ b (v 0) (v 1) u)
  have he := hrev n 0 1 Fin.zero_ne_one γ b hb _ (directed_meas n ht)
  have ha := add_joint (μ := πN n) (ν := angular) (T := changePair 0 1) (W := W)
    (gas_change_meas _ _) (gas_rate_meas (0 : Idx n) 1 γ hb).ennreal_ofReal
    (directed t) (directed_meas n ht) (fun v w => diss (trial t w) (trial t v))
    (fun v w => directed_ge v w ht)
  conv_rhs => lhs; rhs; rw [he]
  exact ENNReal.div_le_div_right ha _

theorem directed_bound (v : Gas n) (ht : 0 < t) (u : V) (hu : ‖u‖ = 1) :
    directed t v (changePair 0 1 v u) ≤
      ENNReal.ofReal (6 * t * (available t v * trial t v)) := by
  unfold directed
  apply ENNReal.ofReal_le_ofReal
  have h := mul_le_mul_of_nonneg_left (cluster_log_loss v u hu ht) ((trial_box n ht.le).bound v).1
  linarith only [h]

end KacRelaxation.Cluster
