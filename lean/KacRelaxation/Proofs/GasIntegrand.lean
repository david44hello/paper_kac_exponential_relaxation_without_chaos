-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.GasSlope
public import KacRelaxation.Proofs.L1Subseq

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation

private lemma measurable_diss_comp {α : Type*} [MeasurableSpace α]
    {a b : α → ℝ} (ha : Measurable a) (hb : Measurable b) :
    Measurable (fun z => diss (a z) (b z)) := by
  have hz : Measurable (fun _ : α => (0 : ℝ)) := measurable_const
  unfold diss
  apply Measurable.ite
  · exact measurableSet_eq_fun ha hb
  · exact measurable_const
  · apply Measurable.ite
    · exact (measurableSet_eq_fun ha hz).union (measurableSet_eq_fun hb hz)
    · exact measurable_const
    · exact ((ha.sub hb).mul (ha.log.sub hb.log)).ennreal_ofReal

private lemma measurable_smoothD_comp {α : Type*} [MeasurableSpace α]
    {a b : α → ℝ} (ha : Measurable a) (hb : Measurable b) (ε : ℝ) :
    Measurable (fun z => ENNReal.ofReal (smoothD ε (a z) (b z))) := by
  have he : Measurable (fun _ : α => ε) := measurable_const
  exact ((ha.sub hb).mul ((ha.add he).log.sub (hb.add he).log)).ennreal_ofReal

variable {n : ℕ} {b : Kernel} {f : Gas n → ℝ}

def collisionTerm (γ : ℝ) (b : Kernel) (f : Gas n → ℝ) (D : ℝ → ℝ → ℝ≥0∞)
    (p : Gas n × V) :=
  ENNReal.ofReal (rate γ b (p.1 0) (p.1 1) p.2) *
    D (f (changePair 0 1 p.1 p.2)) (f p.1)

def regular (ε x y : ℝ) := ENNReal.ofReal (smoothD ε x y)

theorem term_meas (γ : ℝ) (hb : Angular b) (hf : Measurable f) (ε : ℝ) :
    Measurable (collisionTerm γ b f (regular ε)) :=
  (gas_rate_meas 0 1 γ hb).ennreal_ofReal.mul
    (measurable_smoothD_comp (hf.comp (gas_change_meas 0 1)) (hf.comp measurable_fst) ε)

theorem gas_term (γ : ℝ) (hb : Angular b) (hf : Measurable f) :
    gasD γ b f =
      (∫⁻ p, collisionTerm γ b f diss p ∂(πN n).prod angular) / 4 := by
  let _ := angle_probability
  have hm : Measurable (collisionTerm γ b f diss) :=
    (gas_rate_meas 0 1 γ hb).ennreal_ofReal.mul
      (measurable_diss_comp (hf.comp (gas_change_meas 0 1)) (hf.comp measurable_fst))
  rw [lintegral_prod _ hm.aemeasurable]
  rfl

theorem smooth_term (γ : ℝ) (hb : Angular b) (hf : Measurable f) (ε : ℝ) :
    smoothGasD γ b ε f =
      (∫⁻ p, collisionTerm γ b f (regular ε) p ∂(πN n).prod angular) / 4 := by
  let _ := angle_probability
  have he (x y : ℝ) : smoothD ε x y = smoothD ε y x := by unfold smoothD; ring
  rw [lintegral_prod _ (term_meas γ hb hf ε).aemeasurable]
  simp only [smoothGasD, flow, collisionTerm, regular, he]

theorem rate_eventual {b : Kernel} (γ : ℝ) (v w u : V) :
    ∀ᶠ j : ℕ in atTop, rate γ (truncate b (j+1)) v w u = rate γ b v w u := by
  obtain ⟨m,hm⟩ := exists_nat_gt (b (InnerProductGeometry.angle (v-w) u))
  filter_upwards [eventually_ge_atTop m] with j hj
  unfold rate truncate
  rw [min_eq_left (hm.le.trans (Nat.cast_le.mpr (show m ≤ j+1 by omega)))]

end KacRelaxation
