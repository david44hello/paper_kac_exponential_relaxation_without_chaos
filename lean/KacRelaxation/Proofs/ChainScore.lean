-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.MarginalBox
public import KacRelaxation.Proofs.ChainBox

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation.Sphere

variable {n k : ℕ} {A : Finset (Idx n)} {r : Frame A k} {ν : Measure (Data A)}
  {L B : ℝ} {f : Field n}

theorem chain_upper (hc : ChainRule) {u : Data A → ℝ} (hu : Boxed u B)
    (hi : Integrable u volume) (hm : (∫ a, u a) ≤ 1)
    (hs : ∀ a ∉ cube (√(Count n)), u a = 0) :
    ∃ p, Factor A p ∧ ∀ᵐ a ∂volume, ∀ v : Walk n, readout A v = a → 0 < u a →
      log (u a) ≤ 1 + total A p v := by
  obtain ⟨w,hw,hwi,hwpos,hwzero,hwm,hwu⟩ := add_floor hu hi hm hs
  obtain ⟨q,hq,hn,hb,hi',hprod⟩ :=
    hc (↥A) _ (by unfold Count; positivity) w hw hwi hwpos hwzero
  refine ⟨liftQ A q, lift_factor q hq hn hb hi', ?_⟩
  filter_upwards [hprod] with a ha
  intro v hv hp
  rw [lift_score, hv, Real.log_le_iff_le_exp hp, Real.exp_add, Real.exp_sum]
  refine (hwu a).trans ?_
  rw [ha]
  have hex (i : ↥A) : exp (log (max 1 (q i a))) = max 1 (q i a) :=
    exp_log (zero_lt_one.trans_le (le_max_left ..))
  simp only [hex]
  exact mul_le_mul (hwm.trans (by linarith [Real.add_one_le_exp 1]))
    (Finset.prod_le_prod₀ (fun i _ => hn i a) (fun i _ => le_max_right ..))
    (Finset.prod_nonneg fun i _ => hn i a) (exp_pos _).le

end KacRelaxation.Sphere
