-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.PeelResidual

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation.Peel

open Sphere (Boxed)
variable {n : ℕ} {B K L γ : ℝ} {f : Gas n → ℝ} {v : Gas n} {A : Finset (Idx n)}

variable {k : ℕ} {r : Frame A k}
variable {ν : Measure (Data A)}
variable {C : ℝ} {p : Idx n → Gas n → ℝ}

lemma gap_meas (hf : Boxed f B) : Measurable (gap f) := by
  let _ := gas_probability 1
  have hm : Measurable (average f) :=
    ((hf.meas.comp (redraw_meas n)).stronglyMeasurable.integral_prod_right' (ν:=πN 1)).measurable
  have he : Measurable (average (fun x => f x * log (f x))) :=
    (((hf.meas.mul hf.meas.log).comp (redraw_meas n)).stronglyMeasurable.integral_prod_right'
      (ν:=πN 1)).measurable
  exact he.sub (hm.mul hm.log)

lemma Polar.estimate (h : Polar r ν) (ht : TripleLaw)
    (hC : 1 ≤ C) (hw : Homogeneous C) (hn : 2 ≤ n) (hk : 2 ≤ k)
    (hf : Boxed f B) (hs : invariant f) (ha : eligible A) (hA : 16 * A.card ≤ n+2)
    (hγ : 0 ≤ γ) (hg : γ ≤ 1) (hL : 48 ≤ L) (hp : Factor A p)
    (hu : ∀ᵐ a ∂ν, ∀ v : Gas n, readout A v = a → 0 < avg r (piece L A f) a →
        log (avg r (piece L A f) a) ≤ 5 * observed a + total A p v) :
    H (πN n) (piece L A f) ≤
      16*C * loadCost L f A + scoreCost L f A p +
      16*C * Count n * L^(1-γ/2) * slow γ L f A := by
  let _ := gas_probability n
  let g := piece L A f
  have hb : Boxed g B := piece_box hf L A
  obtain ⟨M,hb'⟩ := hp.total_box
  obtain ⟨hi₁,h₁⟩ := h.formula (fun x => g x * log (g x))
    (hb.meas.mul hb.meas.log) hb.entropy
  obtain ⟨hi₂,h₂⟩ := h.formula (fun x => load A x * g x)
    ((load_meas A).mul hb.meas) (load_piece_int hf L A)
  obtain ⟨hi₃,h₃⟩ := h.formula (fun x => total A p x * g x)
    (hb'.product hb).meas (hb'.product hb).integrable
  have hm : Measurable (weight γ (n:=n)) := by unfold weight tripleEnergy; fun_prop
  obtain ⟨hi₄,h₄⟩ := h.formula (fun x => weight γ x * gap g x)
    (hm.mul (gap_meas hb)) (weighted_gap_int ht hn hγ hb)
  have hle := integral_mono_ae hi₁
    (((hi₂.const_mul (16*C)).add hi₃).add
      (hi₄.const_mul (16*C * Count n * L^(1-γ/2))))
    (hu.mono fun a hh => r.estimate ht hC hw hn hk hf hs ha hA hγ hg hL hp a hh)
  rw [integral_add' ((hi₂.const_mul _).add hi₃) (hi₄.const_mul _),
    integral_add' (hi₂.const_mul _) hi₃,integral_const_mul,integral_const_mul,
    ← h₁,← h₂,← h₃,← h₄] at hle
  rw [H,loadCost,scoreCost,slow,ite_eq_left ha]
  exact hle

lemma zero_factor (A : Finset (Idx n)) : Factor A (fun _ _ => 0) :=
  ⟨fun _ => measurable_const,fun _ _ => le_rfl,⟨0,fun _ _ => le_rfl⟩,fun _ _ _ _ => rfl,
    fun _ _ _ => ⟨integrable_zero _ _ _,by simp⟩⟩

lemma score_cost_nonneg (hp : Factor A p) (hf : Boxed f B) (L : ℝ) : 0 ≤ scoreCost L f A p := by
  obtain ⟨_,ht⟩ := hp.total_box
  exact integral_nonneg fun v => mul_nonneg (ht.bound v).1 ((piece_box hf L A).bound v).1

theorem marginal_control (hl : VelocityLaw) (ht : TripleLaw)
    (hq : ∀ n, 2 ≤ n → Triples.Projection n) (hc : ChainRule) (hr : ProjectionLaw)
    (hC : 1 ≤ C) (hw : Homogeneous C) (hγ : 0 ≤ γ) (hg : γ ≤ 1) :
    MarginalControl γ (16*C) := by
  intro n hn g B L hL hf hd hs
  have hone (A : Finset (Idx n)) : ∃ p, Factor A p ∧
      (if eligible A then budget L g A else 0) ≤ 16*C * loadCost L g A +
        scoreCost L g A p + 16*C * Count n * L^(1-γ/2) * slow γ L g A := by
    have hpos {p : Idx n → Gas n → ℝ} (hp : Factor A p) : 0 ≤ 16*C * loadCost L g A +
        scoreCost L g A p + 16*C * Count n * L^(1-γ/2) * slow γ L g A := by
      have h1 := load_cost_nonneg hf L A
      have h2 := score_cost_nonneg hp hf L
      have h3 := slow_nonneg hf γ L A
      have h4 : 0 ≤ L^(1-γ/2) := rpow_nonneg (by linarith) _
      have h5 : 0 ≤ Count n := by unfold Count; positivity
      have h6 : 0 ≤ C := by linarith
      positivity
    by_cases h : eligible A ∧ 16 * A.card ≤ n+2
    · obtain ⟨k,hk,⟨r⟩⟩ := make_frame hn h.1 h.2
      obtain ⟨ν,hν⟩ := hr hk r
      obtain ⟨p,hp,hu⟩ := projected_score hc hν hf hd h.2 hL
      refine ⟨p,hp,?_⟩
      rw [ite_eq_left h.1,budget]
      exact max_le (hpos hp)
        (hν.estimate ht hC hw hn hk hf hs h.1 h.2 hγ hg hL hp hu)
    refine ⟨_,zero_factor A,le_trans (le_of_eq ?_) (hpos (zero_factor A))⟩
    by_cases he : eligible A
    · rw [ite_eq_left he,budget_large hL fun hh => h ⟨he,hh⟩]
    exact ite_eq_right he
  choose p hp hu using hone
  exact ⟨fun A => scoreCost L g A (p A),hu,
    fast_sum hl ht (hq n hn) hn hp hf hd (fun e => ae_of_all _ (hs e)) hγ hL⟩

/-- The linear bound for the gas, from the weighted triple estimate and classical
formulas for the uniform surface measure. -/
theorem gas_linear (hl : VelocityLaw) (ht : TripleLaw)
    (hq : ∀ n, 2 ≤ n → Triples.Projection n) (hc : ChainRule) (hr : ProjectionLaw)
    (hw : WeightedTriples) (hγ : 0 ≤ γ) (hg : γ ≤ 1) : GasLinear γ := by
  obtain ⟨C,hC,hh⟩ := homogeneous ht hq hw
  exact linear_of_marginal ht hq hγ hg (by linarith : 1 ≤ 16*C)
    (marginal_control hl ht hq hc hr hC hh hγ hg)

end KacRelaxation.Peel
