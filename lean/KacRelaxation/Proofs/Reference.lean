-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.ChainScore

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation.Sphere

variable {n k : ℕ} {A : Finset (Idx n)} {r : Frame A k} {ν : Measure (Data A)}
  {L B : ℝ} {f : Field n}

theorem avg_support (hL : 8 ≤ L) (a : Data A) (ha : 0 < avg r (piece L A f) a) :
    8 * (A.card : ℝ) ≤ observed a ∧ observed a ≤ Count n / 2 := by
  have he : ∃ y, fill r a y ∈ selected L A := by
    by_contra! h
    have hz (y) : piece L A f (fill r a y) = 0 := Set.indicator_of_notMem (h y) _
    simp only [avg, hz, integral_zero, lt_self_iff_false] at ha
  obtain ⟨y,hy⟩ := he
  have hc := fast_count L (fill r a y)
  rw [hy.1, r.load_fill] at hc
  exact ⟨(le_trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg _)) hc),
    (r.load_fill a y).symm.trans_le hy.2⟩

theorem avg_empty (hp : Polar r ν) (hf : Boxed f B) (hd : Density (σ n) f)
    (hA : A = ∅) (a : Data A) (L : ℝ) : avg r (piece L A f) a ≤ 1 := by
  let _ := hp.probability
  let _ := walk_probability n
  have hb := hf.mask L A
  have hh := (hp.formula _ hb.meas hb.integrable).2
  have he : (∫ b, avg r (piece L A f) b ∂ν) = avg r (piece L A f) a := by
    have hc (b : Data A) : b = a := by
      funext i
      exact False.elim ((Finset.nonempty_iff_ne_empty.mp ⟨i.val,i.property⟩) hA)
    have hconst : avg r (piece L A f) = fun _ => avg r (piece L A f) a :=
      funext fun b => congrArg _ (hc b)
    conv_lhs => rw [hconst]
    simp
  rw [← he, ← hh, ← hd.mass]
  apply integral_mono hb.integrable hf.integrable
  intro x
  by_cases hx : x ∈ selected L A
  · rw [piece, Set.indicator_of_mem hx]
  · rw [piece, Set.indicator_of_notMem hx]
    exact (hf.bound x).1

theorem projected_score (hc : ChainRule) (hg : GammaEstimate) (hp : Polar r ν)
    (hf : Boxed f B) (hd : Density (σ n) f) (hA : 8 * A.card ≤ n+2) (hL : 8 ≤ L) :
    ∃ p, Factor A p ∧ ∀ᵐ a ∂ν, ∀ v : Walk n, readout A v = a →
      0 < avg r (piece L A f) a →
        log (avg r (piece L A f) a) ≤ 3 * observed a + total A p v := by
  obtain ⟨⟨C,hb⟩,hi,hm,hs⟩ := hp.project hf hd L
  obtain ⟨p,hp',hu⟩ := chain_upper hc hb hi hm hs
  refine ⟨p,hp',?_⟩
  filter_upwards [hu.filter_mono hp.absolute.ae_le] with a ha
  intro v hv hpos
  by_cases hz : A = ∅
  · obtain ⟨_, ht⟩ := hp'.total_box
    exact (Real.log_nonpos hpos.le (avg_empty hp hf hd hz a L)).trans
      (add_nonneg (mul_nonneg (by norm_num) (observed_nonneg a)) (ht.bound v).1)
  have hc' : (1:ℝ) ≤ A.card := by
    exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hz)
  have hN : 8 * (A.card : ℝ) ≤ Count n := by unfold Count; exact_mod_cast hA
  obtain ⟨he,he'⟩ := avg_support hL a hpos
  have hr := hg hc' hN he he'
  have hlt : observed a < Count n := by linarith
  have hrf : 0 < reference a := by rw [reference, if_pos hlt]; positivity
  have hs' := ha v hv (mul_pos hrf hpos)
  change log (reference a * avg r (piece L A f) a) ≤ 1 + total A p v at hs'
  rw [Real.log_mul hrf.ne' hpos.ne', reference, if_pos hlt, Real.log_exp] at hs'
  linarith

end KacRelaxation.Sphere
