-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.WalkEstimate
public import KacRelaxation.Proofs.WalkTotal
public import KacRelaxation.Proofs.WalkTestChange
public import KacRelaxation.Proofs.WalkCross
public import KacRelaxation.Proofs.WalkMax
public import KacRelaxation.Proofs.WalkStrict
public import KacRelaxation.Proofs.WalkAngular
public import KacRelaxation.Proofs.WalkTriangle
public import KacRelaxation.Proofs.WalkDrift
public import KacRelaxation.Proofs.WalkConsequences

@[expose] public section
noncomputable section
open Real Set MeasureTheory

namespace KacRelaxation

/-- One pair estimate suffices for the full range of exponents. -/
theorem walk_povzner {k : ℝ} (hk : 1 < k) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ x y, pairChange k x y ≤
      -c * ((x^2)^k + (y^2)^k) +
      C * ((x^2)^(k-1)*y^2 + (y^2)^(k-1)*x^2) := by
  let q := ∫ θ, pairSum k 1 0 θ ∂angleLaw
  obtain ⟨hq, hq'⟩ : 0 ≤ q ∧ q < 1 := loss_strict hk
  obtain ⟨C, hC, hcross⟩ := pow_cross hk
  refine ⟨1-q, C, sub_pos.mpr hq', hC, ?_⟩
  intro x y
  unfold pairChange
  rw [pair_average hk]
  let U := (x^2)^(k-1)*y^2 + (y^2)^(k-1)*x^2
  have hU : 0 ≤ U := by unfold U; positivity
  have hle := mul_le_mul_of_nonneg_left (hcross _ _ (sq_nonneg x) (sq_nonneg y)) hq
  have herr := mul_le_mul_of_nonneg_right hq'.le (mul_nonneg hC.le hU)
  dsimp only [U, q] at *
  linarith only [hle, herr]

theorem walk_generator_drift {k : ℝ} (hk : 1 < k) :
    ∃ c B : ℝ, 0 < c ∧ 0 < B ∧ ∀ (n : ℕ) (v : Walk n), energy v = Count n →
      walkGenerator (wtest k) v ≤ B - c * wtest k v := by
  obtain ⟨c, C, hc, hC, hp⟩ := walk_povzner hk
  obtain ⟨M, hM, ha⟩ := pow_absorb hk (show 0 < c/(4*C) by positivity)
  refine ⟨c, 4*C*M, hc, by positivity, ?_⟩
  intro n v hv
  exact shell_drift hC hp ha hv (wtest_change hk hv) sum_undirected sum_cross_pairs

/-- The master equation controls the empirical moment at every time.
Symmetry is used only to identify its two endpoint values. -/
theorem walk_moments {k : ℝ} (hk : 1 < k) : WalkMoments k := by
  obtain ⟨c, B, hc, hB, hdrift⟩ := walk_generator_drift hk
  refine ⟨max 1 (B/c), zero_lt_one.trans_le (le_max_left ..), ?_⟩
  intro n F hF t ht hs
  obtain ⟨hp, hb⟩ := wtest_bounded hk n
  have eqn := hF.1.2 (wtest k) hp hb
  let u (r : ℝ) := ∫ v, wtest k v * F r v ∂σ n
  let d (r : ℝ) := ∫ v, walkGenerator (wtest k) v * F r v ∂σ n
  have hd (r : ℝ) (hr : 0 ≤ r) : d r ≤ B - c * u r :=
    drift_integral (hF.1.1 r hr) hp hb
      ((walk_shell n).mono fun v hv => hdrift n v hv)
  have h := walk_maximum (u := u) (d := d) hc (fun r hr => (eqn r hr).1)
    (fun r hr => (eqn r hr).2) hd t ht
  have ht' : u t = moment (σ n) (F t) k := wtest_mean hk (hF.1.1 t ht) hs
  have h0 : u 0 = moment (σ n) (F 0) k := wtest_mean hk (hF.1.1 0 le_rfl) hF.2
  have hlo := moment_lower (hF.1.1 0 le_rfl) hF.2 (walk_permute (n := n))
    (walk_shell n) le_rfl hk
  rw [ht', h0] at h
  refine h.trans (max_le ?_ ?_)
  · exact le_mul_of_one_le_left (zero_le_one.trans hlo) (le_max_left ..)
  · exact (le_max_right ..).trans
      (le_mul_of_one_le_right (zero_le_one.trans (le_max_left ..)) hlo)

theorem walk_decay_of_linear {k : ℝ} (hk : 1 < k)
    (hl : WalkLinear) (he : WalkEntropyLaw) : WalkDecay k :=
  walk_decay hk hl he (walk_moments hk)

end KacRelaxation
