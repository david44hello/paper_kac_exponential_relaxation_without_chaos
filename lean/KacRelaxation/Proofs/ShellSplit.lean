-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
noncomputable section
open Real Set MeasureTheory
open scoped ENNReal

namespace KacRelaxation.Fast

private lemma split_estimate (N : ℕ) (hN : 2 ≤ N) (δ : ℝ)
    (h0 : 0 < δ) (h1 : δ ≤ 1) (a b : ℝ) (ha₀ : 0 ≤ a)
    (ha : a < δ / √N) (hb : |b - 3 * (N : ℝ)| < δ / 2) :
    √(N : ℝ) * a < δ ∧ |a ^ 2 + b - 3 * (N : ℝ)| < δ := by
  have hn : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hn₀ : (0 : ℝ) < N := by linarith
  have hs : 0 < √(N : ℝ) := Real.sqrt_pos.mpr hn₀
  have hm : √(N : ℝ) * a < δ := by
    rw [mul_comm]
    exact (lt_div_iff₀ hs).mp ha
  have hsq : (N : ℝ) * a ^ 2 < δ ^ 2 := by
    have h := pow_lt_pow_left₀ hm (mul_nonneg hs.le ha₀) (by decide : (2 : ℕ) ≠ 0)
    rwa [mul_pow, Real.sq_sqrt hn₀.le] at h
  have ha₂ : a ^ 2 < δ / 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hn (sq_nonneg a),
      mul_nonneg h0.le (sub_nonneg.mpr h1)]
  obtain ⟨hl, hu⟩ := abs_lt.mp hb
  exact ⟨hm, abs_lt.mpr ⟨by nlinarith [sq_nonneg a], by linarith⟩⟩

private lemma split_diagonal (N : ℕ) (hN : 2 ≤ N) :
    ∃ L : EuclideanSpace ℝ (Fin 3) →ₗᵢ[ℝ]
        PiLp 2 (fun _ : Fin N => EuclideanSpace ℝ (Fin 3)),
      ∀ p i, L p i = (√(N : ℝ))⁻¹ • p := by
  let V := EuclideanSpace ℝ (Fin 3)
  let E := PiLp 2 (fun _ : Fin N => V)
  have hn : (0 : ℝ) < N := by
    exact_mod_cast (show 0 < N by omega)
  let d : V →ₗ[ℝ] E :=
    (WithLp.linearEquiv 2 ℝ (Fin N → V)).symm.toLinearMap.comp
      (LinearMap.pi (fun _ : Fin N =>
        (√(N : ℝ))⁻¹ • (LinearMap.id : V →ₗ[ℝ] V)))
  have hd (p : V) : ‖d p‖ ^ 2 = ‖p‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    change (∑ _i : Fin N, ‖(√(N : ℝ))⁻¹ • p‖ ^ 2) = _
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow, Real.sq_sqrt hn.le,
      ← mul_assoc, mul_inv_cancel₀ hn.ne', one_mul]
  have hd' (p : V) : ‖d p‖ = ‖p‖ := by
    simpa only [Real.sqrt_sq (norm_nonneg _)] using congrArg Real.sqrt (hd p)
  let L : V →ₗᵢ[ℝ] E := { toLinearMap := d, norm_map' := hd' }
  exact ⟨L, fun _ _ => rfl⟩

private lemma split_finrank (N : ℕ) :
    Module.finrank ℝ (PiLp 2 (fun _ : Fin N => EuclideanSpace ℝ (Fin 3))) =
      3 * N := by
  calc
    _ = Module.finrank ℝ (Fin N → EuclideanSpace ℝ (Fin 3)) :=
      (WithLp.linearEquiv 2 ℝ (Fin N → EuclideanSpace ℝ (Fin 3))).finrank_eq
    _ = 3 * N := by
      simp [Module.finrank_pi_fintype, finrank_euclideanSpace, Nat.mul_comm]

private lemma split_uncurry (N : ℕ) :
    MeasurePreserving (fun (x : Fin N → Fin 3 → ℝ) (p : Σ _ : Fin N, Fin 3) => x p.1 p.2) volume volume := by
  have hm : Measurable (fun (x : Fin N → Fin 3 → ℝ) (p : Σ _ : Fin N, Fin 3) => x p.1 p.2) :=
    Measurable.of_eval fun p => (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)
  refine ⟨hm,?_⟩
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have he : (fun (x : Fin N → Fin 3 → ℝ) (p : Σ _ : Fin N, Fin 3) => x p.1 p.2) ⁻¹' (Set.univ.pi s) =
      Set.univ.pi fun i => Set.univ.pi fun j => s ⟨i,j⟩ := by
    ext x
    simp only [Set.mem_preimage,Set.mem_univ_pi,Sigma.forall]
  rw [he,volume_pi_pi]
  simp_rw [volume_pi_pi]
  rw [Fintype.prod_sigma]

/-- The euclidean norm of a family of vectors and the maximum norm belong to the same volume. -/
theorem split_toLp (N : ℕ) :
    MeasurePreserving (fun x : Fin N → EuclideanSpace ℝ (Fin 3) =>
      (WithLp.toLp 2 x : PiLp 2 fun _ : Fin N => EuclideanSpace ℝ (Fin 3))) volume volume := by
  have h1 := volume_preserving_pi (fun _ : Fin N => PiLp.volume_preserving_ofLp (Fin 3))
  have h2 := PiLp.volume_preserving_toLp (Σ _ : Fin N, Fin 3)
  have h3 := (LinearIsometryEquiv.piLpCurry ℝ 2 (fun (_ : Fin N) (_ : Fin 3) => ℝ)).measurePreserving
  exact h3.comp (h2.comp ((split_uncurry N).comp h1))

private lemma split_ofLp (N : ℕ) :
    MeasurePreserving (fun x : PiLp 2 (fun _ : Fin N => EuclideanSpace ℝ (Fin 3)) =>
      (WithLp.ofLp x : Fin N → EuclideanSpace ℝ (Fin 3))) volume volume :=
  MeasurePreserving.symm (MeasurableEquiv.toLp 2 (Fin N → EuclideanSpace ℝ (Fin 3))) (split_toLp N)

private lemma split_volume_transport (N : ℕ)
    (e : WithLp 2 (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin (3*N-3)))
      ≃ₗᵢ[ℝ] PiLp 2 (fun _ : Fin N => EuclideanSpace ℝ (Fin 3))) :
    MeasurePreserving
      (fun u : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin (3*N-3)) =>
        fun i : Fin N => e (WithLp.toLp 2 u) i)
      volume volume :=
  (split_ofLp N).comp (e.measurePreserving.comp (WithLp.volume_preserving_toLp _ _))

/-- Orthogonal coordinates for N vectors: the normalized sum, and a linear part with sum zero. -/
theorem split_map (N : ℕ) (hN : 2 ≤ N) :
    ∃ (f : (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin (3*N-3))) →
        (Fin N → EuclideanSpace ℝ (Fin 3)))
      (t : EuclideanSpace ℝ (Fin (3*N-3)) →ₗ[ℝ] (Fin N → EuclideanSpace ℝ (Fin 3))),
      MeasurePreserving f volume volume ∧
      (∀ u, (∑ i, f u i) = √(N : ℝ) • u.1 ∧
        (∑ i, ‖f u i‖ ^ 2) = ‖u.1‖ ^ 2 + ‖u.2‖ ^ 2) ∧
      (∀ u i, f u i = (√(N : ℝ))⁻¹ • u.1 + t u.2 i) ∧ (∀ y, ∑ i, t y i = 0) ∧
      ∀ y, ∑ i, ‖t y i‖ ^ 2 = ‖y‖ ^ 2 := by
  let V := EuclideanSpace ℝ (Fin 3)
  let F := EuclideanSpace ℝ (Fin (3*N-3))
  let E := PiLp 2 (fun _ : Fin N => V)
  have hn : (0 : ℝ) < N := by
    exact_mod_cast (show 0 < N by omega)
  have hs : 0 < √(N : ℝ) := Real.sqrt_pos.mpr hn
  obtain ⟨L, hL⟩ := split_diagonal N hN
  let K := (LinearMap.range L.toLinearMap).orthogonal
  have hE : Module.finrank ℝ E = 3 * N := split_finrank N
  have hR : Module.finrank ℝ (LinearMap.range L.toLinearMap) = 3 := by
    rw [← (LinearEquiv.ofInjective L.toLinearMap L.injective).finrank_eq]
    simp [finrank_euclideanSpace]
  have hK : Module.finrank ℝ K = 3 * N - 3 := by
    have h := (LinearMap.range L.toLinearMap).finrank_add_finrank_orthogonal
    change Module.finrank ℝ (LinearMap.range L.toLinearMap) +
      Module.finrank ℝ K = Module.finrank ℝ E at h
    rw [hR, hE] at h
    omega
  let T : F ≃ₗᵢ[ℝ] K :=
    ((stdOrthonormalBasis ℝ K).reindex (finCongr hK)).repr.symm
  have horth (p : V) (y : F) : inner ℝ (L p) (T y : E) = 0 := by
    exact (T y).property (L p) ⟨p, rfl⟩
  have hzero (y : F) : (∑ i, (T y : E) i) = 0 := by
    let s : V := ∑ i, (T y : E) i
    have hz := horth (√(N : ℝ) • s) y
    rw [PiLp.inner_apply] at hz
    simp only [hL, inv_smul_smul₀ hs.ne'] at hz
    rw [← inner_sum] at hz
    change inner ℝ s s = 0 at hz
    rw [real_inner_self_eq_norm_sq] at hz
    change s = 0
    exact norm_eq_zero.mp (by nlinarith)
  have hcoef : (N : ℝ) * (√(N : ℝ))⁻¹ = √(N : ℝ) := by
    rw [← div_eq_mul_inv, div_eq_iff hs.ne', ← sq, Real.sq_sqrt hn.le]
  have hsum (p : V) (y : F) :
      (∑ i, (L p + (T y : E)) i) = √(N : ℝ) • p := by
    change (∑ i, (L p i + (T y : E) i)) = _
    rw [Finset.sum_add_distrib, hzero y, add_zero]
    simp only [hL, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, hcoef]
  let l : WithLp 2 (V × F) →ₗ[ℝ] E :=
    (L.toLinearMap.coprod (K.subtype.comp T.toLinearEquiv.toLinearMap)).comp
      (WithLp.linearEquiv 2 ℝ (V × F)).toLinearMap
  have hl (u : WithLp 2 (V × F)) :
      l u = L u.ofLp.1 + (T u.ofLp.2 : E) := rfl
  have hl₂ (u : WithLp 2 (V × F)) :
      ‖l u‖ ^ 2 = ‖u.ofLp.1‖ ^ 2 + ‖u.ofLp.2‖ ^ 2 := by
    have ho := horth u.ofLp.1 u.ofLp.2
    have ho' : inner ℝ (T u.ofLp.2 : E) (L u.ofLp.1) = 0 := by
      rw [real_inner_comm, ho]
    rw [hl, ← real_inner_self_eq_norm_sq, inner_add_left,
      inner_add_right, inner_add_right, ho, ho', add_zero, zero_add,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, L.norm_map]
    change ‖u.ofLp.1‖ ^ 2 + ‖T u.ofLp.2‖ ^ 2 = _
    rw [T.norm_map]
  have hl_norm (u : WithLp 2 (V × F)) : ‖l u‖ = ‖u‖ := by
    have h : ‖l u‖ ^ 2 = ‖u‖ ^ 2 := by
      rw [hl₂]
      simp only [← real_inner_self_eq_norm_sq] <;> rfl
    simpa only [Real.sqrt_sq (norm_nonneg _)] using congrArg Real.sqrt h
  have hi : Function.Injective l := by
    let j : WithLp 2 (V × F) →ₗᵢ[ℝ] E :=
      { toLinearMap := l, norm_map' := hl_norm }
    exact j.injective
  have hdim : Module.finrank ℝ (WithLp 2 (V × F)) = Module.finrank ℝ E := by
    rw [(WithLp.linearEquiv 2 ℝ (V × F)).finrank_eq, Module.finrank_prod, hE]
    simp only [V, F, finrank_euclideanSpace, Fintype.card_fin]
    omega
  have hsurj : Function.Surjective l := by
    rw [← LinearMap.range_eq_top]
    apply Submodule.eq_top_of_finrank_eq
    exact (LinearEquiv.ofInjective l hi).finrank_eq.symm.trans hdim
  let e : WithLp 2 (V × F) ≃ₗᵢ[ℝ] E :=
    { LinearEquiv.ofBijective l ⟨hi, hsurj⟩ with
      norm_map' := hl_norm }
  let t : F →ₗ[ℝ] (Fin N → V) := (WithLp.linearEquiv 2 ℝ (Fin N → V)).toLinearMap.comp
    (K.subtype.comp T.toLinearEquiv.toLinearMap)
  refine ⟨fun u i => e (WithLp.toLp 2 u) i, t, split_volume_transport N e, ?_, ?_, fun y => hzero y, ?_⟩
  rotate_left
  · intro u i
    change (L u.1 + (T u.2 : E)) i = _
    rw [← hL]
    rfl
  · intro y
    have h1 : ‖(T y : E)‖ = ‖y‖ := T.norm_map y
    rw [← h1, PiLp.norm_sq_eq_of_L2]
    rfl
  intro u
  constructor
  · exact hsum u.1 u.2
  · have h := hl₂ (WithLp.toLp 2 u)
    rw [PiLp.norm_sq_eq_of_L2] at h
    exact h

/-- Rotate so that the first block is the normalized sum of the vectors. -/
theorem split_volume (N : ℕ) (hN : 2 ≤ N) (δ : ℝ) (h0 : 0 < δ) (h1 : δ ≤ 1) :
    volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) (δ/√N)) *
      volume {y : EuclideanSpace ℝ (Fin (3*N-3)) | |‖y‖^2-3*N| < δ/2} ≤
    volume {x : Fin N → EuclideanSpace ℝ (Fin 3) | ‖∑ i, x i‖ < δ ∧ |∑ i, ‖x i‖^2-3*N| < δ} := by
  obtain ⟨f, _, hmp, hf, _⟩ := split_map N hN
  let A := Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) (δ / √N)
  let B := {y : EuclideanSpace ℝ (Fin (3*N-3)) | |‖y‖ ^ 2 - 3*N| < δ/2}
  let C := {x : Fin N → EuclideanSpace ℝ (Fin 3) |
    ‖∑ i, x i‖ < δ ∧ |∑ i, ‖x i‖ ^ 2 - 3*N| < δ}
  have hC : MeasurableSet C := by
    unfold C
    rw [Set.ofPred_and]
    apply MeasurableSet.inter
    · apply IsOpen.measurableSet
      apply isOpen_lt <;> fun_prop
    · apply IsOpen.measurableSet
      apply isOpen_lt <;> fun_prop
  have hsub : A ×ˢ B ⊆ f ⁻¹' C := by
    intro u hu
    have hp : ‖u.1‖ < δ / √N := by
      simpa only [A, Metric.mem_ball, dist_zero_right] using hu.1
    have hy : |‖u.2‖ ^ 2 - 3*N| < δ/2 := hu.2
    change ‖∑ i, f u i‖ < δ ∧ |∑ i, ‖f u i‖ ^ 2 - 3*N| < δ
    rw [(hf u).1, (hf u).2, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    exact split_estimate N hN δ h0 h1 ‖u.1‖ (‖u.2‖ ^ 2)
      (norm_nonneg _) hp hy
  calc
    _ = volume (A ×ˢ B) := by
      rw [Measure.volume_eq_prod, Measure.prod_prod]
    _ ≤ volume (f ⁻¹' C) := measure_mono hsub
    _ = _ := hmp.measure_preimage hC.nullMeasurableSet

end KacRelaxation.Fast
