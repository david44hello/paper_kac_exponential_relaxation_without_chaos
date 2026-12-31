-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.Offer

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation.Sphere

variable {n : ℕ} {L B : ℝ} {p : Family n} {f : Field n} {v : Walk n}

theorem Factor.total_box {A : Finset (Idx n)} {q : Idx n → Field n} (hq : Factor A q) :
    ∃ M, Boxed (total A q) M := by
  obtain ⟨M,hM⟩ := hq.score_box
  refine ⟨∑ _i ∈ A, M, Finset.measurable_fun_sum _ fun i _ => (hM i).meas, fun v =>
    ⟨Finset.sum_nonneg fun i _ => ((hM i).bound v).1, ?_⟩⟩
  exact Finset.sum_le_sum fun i _ => ((hM i).bound v).2

theorem offer_sum (L : ℝ) (p : Family n) (v : Walk n) :
    (∑ i, ∑ j, offer L p i j v) = (warm L v).card * total (fast L v) (p (fast L v)) v := by
  have h (i : Idx n) : (∑ j, offer L p i j v) =
      if i ∈ fast L v then (warm L v).card * score (p (fast L v)) i v else 0 := by
    by_cases hi : L < v i ^ 2
    · simp only [offer, hi, true_and, mem_fast, if_true, ← Finset.sum_filter, warm,
        Finset.sum_const, nsmul_eq_mul]
    · simp [offer, hi]
  simp only [h, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
    total, Finset.mul_sum]

theorem warm_point (hp : ∀ A, Factor A (p A)) (hf : Boxed f B)
    (hL : 8 ≤ L) (hv : energy v = Count n) :
    (∑ A : Finset (Idx n), total A (p A) v * piece L A f v) ≤
      4 * L / Count n * ∑ i, ∑ j, offer L p i j v * f v := by
  have hn : 0 < Count n := by unfold Count; positivity
  have h0 : 0 ≤ f v := (hf.bound v).1
  obtain ⟨_, ht⟩ := (hp (fast L v)).total_box
  have ht0 := (ht.bound v).1
  simp only [← Finset.sum_mul, offer_sum]
  rw [Finset.sum_eq_single (fast L v)]
  · by_cases hg : good L v
    · have hmem : v ∈ selected L (fast L v) := ⟨rfl,hg⟩
      rw [piece, Set.indicator_of_mem hmem, ← mul_assoc, ← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ h0
      apply le_mul_of_one_le_left ht0
      rw [div_mul_eq_mul_div, le_div_iff₀ hn, one_mul]
      exact warm_count hL hv hg
    · have hmem : v ∉ selected L (fast L v) := fun h => hg h.2
      rw [piece, Set.indicator_of_notMem hmem, mul_zero]
      have hL0 : 0 < L := by linarith
      positivity
  · intro A _ ha
    have hx : v ∉ selected L A := fun h => ha h.1.symm
    rw [piece, Set.indicator_of_notMem hx, mul_zero]
  · simp

theorem offer_each (ha : Arcsine) (hp : ∀ A, Factor A (p A))
    (hf : Boxed f B) (hd : Density (σ n) f) (hs : Symmetric (σ n) f)
    (hb : 0 < B) (hL : 8 ≤ L) (hfin : walkD f ≠ ∞) (i j : Idx n) :
    (∫ v, offer L p i j v * f v ∂σ n) ≤ cost L f := by
  rcases lt_trichotomy i j with h|h|h
  · exact offer_mean ha hp (e := ⟨i, j, Finset.mem_Ioi.mpr h⟩)
      (Or.inl ⟨rfl,rfl⟩) hf hd hs hb hL hfin
  · subst j
    have hz (x : Walk n) : offer L p i i x = 0 := if_neg fun h => h.1.not_ge h.2.2
    simp only [hz, zero_mul, integral_zero]
    exact cost_nonneg hf hL
  · exact offer_mean ha hp (e := ⟨j, i, Finset.mem_Ioi.mpr h⟩)
      (Or.inr ⟨rfl,rfl⟩) hf hd hs hb hL hfin

theorem fast_sum (ha : Arcsine) (hp : ∀ A, Factor A (p A))
    (hf : Boxed f B) (hd : Density (σ n) f) (hs : Symmetric (σ n) f)
    (hb : 0 < B) (hL : 8 ≤ L) (hfin : walkD f ≠ ∞) :
    (∑ A : Finset (Idx n), ∫ v, total A (p A) v * piece L A f v ∂σ n) ≤
      4 * L * Count n * cost L f := by
  let _ := walk_probability n
  have hn : 0 < Count n := by unfold Count; positivity
  have hL0 : 0 < L := by linarith
  have ht (A) : Integrable (fun v => total A (p A) v * piece L A f v) (σ n) := by
    obtain ⟨_, ht⟩ := (hp A).total_box
    exact (ht.product (hf.mask L A)).integrable
  have ho (i j) : Integrable (fun v => offer L p i j v * f v) (σ n) := by
    obtain ⟨_, h⟩ := offer_box hp L i j
    exact (h.product hf).integrable
  have hi (i) : Integrable (fun v => ∑ j, offer L p i j v * f v) (σ n) :=
    integrable_finsetSum _ (fun j _ => ho i j)
  rw [← integral_finsetSum _ (fun A _ => ht A)]
  calc
    _ ≤ ∫ v, 4 * L / Count n * ∑ i, ∑ j, offer L p i j v * f v ∂σ n := by
      exact integral_mono_ae (integrable_finsetSum _ (fun A _ => ht A))
        ((integrable_finsetSum _ (fun i _ => hi i)).const_mul _)
        ((walk_shell n).mono fun _ hv => warm_point hp hf hL hv)
    _ ≤ 4 * L / Count n * ∑ _i : Idx n, ∑ _j : Idx n, cost L f := by
      rw [integral_const_mul, integral_finsetSum _ (fun i _ => hi i)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine Finset.sum_le_sum fun i _ => ?_
      rw [integral_finsetSum _ (fun j _ => ho i j)]
      exact Finset.sum_le_sum fun j _ => offer_each ha hp hf hd hs hb hL hfin i j
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      change 4 * L / Count n * (Count n * (Count n * cost L f)) = _
      field_simp

end KacRelaxation.Sphere
