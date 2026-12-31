-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.ClusterPair

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation.Cluster

open Sphere
variable {n : ℕ} {t : ℝ}

theorem missing_int (ht : 0 < t) (i : Idx n) :
    Integrable (fun v => missing t v i * trial t v) (πN n) := by
  let _ := gas_probability n
  exact ((missing_box t i).product (trial_box n ht.le)).integrable

theorem missing_same (i j : Idx n) (ht : 0 < t) :
    (∫ v, missing t v i * trial t v ∂πN n) = ∫ v, missing t v j * trial t v ∂πN n := by
  let p := Equiv.swap j i
  have hp := gas_permute p
  have he := integral_map (μ := πN n) hp.measurable.aemeasurable
    ((missing_box t j).product (trial_box n ht.le)).meas.aestronglyMeasurable
  rw [hp.map_eq] at he
  refine Eq.trans ?_ he.symm
  apply integral_congr_ae
  filter_upwards [trial_symm n t p] with x hx
  rw [hx]
  simp only [missing, Function.comp_apply, p, Equiv.swap_apply_left]

theorem missing_mean (ht : 0 < t) (i : Idx n) :
    Count n * (∫ v, missing t v i * trial t v ∂πN n) = Count n - scoreMean n t := by
  let _ := gas_probability n
  have hl : Boxed (level (n := n) t) (Count n) := ⟨level_meas n t, level_bound t⟩
  have hf := trial_box n ht.le
  calc
    _ = ∑ j : Idx n, ∫ v, missing t v j * trial t v ∂πN n := by
      simp only [fun j => missing_same j i ht, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Count]
    _ = ∫ v, Count n * trial t v - level t v * trial t v ∂πN n := by
      rw [← integral_finsetSum _ (fun j _ => missing_int ht j)]
      simp only [← Finset.sum_mul, missing, Finset.sum_sub_distrib, Finset.sum_const,
        nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, Count, mul_one, level, sub_mul]
    _ = _ := by
      rw [integral_sub (hf.integrable.const_mul _) (hl.product hf).integrable, integral_const_mul,
        (trial_density n ht.le).mass, mul_one, scoreMean]

theorem available_mean (hn : 1 ≤ n) (ht : 0 < t) (hp : Partition n t) :
    (∫ v, available t v * trial t v ∂πN n) ≤ 6 / Count n := by
  have hs := (cluster_estimates hn ht hp).1
  simp only [available, add_mul]
  rw [integral_add (missing_int ht _) (missing_int ht _),
    le_div_iff₀ (by unfold Count; positivity : 0 < Count n)]
  linarith only [hs, missing_mean ht (0 : Idx n), missing_mean ht (1 : Idx n)]

end KacRelaxation.Cluster
