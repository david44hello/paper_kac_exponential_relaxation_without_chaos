-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Steps

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace KacRelaxation

private lemma add_liminf_le_of_tendsto {a b c : ℕ → ℝ≥0∞} {x y : ℝ≥0∞}
    (ha : Tendsto a atTop (𝓝 x)) (hc : Tendsto c atTop (𝓝 y))
    (h : ∀ j, a j + b j ≤ c j) :
    x + liminf b atTop ≤ y := by
  let v : ℕ → ℝ≥0∞ := fun n => ⨅ k ≥ n, b k
  have hv : Monotone v := by
    intro m n hmn
    change (⨅ k ≥ m, b k) ≤ ⨅ k ≥ n, b k
    refine le_iInf fun k => le_iInf fun hnk => ?_
    exact iInf_le_of_le k (iInf_le _ (hmn.trans hnk))
  have hlim : Tendsto v atTop (𝓝 (liminf b atTop)) := by
    rw [liminf_eq_iSup_iInf_of_nat]
    exact tendsto_atTop_iSup hv
  apply le_of_tendsto_of_tendsto (ha.add hlim) hc
  refine Eventually.of_forall fun n => ?_
  have hvn : v n ≤ b n := by
    change (⨅ k ≥ n, b k) ≤ b n
    exact iInf_le_of_le n (iInf_le _ (le_refl n))
  exact le_trans (add_le_add le_rfl hvn) (h n)

theorem diss_of_limit {u : ℝ → ℝ} {D : ℝ → ℝ≥0∞} {U : ℕ → ℝ → ℝ}
    {d : ℕ → ℝ → ℝ≥0∞} (h : ∀ j, Dissipates (U j) (d j))
    (hu : ∀ t, 0 ≤ t → Tendsto (fun j => U j t) atTop (𝓝 (u t)))
    (hd : ∀ t, 0 ≤ t → D t ≤ liminf (fun j => d j t) atTop)
    (hm : ∀ j, AEMeasurable (d j) (volume.restrict (Ici 0))) :
    Dissipates u D := by
  intro s t hs hst
  have hsub : Icc s t ⊆ Ici (0 : ℝ) := fun _ hr => hs.trans hr.1
  have hm' : ∀ j, AEMeasurable (d j) (volume.restrict (Icc s t)) := by
    intro j
    exact (hm j).mono_measure (Measure.restrict_mono hsub le_rfl)
  let B : ℕ → ℝ≥0∞ := fun j => ∫⁻ r in Icc s t, d j r
  have hD : (∫⁻ r in Icc s t, D r) ≤ liminf B atTop := by
    calc
      _ ≤ ∫⁻ r in Icc s t, liminf (fun j => d j r) atTop := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
        exact hd r (hsub hr)
      _ ≤ liminf B atTop := by
        apply lintegral_liminf_le'
        exact hm'
  have ht' : Tendsto (fun j => ENNReal.ofReal (U j t)) atTop
      (𝓝 (ENNReal.ofReal (u t))) :=
    (ENNReal.continuous_ofReal.tendsto _).comp (hu t (hs.trans hst))
  have hs' : Tendsto (fun j => ENNReal.ofReal (U j s)) atTop
      (𝓝 (ENNReal.ofReal (u s))) :=
    (ENNReal.continuous_ofReal.tendsto _).comp (hu s hs)
  calc
    _ ≤ ENNReal.ofReal (u t) + liminf B atTop := add_le_add le_rfl hD
    _ ≤ ENNReal.ofReal (u s) :=
      add_liminf_le_of_tendsto (b := B) ht' hs' (fun j => h j s t hs hst)

end KacRelaxation
