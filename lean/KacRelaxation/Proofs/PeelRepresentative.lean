-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.PeelTotal

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation.Peel

open Sphere (Boxed)
variable {n : ℕ} {B K L γ : ℝ} {f : Gas n → ℝ} {v : Gas n} {A : Finset (Idx n)}

def invariant (f : Gas n → ℝ) := ∀ (e : Equiv.Perm (Idx n)) (v : Gas n), f (v ∘ e) = f v

theorem symmetric_version (hd : Density (πN n) f) (hs : Symmetric (πN n) f)
    (hc : Capped (πN n) f K) :
    ∃ g : Gas n → ℝ, Boxed g (exp (K * Count n)) ∧ Density (πN n) g ∧
      invariant g ∧ g =ᵐ[πN n] f := by
  let U := {v | ∀ e : Equiv.Perm (Idx n), f (v ∘ e) = f v}
  have hu : MeasurableSet U := by
    simp only [U,ofPred_forall]
    exact MeasurableSet.iInter fun e => measurableSet_eq_fun
      (hd.meas.comp (gas_permute e).measurable) hd.meas
  have hu' (v : Gas n) (e : Equiv.Perm (Idx n)) : v ∘ e ∈ U ↔ v ∈ U := by
    constructor
    · intro h r
      have hr := (h (r.trans e.symm)).trans (h e.symm).symm
      simpa [Function.comp_def] using hr
    · intro h r
      exact (h (r.trans e)).trans (h e).symm
  let C := exp (K * Count n)
  let g := U.indicator (fun v => min C (max 0 (f v)))
  have hp : Boxed g C := by
    refine ⟨(measurable_const.min (measurable_const.max hd.meas)).indicator hu,?_⟩
    intro v
    by_cases h : v ∈ U
    · rw [show g v = min C (max 0 (f v)) from indicator_of_mem h _]
      exact ⟨le_min (exp_pos _).le (le_max_left ..),min_le_left ..⟩
    rw [show g v = 0 from indicator_of_notMem h _]
    exact ⟨le_rfl,(exp_pos _).le⟩
  have he : g =ᵐ[πN n] f := by
    have hv : ∀ᵐ v ∂πN n, v ∈ U := ae_all_iff.mpr hs
    filter_upwards [hd.nonneg,hc,hv] with v hv₁ hv₂ hv₃
    exact (indicator_of_mem hv₃ _).trans
      ((min_eq_right (max_le (exp_pos _).le hv₂)).trans (max_eq_right hv₁))
  refine ⟨g,hp,⟨hp.meas,(hp.part _).nonneg,(integral_congr_ae he).trans hd.mass⟩,?_,he⟩
  intro e v
  by_cases h : v ∈ U
  · simp only [g,indicator_of_mem h,indicator_of_mem ((hu' v e).mpr h),h e]
  simp only [g,indicator_of_notMem h,indicator_of_notMem (mt (hu' v e).mp h)]

theorem transfer (C : ℝ) {g : Gas n → ℝ} (he : g =ᵐ[πN n] f)
    (hbound : h (πN n) g ≤ C * L^(1-γ/2) * tripleCost γ g +
      C * (1+K) * tailEnergy (πN n) g (L/3)) :
    h (πN n) f ≤ C * L^(1-γ/2) * tripleCost γ f +
      C * (1+K) * tailEnergy (πN n) f (L/3) := by
  have hh : H (πN n) g = H (πN n) f := by
    apply integral_congr_ae
    filter_upwards [he] with z hz
    rw [hz]
  have ht : tailEnergy (πN n) g (L/3) = tailEnergy (πN n) f (L/3) := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae he] with z hz
    rw [hz]
  have hc : tripleCost γ g = tripleCost γ f := by
    apply integral_congr_ae
    filter_upwards [he,condExp_congr_ae (m:=outsideTriple n) he] with z hz hz'
    rw [hz,hz']
  unfold h at hbound ⊢
  rwa [hh,ht,hc] at hbound

def MarginalControl (γ C : ℝ) : Prop :=
  ∀ n, 2 ≤ n → ∀ (g : Gas n → ℝ) (B L : ℝ), 48 ≤ L →
    Boxed g B → Density (πN n) g → invariant g →
    ∃ u : Finset (Idx n) → ℝ,
      (∀ A, (if eligible A then budget L g A else 0) ≤
        C * loadCost L g A + u A + C * Count n * L^(1-γ/2) * slow γ L g A) ∧
      (∑ A, u A) ≤ 4 * Count n * expense γ L g

theorem linear_of_marginal (ht : TripleLaw) (hq : ∀ n, 2 ≤ n → Triples.Projection n)
    (hγ : 0 ≤ γ) (hg : γ ≤ 1) {C : ℝ} (hC : 1 ≤ C)
    (hm : MarginalControl γ C) : GasLinear γ := by
  refine ⟨400*C,by linarith,?_⟩
  intro n hn f K L hk hL hd hs hc
  obtain ⟨g,hb,hd',hinv,he⟩ := symmetric_version hd hs hc
  obtain ⟨u,hp,hu⟩ := hm n hn g _ L hL hb hd' hinv
  have hs' : Symmetric (πN n) g := fun e => ae_of_all _ (hinv e)
  exact transfer _ he (combine ht (hq n hn) hn hb hd' hs' hγ hg hk hL hC hp hu)

end KacRelaxation.Peel
