-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.FixedSwap

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation

namespace Shell

variable {n : ℕ} {γ a m : ℝ} {b : Kernel} {f : Gas n → ℝ}

/-- Fixed-N Poincaré inequality for continuous even nonzero angular
densities, a step of the paper (Lemma 4.7). It is proved in GapMain (continuous_gap). See also Carlen, Carvalho
and Loss, Theorem 1.2. -/
def ContinuousGap : Prop :=
  ∀ γ : ℝ, 0 ≤ γ → γ ≤ 1 → ∀ b : Kernel, EvenProfile b → ∀ n : ℕ, n ≤ 2 →
    ∃ A : ℝ, 0 < A ∧ Gap (πN n) (jumps n γ b) A

def Expands (n : ℕ) (γ a m : ℝ) :=
  ∃ p κ D : ℝ, 0 < p ∧ 0 < κ ∧ 0 < D ∧ Expansion (πN n) (jumps n γ (capPair a m)) p κ D

lemma one_size (h : CollisionGeometry) (ccl : ContinuousGap)
    (hγ : 0 ≤ γ) (hg : γ ≤ 1) (ha : 0 < a) (ha' : a ≤ π) (hm : 0 < m)
    (hn : n ≤ 2) (he : Expands n γ a m) :
    ∃ C : ℝ, 0 < C ∧ ∀ b : Kernel, Profile b → Lower b a m →
      ∀ f : Gas n → ℝ, Density (πN n) f → Symmetric (πN n) f → Bdd (πN n) f →
      ENNReal.ofReal (H (πN n) f) ≤ ENNReal.ofReal C * gasD γ b f := by
  let _ := gas_probability n
  obtain ⟨A,hA,hg'⟩ := ccl γ hγ hg _ (cap_even ha ha' hm) n hn
  obtain ⟨p,κ,D,hp,hk,hD,he'⟩ := he
  obtain ⟨C,hC,hh⟩ := from_expansion hA hp hk hD
  refine ⟨C*192,by positivity,?_⟩
  intro b hb hl f hf hs hB
  have hi := hh _ _ hg' he' f hf hB (jumps_meas _ (cap_angular a m) hf.meas)
    (jumps_nonneg h _ _ hf)
  refine hi.trans ?_
  calc
    _ ≤ ENNReal.ofReal C * (192 * gasD γ b f) :=
      mul_le_mul_right (cap_control h γ hb.1 hl hn hf.meas hs) _
    _ = _ := by rw [ENNReal.ofReal_mul hC.le,mul_assoc]; norm_num

theorem fixed_from_expansion (h : CollisionGeometry) (ccl : ContinuousGap)
    (hγ : 0 ≤ γ) (hg : γ ≤ 1) (ha : 0 < a) (ha' : a ≤ π) (hm : 0 < m)
    (he : ∀ n : ℕ, n ≤ 2 → Expands n γ a m) : FixedShell γ a m := by
  have hsize (n : ℕ) (hn : n ≤ 2) := one_size h ccl hγ hg ha ha' hm hn (he n hn)
  obtain ⟨A,_,h0⟩ := hsize 0 (by decide)
  obtain ⟨B,_,h1⟩ := hsize 1 (by decide)
  obtain ⟨C,_,h2⟩ := hsize 2 le_rfl
  let M := max 1 (max A (max B C))
  have hA : A ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hB : B ≤ M := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hC : C ≤ M := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  refine fixed_of_normalized (C:=M) (le_max_left _ _) ?_
  intro b hb hl n hn f hf hs hbd
  interval_cases n
  · exact (h0 b hb hl f hf hs hbd).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hA) _)
  · exact (h1 b hb hl f hf hs hbd).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hB) _)
  · exact (h2 b hb hl f hf hs hbd).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hC) _)

theorem lower_from_expansion (hγ : 0 ≤ γ) (hg : γ ≤ 1)
    (ha : 0 < a) (ha' : a ≤ π) (hm : 0 < m)
    (heat : Triples.Inputs) (blocks : BlockLaw) (law : QuartetLaws)
    (h : CollisionGeometry) (ccl : ContinuousGap)
    (he : ∀ n : ℕ, n ≤ 2 → Expands n γ a m) : OrderLower γ a m :=
  order_lower_of_fixed hγ hg heat blocks law (fixed_from_expansion h ccl hγ hg ha ha' hm he)

end Shell

end KacRelaxation
