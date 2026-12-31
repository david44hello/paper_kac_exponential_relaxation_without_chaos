-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.PruneAngular

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation

namespace Shell

variable {n : ℕ} {γ a m : ℝ} {b : Kernel} {f : Gas n → ℝ}

def shellSet (n : ℕ) : Set (Gas n) := {x | energy x = 3 * Count n ∧ ∑ i, x i = 0}

lemma shell_meas (n : ℕ) : MeasurableSet (shellSet n) := by
  have he : Continuous (fun x : Gas n => energy x) := by unfold energy; fun_prop
  have hp : Continuous (fun x : Gas n => ∑ i, x i) := by fun_prop
  exact (isClosed_eq he continuous_const).measurableSet.inter
    (isClosed_eq hp continuous_const).measurableSet

lemma pair_le_jumps (γ : ℝ) (b : Kernel) (e : Label n) (x : Gas n) (B : Set (Gas n)) :
    pairJump γ b (e 0) (e 1) x B ≤ jumps n γ b x B := by
  unfold jumps
  rw [FunLike.coe_sum, Finset.sum_apply]
  exact Finset.single_le_sum (f := fun j : Label n => pairJump γ b (j 0) (j 1) x B)
    (fun _ _ => bot_le) (Finset.mem_univ e)

lemma stay_pair (h : CollisionGeometry) (hγ : 0 ≤ γ) (hm : 0 < m)
    {z : ℝ} (hz : 0 < z) (hz' : angularMass (capPair a m) = ENNReal.ofReal z)
    (B : Set (Gas n)) (hB : MeasurableSet B) (x : Gas n)
    (hp : jumps n γ (capPair a m) x Bᶜ < ENNReal.ofReal (((1/2:ℝ)^γ)*z/4))
    (e : Label n) (hx : x ∈ fastPair e) :
    z / (4*(2*m)) ≤ (resampling e x).real B := by
  let _ := (resample_law h e).prob x
  let c := (1/2:ℝ)^γ
  have hc : 0 < c := by unfold c; positivity
  have hle := charge_split (a:=a) (i:=e 0) (j:=e 1) h hγ hm x hx B hB
  have hh := hle.trans (add_le_add le_rfl ((pair_le_jumps _ _ e _ _).trans hp.le))
  rw [hz'] at hh
  change ENNReal.ofReal c * (ENNReal.ofReal z / 2) ≤
    ENNReal.ofReal (c*(2*m)) * resampling e x B + ENNReal.ofReal (c*z/4) at hh
  have hne := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r:=c*(2*m)))
    (measure_ne_top (resampling e x) B)
  have ht := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hne,ENNReal.ofReal_ne_top⟩) hh
  rw [ENNReal.toReal_add hne ENNReal.ofReal_ne_top, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_div, ENNReal.toReal_ofReal hc.le, ENNReal.toReal_ofReal hz.le,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ c*(2*m)),
    ENNReal.toReal_ofReal (by positivity : 0 ≤ c*z/4)] at ht
  norm_num at ht
  rw [measureReal_def, div_le_iff₀ (by positivity)]
  exact (mul_le_mul_iff_right₀ hc).mp (by linarith)

/-- Only the spreading of the full angular walk remains here. -/
def GasSpread (n : ℕ) :=
  ∃ (T : Type) (l : ℕ) (C δ : ℝ), 0 < l ∧ 0 < C ∧ 0 < δ ∧ δ < 1 ∧
    Spreads (πN n) resampling fastPair (shellSet n) T l C δ

theorem expands_of_gas_spread (h : CollisionGeometry) (hγ : 0 ≤ γ)
    (ha : 0 < a) (ha' : a ≤ π) (hm : 0 < m) (hs : GasSpread n) : Expands n γ a m := by
  let _ := gas_probability n
  obtain ⟨T,l,C,δ,hl,hC,hδ,hδ',hw⟩ := hs
  obtain ⟨z,hz,hz'⟩ := cap_mass ha ha' hm
  have hd : 0 < z / (4*(2*m)) := by positivity
  obtain ⟨κ,D,hk,hD,he⟩ := expansion_of_spread (resample_law h) fast_meas hd hl hC hδ hδ'
    hw (shell_meas n) (gas_shell n) (P:=jumps n γ (capPair a m)) (p:=((1/2:ℝ)^γ)*z/4)
    (fun B hB x _ hp => stay_pair h hγ hm hz hz' B hB x hp)
  exact ⟨_,κ,D,by positivity,hk,hD,he⟩

theorem lower_from_spread (hγ : 0 ≤ γ) (hg : γ ≤ 1)
    (ha : 0 < a) (ha' : a ≤ π) (hm : 0 < m)
    (heat : Triples.Inputs) (blocks : BlockLaw) (law : QuartetLaws)
    (h : CollisionGeometry) (ccl : ContinuousGap)
    (hs : ∀ n : ℕ, n ≤ 2 → GasSpread n) : OrderLower γ a m :=
  lower_from_expansion hγ hg ha ha' hm heat blocks law h ccl
    (fun n hn => expands_of_gas_spread h hγ ha ha' hm (hs n hn))

end Shell

end KacRelaxation
