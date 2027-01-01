-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.FastBands
public import KacRelaxation.Proofs.FastPoint
public import KacRelaxation.Proofs.GasBalance

@[expose] public section
noncomputable section
open Real Set MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KacRelaxation.Fast

variable {n : ℕ} {l L γ S₀ : ℝ} {b : Kernel} {G : Gas n → ℝ≥0∞} {B : ℝ≥0∞} {i j p q : Idx n}

/-- A collision with a uniform direction keeps the law of independent normal velocities. -/
def FreeCollision : Prop :=
  ∀ (n : ℕ) (i j : Idx n), i ≠ j → ∀ g : Gas n → ℝ≥0∞, Measurable g →
    (∫⁻ x, g x ∂free n) = ∫⁻ x, ∫⁻ u, g (changePair i j x u) ∂angular ∂free n

def hit (γ : ℝ) (b : Kernel) (i j : Idx n) (x : Gas n) (u : V) : ℝ≥0∞ :=
  ENNReal.ofReal (rate γ b (x i) (x j) u)

lemma hit_meas (hb : Angular b) (γ : ℝ) (i j : Idx n) :
    Measurable (Function.uncurry (hit γ b i j)) := (gas_rate_meas i j γ hb).ennreal_ofReal

/-- Mean over all collisions of one pair. -/
def flux (γ : ℝ) (b : Kernel) (i j : Idx n) (Φ : Gas n → Gas n → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ x, ∫⁻ u, hit γ b i j x u * Φ x (changePair i j x u) ∂angular ∂free n

variable {Φ Ψ : Gas n → Gas n → ℝ≥0∞}

lemma flux_joint (hb : Angular b) (γ : ℝ) (i j : Idx n) (hΦ : Measurable (Function.uncurry Φ)) :
    Measurable (Function.uncurry fun x u => hit γ b i j x u * Φ x (changePair i j x u)) :=
  joint_meas hΦ (gas_change_meas i j) (hit_meas hb γ i j)

lemma flux_swap (h : FreeCollision) (hij : i ≠ j) (hb : Angular b)
    (hΦ : Measurable (Function.uncurry Φ)) :
    flux γ b i j Φ = flux γ b i j (fun x y => Φ y x) := by
  let _ := angle_probability
  refine refresh_swap (T := changePair i j) (W := hit γ b i j) (μ := free n) (ν := angular)
    (gas_change_meas i j) (hit_meas hb γ i j) (h n i j hij) ?_ Φ hΦ
  intro x
  filter_upwards [angular_unit] with u hu
  filter_upwards [angular_unit] with w hw
  exact ⟨change_change hij x u w hu,change_change hij x w u hw,
    congrArg ENNReal.ofReal (rate_exchange hij x u w hu hw)⟩

section Double
variable {K K' : Gas n → V → ℝ≥0∞}

lemma inner_meas (h : Measurable (Function.uncurry K)) :
    Measurable (fun x => ∫⁻ u, K x u ∂angular) := by
  let _ := angle_probability
  exact h.lintegral_prod_right'

lemma double_add (h : Measurable (Function.uncurry K)) :
    (∫⁻ x, ∫⁻ u, (K x u + K' x u) ∂angular ∂free n) =
      (∫⁻ x, ∫⁻ u, K x u ∂angular ∂free n) + ∫⁻ x, ∫⁻ u, K' x u ∂angular ∂free n := by
  rw [← lintegral_add_left (inner_meas h)]
  exact lintegral_congr fun x => lintegral_add_left (h.comp measurable_prodMk_left) _

lemma inner_const (h : Measurable (Function.uncurry K)) (c : ℝ≥0∞) (x : Gas n) :
    (∫⁻ u, c * K x u ∂angular) = c * ∫⁻ u, K x u ∂angular :=
  lintegral_const_mul _ (h.comp measurable_prodMk_left)

lemma double_const (h : Measurable (Function.uncurry K)) (c : ℝ≥0∞) :
    (∫⁻ x, ∫⁻ u, c * K x u ∂angular ∂free n) = c * ∫⁻ x, ∫⁻ u, K x u ∂angular ∂free n := by
  rw [← lintegral_const_mul _ (inner_meas h)]
  exact lintegral_congr fun x => inner_const h c x

end Double

lemma flux_add (hb : Angular b) (hΦ : Measurable (Function.uncurry Φ)) (Ψ : Gas n → Gas n → ℝ≥0∞) :
    flux γ b i j (fun x y => Φ x y + Ψ x y) = flux γ b i j Φ + flux γ b i j Ψ :=
  (lintegral_congr fun _ => lintegral_congr fun _ => mul_add _ _ _).trans
    (double_add (flux_joint hb γ i j hΦ))

lemma flux_const (hb : Angular b) (hΦ : Measurable (Function.uncurry Φ)) (c : ℝ≥0∞) :
    flux γ b i j (fun x y => c * Φ x y) = c * flux γ b i j Φ :=
  (lintegral_congr fun _ => lintegral_congr fun _ => mul_left_comm _ _ _).trans
    (double_const (flux_joint hb γ i j hΦ) c)

/-- The part of the flux for a given state before the collision. -/
def outflow (γ : ℝ) (b : Kernel) (i j : Idx n) (Ψ : Gas n → Gas n → ℝ≥0∞) (x : Gas n) : ℝ≥0∞ :=
  ∫⁻ u, hit γ b i j x u * Ψ x (changePair i j x u) ∂angular

lemma outflow_meas (hb : Angular b) (hΨ : Measurable (Function.uncurry Ψ)) :
    Measurable (outflow γ b i j Ψ) := inner_meas (flux_joint hb γ i j hΨ)

lemma flux_outflow (hb : Angular b) (hΨ : Measurable (Function.uncurry Ψ)) (F : Gas n → ℝ≥0∞) :
    flux γ b i j (fun x y => F x * Ψ x y) = ∫⁻ x, F x * outflow γ b i j Ψ x ∂free n :=
  lintegral_congr fun x => (lintegral_congr fun _ => mul_left_comm _ _ _).trans
    (inner_const (flux_joint hb γ i j hΨ) (F x) x)

/-- States with the same fast data and the same velocities in I. -/
def Same (l : ℝ) (I : Finset (Idx n)) (x y : Gas n) : Prop :=
  ∀ i, l < ‖x i‖^2 ∨ l < ‖y i‖^2 ∨ i ∈ I → x i = y i

lemma Same.change {x y : Gas n} (h : Same l {i,j} x y) (u : V) :
    Same l {i,j} (changePair i j x u) (changePair i j y u) := by
  have hi := h i (Or.inr (Or.inr (by simp)))
  have hj := h j (Or.inr (Or.inr (by simp)))
  intro k hk
  by_cases h1 : k = j
  · subst h1; simp only [changePair,Function.update_self,hi,hj]
  by_cases h2 : k = i
  · subst h2; simp only [changePair,Function.update_of_ne h1,Function.update_self,hi,hj]
  simp only [changePair,Function.update_of_ne h1,Function.update_of_ne h2] at hk ⊢
  exact h k hk

/-- A function of two states that depends on them only through the data and the velocities in I. -/
def Sees₂ (l : ℝ) (I : Finset (Idx n)) (Ψ : Gas n → Gas n → ℝ≥0∞) : Prop :=
  ∀ x y x' y', Same l I x y → Same l I x' y' → Ψ x x' = Ψ y y'

lemma outflow_sees (hs : Sees₂ l {i,j} Ψ) : Sees l {i,j} (outflow γ b i j Ψ) := by
  intro x y hxy
  refine lintegral_congr fun u => ?_
  have hi := hxy i (Or.inr (Or.inr (by simp)))
  have hj := hxy j (Or.inr (Or.inr (by simp)))
  have h1 : hit γ b i j x u = hit γ b i j y u := by unfold hit; rw [hi,hj]
  rw [h1,hs x y _ _ hxy (Same.change hxy u)]

/-- In a flux of a function of the data the density can be replaced by its conditional mean. -/
lemma flux_mean (hl : 0 < l) (hb : Angular b) (hG : Measurable G)
    (hΨ : Measurable (Function.uncurry Ψ)) (hs : Sees₂ l {i,j} Ψ) :
    flux γ b i j (fun x y => G x * Ψ x y) = flux γ b i j (fun x y => hide l {i,j} G x * Ψ x y) := by
  rw [flux_outflow hb hΨ,flux_outflow hb hΨ]
  exact hide_mean hl hG (outflow_meas hb hΨ) (outflow_sees hs)

/-- Null sets do not matter after a collision. -/
lemma ae_change (h : FreeCollision) (hij : i ≠ j) {P : Gas n → Prop} (hP : ∀ᵐ x ∂free n, P x) :
    ∀ᵐ x ∂free n, ∀ᵐ u ∂angular, P (changePair i j x u) := by
  let _ := angle_probability
  obtain ⟨N,hsub,hNm,hN⟩ := exists_measurable_superset_of_null (ae_iff.mp hP)
  have h1 := h n i j hij (N.indicator 1) (measurable_one.indicator hNm)
  rw [lintegral_indicator_one hNm,hN] at h1
  have hm : Measurable (Function.uncurry fun x u => N.indicator (1 : Gas n → ℝ≥0∞)
      (changePair i j x u)) := (measurable_one.indicator hNm).comp (gas_change_meas i j)
  have h2 := (lintegral_eq_zero_iff (hm.lintegral_prod_right' (ν:=angular))).mp h1.symm
  filter_upwards [h2] with x hx
  have h3 := (lintegral_eq_zero_iff (hm.comp measurable_prodMk_left)).mp hx
  filter_upwards [h3] with u hu
  by_contra hn
  have : changePair i j x u ∈ N := hsub hn
  change N.indicator 1 (changePair i j x u) = 0 at hu
  rw [indicator_of_mem this] at hu
  exact one_ne_zero hu

/-- Where the data have density zero, the conditional mean vanishes. -/
lemma hide_zero (hl : 0 < l) (hG : Measurable G) (I : Finset (Idx n)) :
    ∀ᵐ x ∂free n, seen l G x = 0 → hide l I G x = 0 := by
  let N := {x | seen l G x = 0}
  have hg : Measurable (seen l G) := hide_meas ∅ hl hG
  have hN : MeasurableSet N := measurableSet_eq_fun hg measurable_const
  let ψ : Gas n → ℝ≥0∞ := N.indicator 1
  have hψ : Measurable ψ := measurable_one.indicator hN
  have hs : Sees l ∅ ψ := fun x y h => by
    have : seen l G x = seen l G y := hide_sees l ∅ G x y h
    unfold ψ
    by_cases hx : x ∈ N
    · have hy : y ∈ N := this.symm.trans hx
      rw [indicator_of_mem hx,indicator_of_mem hy]; rfl
    · have hy : y ∉ N := fun hy => hx (this.trans hy)
      rw [indicator_of_notMem hx,indicator_of_notMem hy]
  have h1 := hide_mean hl hG hψ (hs.mono (Finset.empty_subset I))
  have h2 := hide_mean hl hG hψ hs
  have h3 : (∫⁻ x, hide l ∅ G x * ψ x ∂free n) = 0 := by
    have hm : Measurable (fun x => hide l ∅ G x * ψ x) := hg.mul hψ
    rw [lintegral_eq_zero_iff hm]
    refine ae_of_all _ fun x => ?_
    change seen l G x * N.indicator 1 x = 0
    by_cases hx : x ∈ N
    · rw [show seen l G x = 0 from hx,zero_mul]
    · rw [indicator_of_notMem hx,mul_zero]
  have hm : Measurable (fun x => hide l I G x * ψ x) := (hide_meas I hl hG).mul hψ
  have h4 : (∫⁻ x, hide l I G x * ψ x ∂free n) = 0 := by rw [← h1,h2,h3]
  rw [lintegral_eq_zero_iff hm] at h4
  filter_upwards [h4] with x hx h0
  change hide l I G x * N.indicator 1 x = 0 at hx
  rwa [indicator_of_mem (show x ∈ N from h0),Pi.one_apply,mul_one] at hx

/-- Collisions do not create or destroy probability zero. -/
def Conserved (G : Gas n → ℝ≥0∞) : Prop :=
  ∀ i j : Idx n, i ≠ j → ∀ x u, ‖u‖ = 1 → (G x = 0 ↔ G (changePair i j x u) = 0)

lemma mix_change (hij : i ≠ j) (x : Gas n) (u : V) (z : ↥({i,j}ᶜ : Finset (Idx n)) → V) :
    mix l (changePair i j x u) (Function.updateFinset (changePair i j x u) {i,j}ᶜ z) =
      changePair i j (mix l x (Function.updateFinset x {i,j}ᶜ z)) u := by
  have hp (a : V) : pick l a a = a := by unfold pick; split <;> rfl
  have hin (y : Gas n) (k : Idx n) (hk : k = i ∨ k = j) :
      mix l y (Function.updateFinset y {i,j}ᶜ z) k = y k := by
    have : k ∉ ({i,j}ᶜ : Finset (Idx n)) := by
      rcases hk with rfl | rfl <;> simp
    change pick l (y k) _ = _
    simp only [Function.updateFinset,this,dite_false,hp]
  funext k
  by_cases h1 : k = j
  · subst h1
    rw [hin _ _ (Or.inr rfl)]
    simp only [changePair,Function.update_self]
    rw [hin _ _ (Or.inl rfl),hin _ _ (Or.inr rfl)]
  by_cases h2 : k = i
  · subst h2
    rw [hin _ _ (Or.inl rfl)]
    simp only [changePair,Function.update_of_ne h1,Function.update_self]
    rw [hin _ _ (Or.inl rfl),hin _ _ (Or.inr rfl)]
  have hk : k ∈ ({i,j}ᶜ : Finset (Idx n)) := by simp [h1,h2]
  have hc (y : Gas n) : changePair i j y u k = y k := by
    simp only [changePair,Function.update_of_ne h1,Function.update_of_ne h2]
  rw [hc]
  change pick l (changePair i j x u k) _ = pick l (x k) _
  rw [hc]
  simp only [Function.updateFinset,hk,dite_true]

lemma hide_conserved (hG : Measurable G) (hc : Conserved G) (hij : i ≠ j)
    (x : Gas n) {u : V} (hu : ‖u‖ = 1) :
    hide l {i,j} G x = 0 ↔ hide l {i,j} G (changePair i j x u) = 0 := by
  have hm (y : Gas n) : Measurable (fun z : ↥({i,j}ᶜ : Finset (Idx n)) → V =>
      G (mix l y (Function.updateFinset y {i,j}ᶜ z))) :=
    (hG.comp (mix_right l y)).comp measurable_updateFinset
  unfold hide avg lmarginal
  rw [lintegral_eq_zero_iff (hm x),lintegral_eq_zero_iff (hm _)]
  refine Filter.eventually_congr (ae_of_all _ fun z => ?_)
  change G _ = 0 ↔ G _ = 0
  rw [mix_change hij]
  exact hc i j hij _ u hu

end KacRelaxation.Fast
