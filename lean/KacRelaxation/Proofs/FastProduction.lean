-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.FastGains

@[expose] public section
noncomputable section
open Real Set MeasureTheory ProbabilityTheory InnerProductGeometry
open scoped ENNReal

namespace KacRelaxation.Fast

variable {n : ℕ} {l L γ A D S₀ c κ : ℝ} {b : Kernel} {G : Gas n → ℝ≥0∞} {B : ℝ≥0∞} {i j : Idx n}

lemma sees_band (l L : ℝ) (i : Idx n) : Sees l ∅ (band l L i) := by
  intro x y h
  unfold band
  by_cases hx : l < ‖x i‖^2
  · rw [h i (Or.inl hx)]
  by_cases hy : l < ‖y i‖^2
  · rw [h i (Or.inr (Or.inl hy))]
  rw [ite_eq_right (fun h => hx h.1),ite_eq_right (fun h => hy h.1)]

lemma sees_lost (l : ℝ) (G : Gas n → ℝ≥0∞) (i : Idx n) : Sees l ∅ (lost l G i) := by
  intro x y h
  refine hide_sees l ∅ G _ _ fun k hk => ?_
  by_cases hki : k = i
  · subst hki; simp
  · rw [Function.update_of_ne hki,Function.update_of_ne hki] at hk ⊢
    exact h k hk

lemma Same.sees {x y : Gas n} {ψ : Gas n → ℝ≥0∞} (h : Same l {i,j} x y) (hs : Sees l ∅ ψ) :
    ψ x = ψ y := hs x y fun k hk => h k (by
  rcases hk with hk | hk | hk
  · exact Or.inl hk
  · exact Or.inr (Or.inl hk)
  · exact absurd hk (Finset.notMem_empty _))

lemma fall_sees (l L : ℝ) (i j : Idx n) : Sees₂ l {i,j} (fall l L i j) := by
  intro x y x' y' h h'
  have h1 := h i (Or.inr (Or.inr (by simp)))
  have h2 := h j (Or.inr (Or.inr (by simp)))
  have h3 := h' i (Or.inr (Or.inr (by simp)))
  have h4 := h' j (Or.inr (Or.inr (by simp)))
  have he : falls l L i j x x' ↔ falls l L i j y y' := by unfold falls; rw [h1,h2,h3,h4]
  by_cases hf : falls l L i j x x'
  · rw [fall_one hf,fall_one (he.mp hf)]
  · rw [fall_zero hf,fall_zero (fun h => hf (he.mpr h))]

/-- Flux of a fall with a weight that depends on the data. -/
lemma fall_flux (hl : 0 < l) (hb : Angular b) (hG : Measurable G) {ψ : Gas n → ℝ≥0∞}
    (hψ : Measurable ψ) (hs : Sees l ∅ ψ) (i j : Idx n) :
    flux γ b i j (fun x y => hide l {i,j} G x * (fall l L i j x y * ψ x)) =
      ∫⁻ x, G x * ψ x * outflow γ b i j (fall l L i j) x ∂free n := by
  have hm : Measurable (Function.uncurry fun x y => fall l L i j x y * ψ x) :=
    (fall_meas l L i j).mul (hψ.comp measurable_fst)
  rw [← flux_mean hl hb hG hm fun x y x' y' h h' => by
    rw [fall_sees l L i j x y x' y' h h',h.sees hs]]
  rw [← flux_outflow hb (fall_meas l L i j) (fun x => G x * ψ x)]
  exact lintegral_congr fun x => lintegral_congr fun u => by
    congr 1
    change G x * (fall l L i j x _ * ψ x) = G x * ψ x * fall l L i j x _
    ring

lemma fall_flux_plain (hb : Angular b) (ψ : Gas n → ℝ≥0∞) (i j : Idx n) :
    flux γ b i j (fun x y => fall l L i j x y * ψ x) =
      ∫⁻ x, ψ x * outflow γ b i j (fall l L i j) x ∂free n := by
  rw [← flux_outflow hb (fall_meas l L i j) ψ]
  exact lintegral_congr fun x => lintegral_congr fun u => by
    congr 1
    exact mul_comm _ _

lemma sum_escape (hb : Angular b) {ψ : Gas n → ℝ≥0∞} (hψ : Measurable ψ) (i : Idx n) :
    (∑ j ∈ Finset.univ.erase i, ∫⁻ x, ψ x * outflow γ b i j (fall l L i j) x ∂free n) =
      ∫⁻ x, ψ x * escape γ b l L i x ∂free n := by
  have hm (j : Idx n) : Measurable (fun x => ψ x * outflow γ b i j (fall l L i j) x) :=
    hψ.mul (outflow_meas hb (fall_meas l L i j))
  rw [← lintegral_finsetSum _ fun j _ => hm j]
  exact lintegral_congr fun x => (Finset.mul_sum _ _ _).symm

def zeroOne (h : ℝ≥0∞) : ℝ≥0∞ := ({0} : Set ℝ≥0∞).indicator 1 h

lemma zeroOne_meas : Measurable zeroOne := measurable_one.indicator (measurableSet_singleton 0)

/-- Data that nobody can reach by a loss of information have probability zero. -/
lemma lost_zero (h : FreeCollision) (hb : Angular b) (he : Escapes γ b l L c) (hc : 0 < c)
    (hl : 48 ≤ l) (hG : Measurable G) (hcon : Conserved G) (hE : Contained G) (i : Idx n) :
    ∀ᵐ x ∂free n, band l L i x ≠ 0 → lost l G i x = 0 → seen l G x = 0 := by
  have hl0 : 0 < l := by linarith
  have hN : 0 < Count n := by unfold Count; positivity
  have hh := lost_meas hl0 hG i
  let ψ := fun x => zeroOne (lost l G i x)
  have hψ : Measurable ψ := zeroOne_meas.comp hh
  have hs : Sees l ∅ ψ := fun x y hxy => by
    change zeroOne _ = zeroOne _
    rw [sees_lost l G i x y hxy]
  have h0 (j : Idx n) (hj : j ∈ Finset.univ.erase i) :
      (∫⁻ x, G x * ψ x * outflow γ b i j (fall l L i j) x ∂free n) = 0 := by
    have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    rw [← fall_flux hl0 hb hG hψ hs]
    unfold flux
    have hz := ae_change h hij (hide_zero hl0 hG {i,j})
    rw [lintegral_congr_ae (g:=fun _ => 0) (hz.mono fun x hx => ?_),lintegral_zero]
    change (∫⁻ u, _ ∂angular) = 0
    rw [lintegral_congr_ae (g:=fun _ => 0) (?_),lintegral_zero]
    filter_upwards [hx,angular_unit] with u h1 hu
    by_cases hf : falls l L i j x (changePair i j x u)
    swap
    · rw [fall_zero hf,zero_mul,mul_zero,mul_zero]
    by_cases h2 : lost l G i x = 0
    · have h3 := fall_data hl0 hij hf (G:=G) fun k => change_other x u k
      have h4 := h1 (h3.trans h2)
      rw [(hide_conserved hG hcon hij x hu).mpr h4,zero_mul,mul_zero]
    · have : ψ x = 0 := indicator_of_notMem (show lost l G i x ∉ ({0} : Set ℝ≥0∞) from h2) _
      rw [this,mul_zero,mul_zero,mul_zero]
  have h1 := Finset.sum_eq_zero h0
  have hGψ : Measurable (fun x => G x * ψ x) := hG.mul hψ
  rw [sum_escape hb hGψ i] at h1
  have hbm := band_meas (n:=n) l L i
  let q := ENNReal.ofReal (c*Count n/4)
  have hq : q ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hψb : Measurable (fun x => ψ x * band l L i x) := hψ.mul hbm
  have h2 : (∫⁻ x, G x * (ψ x * band l L i x) ∂free n) = 0 := by
    have hle : q * (∫⁻ x, G x * (ψ x * band l L i x) ∂free n) ≤ 0 := by
      have hGb : Measurable (fun x => G x * (ψ x * band l L i x)) := hG.mul hψb
      rw [← h1,← lintegral_const_mul _ hGb]
      refine lintegral_mono fun x => ?_
      rcases eq_or_ne (G x) 0 with h0 | h0
      · dsimp only; rw [h0]; simp
      have := mul_le_mul' (le_refl (G x * ψ x)) (escape_state he hc.le (by linarith) x (hE x h0) (i:=i))
      refine le_trans (le_of_eq ?_) this
      dsimp only; ring
    exact (mul_eq_zero.mp (le_antisymm hle zero_le)).resolve_left hq
  have hs2 : Sees l ∅ (fun x => ψ x * band l L i x) := fun x y hxy => by
    dsimp only; rw [hs x y hxy,sees_band l L i x y hxy]
  rw [hide_mean hl0 hG hψb hs2] at h2
  have hgm : Measurable (seen l G) := hide_meas ∅ hl0 hG
  have hm : Measurable (fun x => hide l ∅ G x * (ψ x * band l L i x)) := hgm.mul hψb
  rw [lintegral_eq_zero_iff hm] at h2
  filter_upwards [h2] with x hx h3 h4
  have h5 : ψ x = 1 := indicator_of_mem (show lost l G i x ∈ ({0} : Set ℝ≥0∞) from h4) _
  change hide l ∅ G x * (ψ x * band l L i x) = 0 at hx
  rw [h5,one_mul] at hx
  exact (mul_eq_zero.mp hx).resolve_right h3

lemma sharp_cost {g h : ℝ≥0∞} (hS : 0 ≤ S₀) (hg : g ≠ ∞) (hh : h ≠ ∞) (hs : sharp S₀ g h) :
    rel g h ≤ g * up h g := by
  have hp := ENNReal.toReal_pos hs.1 hh
  have hq := ENNReal.toReal_pos hs.2.1 hg
  have h1 : log h.toReal ≤ log g.toReal := by linarith [hs.2.2]
  have h2 := (log_le_log_iff hp hq).mp h1
  rw [rel_of fun h0 => absurd h0 hs.1]
  nth_rewrite 2 [← ENNReal.ofReal_toReal hg]
  unfold up
  rw [← ENNReal.ofReal_mul hq.le]
  refine ENNReal.ofReal_le_ofReal ?_
  unfold cost
  linarith

/-- The information of the fast data decreases by a fixed fraction of its part between two levels. -/
theorem production (h : FreeCollision) (hgeo : CollisionGeometry) {K : ℝ} (hγ : 0 < γ) (hg : γ ≤ 1)
    (hA0 : 0 ≤ A) (hA : ∀ θ ∈ Icc (0:ℝ) π, b θ ≤ A) (hb : Angular b) (he : Escapes γ b l L c)
    (hc : 0 < c) (hl : 48 ≤ l) (hL : L ≤ 2*l) (h5 : 5 ≤ S₀)
    (hS : 8*A*l^(γ/2)*exp (-S₀/2) ≤ c/8)
    (hκ0 : 0 < κ) (hκ1 : κ ≤ 1/8) (hκ2 : κ ≤ exp (-S₀)/8*(normal (slow 8)).toReal)
    (hK0 : 0 < K) (hK : (∫⁻ z, ENNReal.ofReal (‖z‖^2) ∂slowLaw l) ≤ ENNReal.ofReal K)
    (hG : Measurable G) (hB : B ≠ ∞) (hB1 : 1 ≤ B) (hGB : ∀ x, G x ≤ B) (hD : 0 ≤ D)
    (hbud : Budget l G D) (hE : Contained G) (hcon : Conserved G) :
    (∑ i, ∑ j ∈ Finset.Ioi i, flux γ b i j (fun x y => G x * up (seen l G x) (seen l G y))) +
      ENNReal.ofReal (κ*c*Count n) *
        ∑ i, ∫⁻ x, band l L i x * rel (seen l G x) (lost l G i x) ∂free n ≤
    (∑ i, ∑ j ∈ Finset.Ioi i, flux γ b i j (fun x y => G x * up (seen l G y) (seen l G x))) +
      ENNReal.ofReal (2*((376+72*K)*A*l^(γ/2-1)*Count n*D)) := by
  have hl0 : 0 < l := by linarith
  have hN : 0 < Count n := by unfold Count; positivity
  let _ := slow_probability hl0
  let g := seen l G
  have hgm : Measurable g := hide_meas ∅ hl0 hG
  have hgB (x) : g x ≤ B := hide_le ∅ hl0 hGB x
  have hgf (x) : g x ≠ ∞ := ne_top_of_le_ne_top hB (hgB x)
  have hhf (i : Idx n) (x) : lost l G i x ≠ ∞ := ne_top_of_le_ne_top hB (hide_le ∅ hl0 hGB _)
  have hbm (i : Idx n) := band_meas (n:=n) l L i
  let m₁ := fun (i : Idx n) x => mildOne S₀ (g x) (lost l G i x) * rel (g x) (lost l G i x)
  let s₁ := fun (i : Idx n) x => sharpOne S₀ (g x) (lost l G i x)
  let s₂ := fun (i : Idx n) x => s₁ i x * up (lost l G i x) (g x)
  have hh (i : Idx n) := lost_meas hl0 hG i
  have hm₁ (i : Idx n) : Measurable (m₁ i) :=
    ((mild_meas S₀).comp (hgm.prodMk (hh i))).mul (cost_comp hgm (hh i))
  have hs₁ (i : Idx n) : Measurable (s₁ i) := (sharp_meas S₀).comp (hgm.prodMk (hh i))
  have hs₂ (i : Idx n) : Measurable (s₂ i) := (hs₁ i).mul (up_meas.comp ((hh i).prodMk hgm))
  have hgs : Sees l ∅ g := hide_sees l ∅ G
  have hm₁s (i : Idx n) : Sees l ∅ (m₁ i) := fun x y hxy => by
    change mildOne _ _ _ * _ = mildOne _ _ _ * _
    rw [hgs x y hxy,sees_lost l G i x y hxy]
  have hs₂s (i : Idx n) : Sees l ∅ (s₂ i) := fun x y hxy => by
    change sharpOne _ _ _ * _ = sharpOne _ _ _ * _
    rw [hgs x y hxy,sees_lost l G i x y hxy]
  let X := fun i : Idx n => ∫⁻ x, band l L i x * m₁ i x ∂free n
  let Y := fun i : Idx n => ∫⁻ x, band l L i x * (g x * s₂ i x) ∂free n
  let k₀ := ENNReal.ofReal (exp (-S₀)/2)
  let q := ENNReal.ofReal (c*Count n/4)
  let gains := fun i : Idx n => ∑ j ∈ Finset.univ.erase i, flux γ b i j (gainOf l L S₀ G {i,j} i j)
  let waste := fun i : Idx n => ∑ j ∈ Finset.univ.erase i, flux γ b i j (wasteOf l L S₀ G i j)
  -- the gains
  have hgain (i : Idx n) : k₀*(q*normal (slow 8))*X i + q*Y i ≤ gains i := by
    have e1 (j : Idx n) : flux γ b i j (gainOf l L S₀ G {i,j} i j) =
        (∫⁻ x, k₀*m₁ i x * outflow γ b i j (fall l L i j) x ∂free n) +
        ∫⁻ x, G x * s₂ i x * outflow γ b i j (fall l L i j) x ∂free n := by
      rw [← fall_flux hl0 hb hG (hs₂ i) (hs₂s i),← fall_flux_plain hb (fun x => k₀*m₁ i x)]
      have mm : Measurable (Function.uncurry fun x y => fall l L i j x y * (k₀*m₁ i x)) :=
        (fall_meas l L i j).mul ((measurable_const.mul (hm₁ i)).comp measurable_fst)
      rw [← flux_add hb mm]
      refine lintegral_congr fun x => lintegral_congr fun u => ?_
      congr 1
      change fall l L i j x _ * (k₀*(mildOne _ _ _ * rel _ _) + sharpOne _ _ _ * (_ * up _ _)) =
        fall l L i j x _ * (k₀*(mildOne _ _ _ * rel _ _)) +
          hide l {i,j} G x * (fall l L i j x _ * (sharpOne _ _ _ * up _ _))
      ring
    have mk : Measurable (fun x => k₀*m₁ i x) := measurable_const.mul (hm₁ i)
    have mG : Measurable (fun x => G x * s₂ i x) := hG.mul (hs₂ i)
    change _ ≤ ∑ j ∈ Finset.univ.erase i, flux γ b i j (gainOf l L S₀ G {i,j} i j)
    simp only [e1,Finset.sum_add_distrib]
    rw [sum_escape hb mk i,sum_escape hb mG i]
    refine add_le_add ?_ ?_
    · have h1 : (∫⁻ x, k₀*m₁ i x * escape γ b l L i x ∂free n) =
          ∫⁻ x, seen l (escape γ b l L i) x * (k₀*m₁ i x) ∂free n := by
        rw [← hide_mean hl0 (escape_meas hb γ l L i) mk fun x y hxy => by
          rw [hm₁s i x y hxy]]
        exact lintegral_congr fun x => mul_comm _ _
      have mb : Measurable (fun x => band l L i x * m₁ i x) := (hbm i).mul (hm₁ i)
      change _ * (∫⁻ x, band l L i x * m₁ i x ∂free n) ≤ _
      rw [h1,← lintegral_const_mul _ mb]
      refine lintegral_mono fun x => ?_
      rcases eq_or_ne (m₁ i x) 0 with h0 | h0
      · dsimp only; rw [h0]; simp
      have hr : rel (g x) (lost l G i x) ≠ 0 := right_ne_zero_of_mul h0
      have hload : fastLoad l (Function.update x i 0) ≤ 4*Count n := by
        rcases rel_ne hr with h2 | h2
        · refine le_trans (Finset.sum_le_sum fun k _ => ?_) (hide_load hE ∅ h2)
          by_cases hk : k = i
          · subst hk
            simp only [Function.update_self,norm_zero]
            rw [ite_eq_right (not_lt.mpr (by simpa using hl0.le))]
            split
            · exact sq_nonneg _
            · exact le_rfl
          · rw [Function.update_of_ne hk]
        · exact hide_load hE ∅ h2
      have := mul_le_mul' (escape_mean hb he hc.le hl x hload) (le_refl (k₀*m₁ i x))
      refine le_trans (le_of_eq ?_) this
      dsimp only; ring
    · have hs : Sees l ∅ (fun x => band l L i x * s₂ i x) := fun x y hxy => by
        dsimp only; rw [hs₂s i x y hxy,sees_band l L i x y hxy]
      have m2 : Measurable (fun x => band l L i x * s₂ i x) := (hbm i).mul (hs₂ i)
      have h1 : Y i = ∫⁻ x, G x * (band l L i x * s₂ i x) ∂free n := by
        rw [hide_mean hl0 hG m2 hs]
        exact lintegral_congr fun x => mul_left_comm _ _ _
      have mG2 : Measurable (fun x => G x * (band l L i x * s₂ i x)) := hG.mul m2
      rw [h1,← lintegral_const_mul _ mG2]
      refine lintegral_mono fun x => ?_
      rcases eq_or_ne (G x) 0 with h0 | h0
      · dsimp only; rw [h0]; simp
      have := mul_le_mul' (le_refl (G x * s₂ i x))
        (escape_state he hc.le (by linarith) x (hE x h0) (i:=i))
      refine le_trans (le_of_eq ?_) this
      dsimp only; ring
  -- the waste
  have hwaste (i : Idx n) : waste i ≤ ENNReal.ofReal (c*Count n/8)*Y i ∧ waste i ≠ ∞ := by
    let r := ENNReal.ofReal (2*exp (-S₀/2))
    have mr : Measurable (fun x => s₁ i x * (r*g x)) := (hs₁ i).mul (measurable_const.mul hgm)
    have h1 : waste i = ∫⁻ x, s₁ i x * (r*g x) * escape γ b l L i x ∂free n := by
      rw [← sum_escape hb mr i]
      exact Finset.sum_congr rfl fun j _ => fall_flux_plain hb _ i j
    let t := ENNReal.ofReal (4*A*l^(γ/2)*Count n)
    have hrt : r*t ≤ ENNReal.ofReal (c*Count n/8) := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have := mul_le_mul_of_nonneg_right hS hN.le
      linarith
    have hstep (x) : s₁ i x * (r*g x) * escape γ b l L i x ≤
        (r*t)*(band l L i x * (s₁ i x * g x)) := by
      refine (mul_le_mul' le_rfl (escape_upper hγ hg hA0 hA hl0 hL x)).trans (le_of_eq ?_)
      change _ * (_ * t) = _
      ring
    have hs1 (x) : s₁ i x ≤ 1 := indicator_le_self' (fun _ _ => zero_le) _
    have hb1 (x) : band l L i x ≤ 1 := by unfold band; split <;> simp
    rw [h1]
    constructor
    · refine (lintegral_mono hstep).trans ?_
      have m3 : Measurable (fun x => band l L i x * (g x * s₂ i x)) :=
        (hbm i).mul (hgm.mul (hs₂ i))
      change _ ≤ _ * ∫⁻ x, band l L i x * (g x * s₂ i x) ∂free n
      rw [← lintegral_const_mul _ m3]
      refine lintegral_mono fun x => mul_le_mul' hrt (mul_le_mul' le_rfl ?_)
      rw [mul_comm]
      refine mul_le_mul' le_rfl ?_
      by_cases hsh : sharp S₀ (g x) (lost l G i x)
      · change _ ≤ s₁ i x * up (lost l G i x) (g x)
        refine le_mul_of_one_le_right zero_le ?_
        unfold up
        rw [ENNReal.one_le_ofReal]
        linarith [hsh.2.2]
      · have : s₁ i x = 0 :=
          indicator_of_notMem (s:={z : ℝ≥0∞ × ℝ≥0∞ | sharp S₀ z.1 z.2}) hsh _
        rw [this]; exact zero_le
    · refine ne_top_of_le_ne_top (b:=(r*t)*B) (ENNReal.mul_ne_top (ENNReal.mul_ne_top
        ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hB) ?_
      refine (lintegral_mono (g:=fun _ => (r*t)*B) fun x => (hstep x).trans
        (mul_le_mul' le_rfl ?_)).trans_eq (by simp)
      calc _ ≤ 1*(1*B) := mul_le_mul' (hb1 x) (mul_le_mul' (hs1 x) (hgB x))
        _ = B := by rw [one_mul,one_mul]
  -- the part between the levels
  have hZ (i : Idx n) : (∫⁻ x, band l L i x * rel (g x) (lost l G i x) ∂free n) ≤ X i + Y i := by
    have m4 : Measurable (fun x => band l L i x * m₁ i x) := (hbm i).mul (hm₁ i)
    change _ ≤ (∫⁻ x, band l L i x * m₁ i x ∂free n) + _
    rw [← lintegral_add_left m4]
    refine lintegral_mono_ae ((lost_zero h hb he hc hl hG hcon hE i).mono fun x hx => ?_)
    rcases eq_or_ne (band l L i x) 0 with h0 | h0
    · rw [h0]; simp
    rw [← mul_add]
    refine mul_le_mul' le_rfl ?_
    rcases eq_or_ne (lost l G i x) 0 with h1 | h1
    · have h2 : g x = 0 := hx h0 h1
      rw [h1,h2,rel_self]; exact zero_le
    by_cases hmi : mild S₀ (g x) (lost l G i x)
    · have : mildOne S₀ (g x) (lost l G i x) = 1 :=
        indicator_of_mem (s:={z : ℝ≥0∞ × ℝ≥0∞ | mild S₀ z.1 z.2}) hmi _
      change _ ≤ mildOne _ _ _ * _ + _
      rw [this,one_mul]
      exact le_self_add
    · have hsh : sharp S₀ (g x) (lost l G i x) := by
        unfold mild at hmi
        push Not at hmi
        obtain ⟨h2,h3⟩ := hmi h1
        exact ⟨h1,h2,h3⟩
      have : s₁ i x = 1 := indicator_of_mem (s:={z : ℝ≥0∞ × ℝ≥0∞ | sharp S₀ z.1 z.2}) hsh _
      refine (sharp_cost (by linarith) (hgf x) (hhf i x) hsh).trans (le_trans (le_of_eq ?_) le_add_self)
      change _ = g x * (s₁ i x * _)
      rw [this,one_mul]
  -- gains against waste
  have hnet (i : Idx n) : ENNReal.ofReal (κ*c*Count n) *
      (∫⁻ x, band l L i x * rel (g x) (lost l G i x) ∂free n) + waste i ≤ gains i := by
    refine le_trans ?_ (hgain i)
    refine (add_le_add (mul_le_mul' le_rfl (hZ i)) (hwaste i).1).trans ?_
    have hp8 : normal (slow 8) = ENNReal.ofReal (normal (slow 8)).toReal :=
      (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
    have hp0 : 0 ≤ (normal (slow 8)).toReal := ENNReal.toReal_nonneg
    have a1 : ENNReal.ofReal (κ*c*Count n) ≤ k₀*(q*normal (slow 8)) := by
      rw [hp8,← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have := mul_le_mul_of_nonneg_right hκ2 (show 0 ≤ c*Count n by positivity)
      linarith
    have a2 : ENNReal.ofReal (κ*c*Count n) + ENNReal.ofReal (c*Count n/8) ≤ q := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have := mul_le_mul_of_nonneg_right hκ1 (show 0 ≤ c*Count n by positivity)
      linarith
    calc _ = ENNReal.ofReal (κ*c*Count n)*X i +
          (ENNReal.ofReal (κ*c*Count n) + ENNReal.ofReal (c*Count n/8))*Y i := by ring
      _ ≤ _ := add_le_add (mul_le_mul' a1 le_rfl) (mul_le_mul' a2 le_rfl)
  -- sum over all pairs
  have hpairs := Finset.sum_le_sum fun (i : Idx n) (_ : i ∈ Finset.univ) =>
    Finset.sum_le_sum fun (j : Idx n) (hj : j ∈ Finset.Ioi i) =>
      pair_balance (L:=L) (S₀:=S₀) (γ:=γ) h hl0 (Finset.mem_Ioi.mp hj).ne h5 hb hG hB hGB hcon
  have hpc (i j : Idx n) : gainOf l L S₀ G {i,j} j i = gainOf l L S₀ G {j,i} j i := by
    rw [Finset.pair_comm]
  simp only [Finset.sum_add_distrib,hpc,← Finset.mul_sum] at hpairs
  have e3 := sum_ordered (n:=n) (fun i j => flux γ b i j (gainOf l L S₀ G {i,j} i j))
  have e4 := sum_ordered (n:=n) (fun i j => flux γ b i j (wasteOf l L S₀ G i j))
  simp only [Finset.sum_add_distrib] at e3 e4
  rw [e3,e4] at hpairs
  change _ + ∑ i, gains i ≤ _ + (_ + ∑ i, waste i) at hpairs
  have herr := error_total hgeo hγ hg hA0 hA hb hl0 hK0 hK hG hB hB1 hGB hD hbud hE
  have hw : (∑ i, waste i) ≠ ∞ := ENNReal.sum_ne_top.mpr fun i _ => (hwaste i).2
  have hsum := Finset.sum_le_sum fun (i : Idx n) (_ : i ∈ Finset.univ) => hnet i
  rw [Finset.sum_add_distrib,← Finset.mul_sum] at hsum
  rw [← ENNReal.add_le_add_iff_right hw]
  have h2e : 2*(∑ i, ∑ j ∈ Finset.Ioi i, flux γ b i j (error l G i j)) ≤
      ENNReal.ofReal (2*((376+72*K)*A*l^(γ/2-1)*Count n*D)) := by
    rw [ENNReal.ofReal_mul zero_le_two]
    refine mul_le_mul' (by simp) herr
  calc _ = _ + (ENNReal.ofReal (κ*c*Count n) *
        (∑ i, ∫⁻ x, band l L i x * rel (g x) (lost l G i x) ∂free n) + ∑ i, waste i) := add_assoc _ _ _
    _ ≤ _ := add_le_add le_rfl hsum
    _ ≤ _ := hpairs
    _ ≤ _ := by
        rw [add_assoc]
        exact add_le_add le_rfl (add_le_add h2e le_rfl)

end KacRelaxation.Fast
