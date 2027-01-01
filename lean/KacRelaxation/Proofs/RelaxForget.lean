-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.RelaxStep
public import KacRelaxation.Proofs.Relaxation

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation.Relax

open Tightening
variable {n : ℕ} {γ a m B d : ℝ} {b : Kernel}

/-- Mix a density with the constant 1. -/
def soft (e : ℝ) (f : Gas n → ℝ) (v : Gas n) : ℝ := (f v+e)/(1+e)

lemma soft_density {f : Gas n → ℝ} (hf : Density (πN n) f) {e : ℝ} (he : 0 < e) :
    Density (πN n) (soft e f) := by
  let _ := gas_probability n
  refine ⟨(hf.meas.add_const e).div_const _,hf.nonneg.mono fun v hv => by unfold soft; positivity,?_⟩
  unfold soft
  rw [integral_div,integral_add (density_integrable hf) (integrable_const e),hf.mass]
  simp only [integral_const,probReal_univ,smul_eq_mul,one_mul]
  exact div_self (by linarith)

lemma soft_entropy {f : Gas n → ℝ} (hf : Density (πN n) f) (hb : Bdd (πN n) f) {e : ℝ} (he : 0 < e) :
    Bdd (πN n) (soft e f) ∧ H (πN n) (soft e f) ≤ H (πN n) f := by
  let _ := gas_probability n
  have h1 : 0 < 1+e := by linarith
  have hbs : Bdd (πN n) (soft e f) := by
    obtain ⟨B,hB⟩ := hb
    exact ⟨(B+e)/(1+e),hB.mono fun v hv => div_le_div_of_nonneg_right (by linarith) h1.le⟩
  refine ⟨hbs,?_⟩
  have hd := soft_density hf he
  rw [← int_eta hd hbs,← int_eta hf hb]
  have p1 : Part (πN n) (soft e f) := ⟨hd.meas,hd.nonneg,hbs⟩
  have p2 : Part (πN n) f := ⟨hf.meas,hf.nonneg,hb⟩
  refine integral_mono_ae p1.eta_part.integrable p2.eta_part.integrable (hf.nonneg.mono fun v hv => ?_)
  have hc := InformationTheory.convexOn_klFun.2 (show f v ∈ Ici (0:ℝ) from hv) (show (1:ℝ) ∈ Ici (0:ℝ) from zero_le_one)
    (show 0 ≤ 1/(1+e) by positivity) (show 0 ≤ e/(1+e) by positivity) (by field_simp)
  simp only [smul_eq_mul,mul_one,InformationTheory.klFun_one,mul_zero,add_zero] at hc
  have e1 : 1/(1+e)*f v+e/(1+e) = soft e f v := by unfold soft; ring
  rw [e1] at hc
  have e2 (x : ℝ) : InformationTheory.klFun x = eta x := by unfold InformationTheory.klFun eta; ring
  rw [e2,e2] at hc
  have h0 := Tell.eta_nonneg hv
  refine hc.trans (mul_le_of_le_one_left h0 ?_)
  rw [div_le_one h1]; linarith

/-- One step of the semigroup, for every bounded symmetric initial density. -/
lemma semigroup_step (inp : RelaxInputs) (hγ : 0 < γ) (hg : γ ≤ 1) (hb : Cutoff b) {P : GasFlow}
    (hP : ∀ n, Evolution (πN n) (Symmetric (πN n)) (P n) ∧
      ∀ f, Density (πN n) f → Symmetric (πN n) f → CutSolution γ b (fun t => P n t f)) :
    ∃ q C T : ℝ, 0 < q ∧ q < 1 ∧ 0 < C ∧ 0 < T ∧ ∀ (n : ℕ) (f : Gas n → ℝ), Density (πN n) f →
      Bdd (πN n) f → Symmetric (πN n) f → H (πN n) (P n T f) ≤ q*H (πN n) f + C := by
  have hgeo := inp.gas.collision
  obtain ⟨Q,C,T,hQ,hC,hT,hone⟩ := one_step inp hγ hg hb
  obtain ⟨hang,⟨a₀,m₀,hlow⟩,U,hup⟩ := id hb
  obtain ⟨c,hc,hord⟩ := gas_order_lower inp.gas.heat inp.gas.blocks inp.gas.quartets hgeo (Shell.continuous_gap hgeo inp.gas.angle)
    inp.gas.interval inp.gas.cells inp.gas.angle γ a₀ m₀ hγ.le hg
  let q₁ := (Q+1/2)/(1+Q)
  let q₂ := 1/(1+c/40)
  have hq1 : 0 < q₁ ∧ q₁ < 1 := ⟨by positivity,by unfold q₁; rw [div_lt_one (by positivity)]; linarith⟩
  have hq2 : 0 < q₂ ∧ q₂ < 1 := ⟨by positivity,by
    unfold q₂; rw [div_lt_one (by positivity)]; have : 0 < c/40 := by positivity
    linarith⟩
  let T' := max T 1
  refine ⟨max q₁ q₂,C,T',lt_max_of_lt_left hq1.1,max_lt hq1.2 hq2.2,hC,lt_max_of_lt_left hT,?_⟩
  intro n f hf hbf hsf
  let _ := gas_probability n
  have hev := (hP n).1
  have hsol := (hP n).2
  have hH : 0 ≤ H (πN n) f := H_nonneg hf
  have hinit {g : Gas n → ℝ} (h1 : Density (πN n) g) (h3 : Symmetric (πN n) g) :
      H (πN n) (P n 0 g) = H (πN n) g := entropy_congr (hev.init g h1 h3)
  have hbd0 {g : Gas n → ℝ} (h1 : Density (πN n) g) (h2 : Bdd (πN n) g) (h3 : Symmetric (πN n) g) :
      Bdd (πN n) (P n 0 g) := by
    obtain ⟨q,hq⟩ := h2
    exact ⟨q,((hev.init g h1 h3).and hq).mono fun v hv => by rw [hv.1]; exact hv.2⟩
  have hmono {g : Gas n → ℝ} (h1 : Density (πN n) g) (h2 : Bdd (πN n) g) (h3 : Symmetric (πN n) g)
      {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) : H (πN n) (P n t g) ≤ H (πN n) (P n s g) := by
    obtain ⟨B,hB⟩ := hbd0 h1 h2 h3
    exact Fast.cutoff_entropy hgeo hb hγ.le (hsol g h1 h3) (B:=max B 1) (lt_max_of_lt_right one_pos)
      (hB.mono fun v hv => hv.trans (le_max_left _ _)) hs hst
  by_cases hn : 38 ≤ n
  · -- many particles
    have hstep {g : Gas n → ℝ} (h1 : Density (πN n) g) (h2 : Bdd (πN n) g) (h3 : Symmetric (πN n) g)
        {d : ℝ} (hd : 0 < d) (hdg : ∀ᵐ v ∂πN n, d ≤ g v) : H (πN n) (P n T g) ≤ q₁*H (πN n) g + C := by
      have := hone n hn (fun t => P n t g) (hsol g h1 h3) (hbd0 h1 h2 h3) ⟨d,hd,
        ((hev.init g h1 h3).and hdg).mono fun v hv => by rw [hv.1]; exact hv.2⟩
      rw [hinit h1 h3] at this
      have e1 : (1+Q)*H (πN n) (P n T g) ≤ (Q+1/2)*H (πN n) g + C := by linarith
      have e2 : H (πN n) (P n T g) ≤ ((Q+1/2)*H (πN n) g + C)/(1+Q) := by
        rw [le_div_iff₀ (by positivity)]; linarith
      have e3 : ((Q+1/2)*H (πN n) g + C)/(1+Q) = q₁*H (πN n) g + C/(1+Q) := by unfold q₁; ring
      have e4 : C/(1+Q) ≤ C := div_le_self hC.le (by linarith)
      linarith
    let e := fun j : ℕ => 1/((j:ℝ)+1)
    have he (j : ℕ) : 0 < e j := by unfold e; positivity
    have hs1 (j : ℕ) := soft_density hf (he j)
    have hs2 (j : ℕ) := soft_entropy hf hbf (he j)
    have hs3 (j : ℕ) : Symmetric (πN n) (soft (e j) f) := fun p => (hsf p).mono fun v hv => by
      unfold soft; rw [hv]
    have hbnd (j : ℕ) : H (πN n) (P n T (soft (e j) f)) ≤ q₁*H (πN n) f + C := by
      have h1 : 0 < 1+e j := by linarith [he j]
      have := hstep (hs1 j) (hs2 j).1 (hs3 j) (d:=e j/(1+e j)) (by have := he j; positivity)
        (hf.nonneg.mono fun v hv => div_le_div_of_nonneg_right (by linarith) h1.le)
      have h2 := mul_le_mul_of_nonneg_left (hs2 j).2 hq1.1.le
      linarith
    have hl : Tendsto (fun j => distOne (πN n) (P n T (soft (e j) f)) (P n T f)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun j => e j*∫ v, |1 - f v| ∂πN n) atTop (𝓝 0) := by
        have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).mul_const (∫ v, |1 - f v| ∂πN n)
        rwa [zero_mul] at this
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1
        (fun _ => integral_nonneg fun _ => abs_nonneg _) fun j => ?_
      refine (hev.contract T hT.le _ _ (hs1 j) (hs3 j) hf hsf).trans ?_
      unfold distOne
      rw [← integral_const_mul]
      have hi : Integrable (fun v => |1 - f v|) (πN n) := ((integrable_const 1).sub (density_integrable hf)).abs
      refine integral_mono (((density_integrable (hs1 j)).sub (density_integrable hf)).abs) (hi.const_mul _) fun v => ?_
      have h2 : 0 < 1+e j := by linarith [he j]
      have h3 : soft (e j) f v - f v = e j/(1+e j)*(1-f v) := by unfold soft; field_simp; ring
      change |soft (e j) f v - f v| ≤ e j*|1 - f v|
      rw [h3,abs_mul,abs_of_pos (by have := he j; positivity)]
      exact mul_le_mul_of_nonneg_right (div_le_self (he j).le (by linarith [he j])) (abs_nonneg _)
    have hpf := hev.density T hT.le f hf hsf
    have hpg (j : ℕ) := hev.density T hT.le _ (hs1 j) (hs3 j)
    obtain ⟨k,hk,hae⟩ := distOne_subseq hpf hpg hl
    have hpb (j : ℕ) : Bdd (πN n) (P n T (soft (e j) f)) :=
      ((hev.act T hT.le).maps _ ⟨(hs1 j).meas,(hs1 j).nonneg,(hs2 j).1⟩).bdd
    have hmain := (entropy_fatou hpf (fun j => hpg (k j)) (fun j => hpb (k j)) hae
      (show 0 ≤ q₁*H (πN n) f + C by have := hq1.1; positivity) tendsto_const_nhds (fun j => hbnd (k j))).2
    refine (hmono hf hbf hsf hT.le (le_max_left _ _)).trans (hmain.trans ?_)
    have := mul_le_mul_of_nonneg_right (le_max_left q₁ q₂) hH
    linarith
  · -- few particles
    have hN : 0 < Count n := by unfold Count; positivity
    have hN40 : Count n ≤ 40 := by
      have : n+2 ≤ 40 := by omega
      unfold Count; exact_mod_cast this
    have hN1 : 1 ≤ Count n := by unfold Count; push_cast; linarith [n.cast_nonneg (α:=ℝ)]
    obtain ⟨B,hB⟩ := hbd0 hf hbf hsf
    have hBm : ∀ᵐ v ∂πN n, P n 0 f v ≤ max B 1 := hB.mono fun v hv => hv.trans (le_max_left _ _)
    have hF := hsol f hf hsf
    have hloss := entropy_loss hgeo hγ.le hb hlow hF (B:=max B 1) (lt_max_of_lt_right one_pos) hBm 0 1 le_rfl
      zero_le_one
    let u := fun t => H (πN n) (P n t f)/Count n
    have hu0 (t : ℝ) (ht : 0 ≤ t) : 0 ≤ u t := div_nonneg (H_nonneg (hev.density t ht f hf hsf)) hN.le
    obtain ⟨q,hq⟩ := cut_jump hgeo hγ.le hb n
    have hcap := jump_cap hq hF.1 (show 0 ≤ max B 1 by positivity) hBm
    have hlow2 : ∀ s ∈ Icc (0:ℝ) 1, ENNReal.ofReal (c/40*u 1) ≤ gasD γ (step a₀ m₀) (P n s f) := fun s hs => by
      have h1 := hord (step a₀ m₀) (step_profile hlow.1 hlow.2.1 hlow.2.2.1)
        (step_lower hlow.1 hlow.2.1 hlow.2.2.1) n (P n s f) (hev.density s hs.1 f hf hsf)
        (hev.symmetry s hs.1 f hf hsf) ⟨_,hcap s hs.1⟩
      refine le_trans (ENNReal.ofReal_le_ofReal ?_) h1
      have h2 : u 1 ≤ u s := div_le_div_of_nonneg_right (hmono hf hbf hsf hs.1 hs.2) hN.le
      have h3 : 1/40 ≤ Count n^(γ/2-1) := by
        have a1 : Count n^(-(1:ℝ)) ≤ Count n^(γ/2-1) := rpow_le_rpow_of_exponent_le hN1 (by linarith)
        rw [rpow_neg_one] at a1
        have a2 : (40:ℝ)⁻¹ ≤ (Count n)⁻¹ := inv_anti₀ hN hN40
        linarith
      have h4 : c/40 ≤ c*Count n^(γ/2-1) := by
        have := mul_le_mul_of_nonneg_left h3 hc.le; linarith
      exact mul_le_mul h4 h2 (hu0 1 zero_le_one) (by positivity)
    have hvol : volume (Icc (0:ℝ) 1) = 1 := by rw [Real.volume_Icc]; simp
    have h5 : ENNReal.ofReal (u 1) + ENNReal.ofReal (c/40*u 1) ≤ ENNReal.ofReal (u 0) := by
      refine le_trans (add_le_add le_rfl ?_) hloss
      calc _ = ∫⁻ _s in Icc (0:ℝ) 1, ENNReal.ofReal (c/40*u 1) := by rw [setLIntegral_const,hvol,mul_one]
        _ ≤ _ := setLIntegral_mono' measurableSet_Icc hlow2
    have hu1 := hu0 1 zero_le_one
    rw [← ENNReal.ofReal_add hu1 (by positivity),ENNReal.ofReal_le_ofReal_iff (hu0 0 le_rfl)] at h5
    have h6 : u 1 ≤ q₂*u 0 := by
      unfold q₂; rw [one_div_mul_eq_div,le_div_iff₀ (by positivity)]; linarith
    have h7 : H (πN n) (P n 1 f) ≤ q₂*H (πN n) (P n 0 f) := by
      have h8 := mul_le_mul_of_nonneg_right h6 hN.le
      have e1 (t : ℝ) : u t*Count n = H (πN n) (P n t f) := by unfold u; field_simp
      rw [e1,mul_assoc,e1] at h8; exact h8
    rw [hinit hf hsf] at h7
    refine (hmono hf hbf hsf zero_le_one (le_max_right _ _)).trans (h7.trans ?_)
    have := mul_le_mul_of_nonneg_right (le_max_right q₁ q₂) hH
    linarith

/-- Proposition 5.3: the initial entropy is forgotten up to a constant. -/
theorem forgets (inp : RelaxInputs) (hγ : 0 < γ) (hg : γ ≤ 1) (hb : Cutoff b) {P : GasFlow}
    (hP : ∀ n, Evolution (πN n) (Symmetric (πN n)) (P n) ∧
      ∀ f, Density (πN n) f → Symmetric (πN n) f → CutSolution γ b (fun t => P n t f)) : Forgets P := by
  obtain ⟨q,C,T,hq,hq1,hC,hT,hstep⟩ := semigroup_step inp hγ hg hb hP
  have h1q : 0 < 1-q := by linarith
  refine ⟨C/(1-q),fun ε hε _ => ?_⟩
  obtain ⟨j,hj⟩ := exists_pow_lt_of_lt_one hε hq1
  refine ⟨j*T,fun t ht ht0 n f hf hbf hsf => ?_⟩
  let _ := gas_probability n
  have hev := (hP n).1
  have hH : 0 ≤ H (πN n) f := H_nonneg hf
  have hpart : Part (πN n) f := ⟨hf.meas,hf.nonneg,hbf⟩
  have hit (i : ℕ) : H (πN n) (P n (i*T) f) ≤ q^i*H (πN n) f + C/(1-q) := by
    induction i with
    | zero =>
      rw [Nat.cast_zero,zero_mul,entropy_congr (hev.init f hf hsf),pow_zero,one_mul]
      have : 0 ≤ C/(1-q) := by positivity
      linarith
    | succ i ih =>
      have hiT : 0 ≤ (i:ℝ)*T := by positivity
      have h1 := hstep n _ (hev.density _ hiT f hf hsf) ((hev.act _ hiT).maps f hpart).bdd
        (hev.symmetry _ hiT f hf hsf)
      have h2 := entropy_congr (hev.restart (i*T) T hiT hT.le f hf hsf)
      rw [show ((i+1:ℕ):ℝ)*T = i*T+T by push_cast; ring,h2]
      have h3 := mul_le_mul_of_nonneg_left ih hq.le
      have h4 : q*(C/(1-q)) + C = C/(1-q) := by field_simp; ring
      rw [pow_succ]
      linarith
  have hjT : 0 ≤ (j:ℝ)*T := by positivity
  have h5 : H (πN n) (P n t f) ≤ H (πN n) (P n (j*T) f) := by
    have hts := sub_nonneg.mpr ht
    have hr := hev.restart (j*T) (t-j*T) hjT hts f hf hsf
    rw [add_sub_cancel] at hr
    rw [entropy_congr hr]
    exact (hev.act _ hts).entropy_le (hev.density _ hjT f hf hsf) ((hev.act _ hjT).maps f hpart).bdd
  have h6 := mul_le_mul_of_nonneg_right hj.le hH
  exact (h5.trans (hit j)).trans (by linarith)

/-- Theorem 5.1, from the spectral gap of the semigroup. -/
theorem relaxation_from_gap (inp : RelaxInputs) (hγ : 0 < γ) (hg : γ ≤ 1) (hb : Cutoff b)
    (hgap : ∀ P : GasFlow, (∀ n, Evolution (πN n) (Symmetric (πN n)) (P n) ∧
      ∀ f, Density (πN n) f → Symmetric (πN n) f → CutSolution γ b (fun t => P n t f)) → Spectral P) :
    ∃ c : ℝ, 0 < c ∧ Relaxation γ b c := by
  obtain ⟨P,hP⟩ := inp.semigroup γ b hγ.le hb
  exact relaxation_of_forgets (propagates inp.gas.collision hγ.le hb hP) (hgap P hP) (forgets inp hγ hg hb hP)

end KacRelaxation.Relax
