-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.ClusterBound
public import KacRelaxation.Proofs.RelaxKernel
public import KacRelaxation.Proofs.FastAverage
public import KacRelaxation.Proofs.GasMain

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal

namespace KacRelaxation.Relax

open Fast Tightening
open Sphere (Boxed)
open Peel (Data readout eligible)
open Crowd (crowd)
variable {n : ℕ} {γ a m B d : ℝ} {b : Kernel} {F : ℝ → Gas n → ℝ}

/-- What the steps of Section 5 use: the outside facts of Section 4 and the solution semigroup, which is proved in
GasSemigroup. -/
structure RelaxInputs : Prop where
  gas : GasInputs
  semigroup : BoundedSemigroup

/-- A version in given bounds that is invariant under permutations for each state. -/
lemma good_version {f : Gas n → ℝ} (hf : Density (πN n) f) (hs : Symmetric (πN n) f) (hd : 0 < d)
    (hdB : d ≤ B) (h0 : ∀ᵐ v ∂πN n, d ≤ f v) (h1 : ∀ᵐ v ∂πN n, f v ≤ B) :
    ∃ g : Gas n → ℝ, Measurable g ∧ (∀ v, d ≤ g v ∧ g v ≤ B) ∧ Peel.invariant g ∧ g =ᵐ[πN n] f := by
  have hB : 0 < B := hd.trans_le hdB
  have hN : 0 < Count n := by unfold Count; positivity
  have hcap : Capped (πN n) f (log B/Count n) := h1.mono fun v hv => by
    rw [div_mul_cancel₀ _ hN.ne',exp_log hB]; exact hv
  obtain ⟨g,hg,_,hgs,hge⟩ := Peel.symmetric_version hf hs hcap
  refine ⟨fun v => max d (min B (g v)),measurable_const.max (measurable_const.min hg.meas),
    fun v => ⟨le_max_left _ _,max_le hdB (min_le_left _ _)⟩,fun e v => by dsimp only; rw [hgs e v],?_⟩
  filter_upwards [hge,h0,h1] with v h2 h3 h4
  rw [h2,min_eq_right h4,max_eq_right h3]

/-- The time step for such versions. -/
lemma good_family (h : CollisionGeometry) (hb : Cutoff b) (hγ : 0 ≤ γ) (hF : CutSolution γ b F)
    (hd : 0 < d) (hdB : d ≤ B) (h0 : ∀ᵐ v ∂πN n, d ≤ F 0 v) (h1 : ∀ᵐ v ∂πN n, F 0 v ≤ B) :
    ∃ (f : ℝ → Gas n → ℝ) (R : ℝ), 0 ≤ R ∧ (∀ t, Measurable (f t)) ∧
      (∀ t v, d ≤ f t v ∧ f t v ≤ B) ∧ (∀ t, Peel.invariant (f t)) ∧ (∀ t, 0 ≤ t → f t =ᵐ[πN n] F t) ∧
      ∀ s t, 0 ≤ s → s ≤ t → (∀ᵐ v ∂πN n, |f t v - f s v| ≤ R*(t-s)) ∧
        ∀ᵐ v ∂πN n, |f t v - f s v - (t-s)*gasGenerator γ b (f t) v| ≤ R*(t-s)^2 := by
  obtain ⟨f₁,R,hR,_,_,hf₁,hst⟩ := time_step h hb hγ hF hd hdB h0 h1
  have hver (t : ℝ) := by
    have ht : 0 ≤ max t 0 := le_max_right _ _
    obtain ⟨k1,k2⟩ := keep_bounds h hb hγ hF hd (hd.le.trans hdB) h0 h1 (max t 0) ht
    exact good_version (hF.1.1 _ ht) (cutoff_symmetry h hγ hb n F hF _ ht) hd hdB k1 k2
  choose f p1 p2 p3 p4 using hver
  have p5 (t : ℝ) (ht : 0 ≤ t) : f t =ᵐ[πN n] F t := by have := p4 t; rwa [max_eq_left ht] at this
  refine ⟨f,R,hR,p1,p2,p3,p5,fun s t hs hst' => ?_⟩
  have e1 := (p5 s hs).trans (hf₁ s hs).symm
  have e2 := (p5 t (hs.trans hst')).trans (hf₁ t (hs.trans hst')).symm
  have e3 := generator_ae (γ:=γ) (b:=b) h e2
  obtain ⟨q1,q2⟩ := hst s t hs hst'
  constructor
  · filter_upwards [e1,e2,q1] with v h1 h2 h3; rw [h1,h2]; exact h3
  · filter_upwards [e1,e2,e3,q2] with v h1 h2 h3 h4; rw [h1,h2,h3]; exact h4

/-- The budget of a density on a thin shell. -/
lemma lift_budget {δ K₂ C₀ h l : ℝ} {f : Gas n → ℝ} (hdir : Direction) (hK₂ : 0 < K₂)
    (hK₂' : (∫⁻ z, ENNReal.ofReal (‖z‖^2) ∂normal) ≤ ENNReal.ofReal K₂) (hl : 1 ≤ l) (hC : 1 ≤ C₀)
    (hh : 0 ≤ h) (hδ1 : δ ≤ 1) (hpos : free n (shell n δ) ≠ 0)
    (hR : ∀ J : Finset (Idx n), 2*J.card ≤ n+8 → ∀ x, hide l J (ref n δ) x ≤ ENNReal.ofReal C₀)
    (hfm : Measurable f) (hfB : ∀ v, f v ≤ B) (hmass : (∫⁻ v, ENNReal.ofReal (f v) ∂πN n) = 1)
    (hent : (∫⁻ v, rel (ENNReal.ofReal (f v)) 1 ∂πN n) ≤ ENNReal.ofReal h) :
    Budget l (Fast.lift (n:=n) δ f) (8*(h+log C₀+1)+2*K₂) := by
  obtain ⟨hBf,hGB⟩ := lift_finite (n:=n) hpos hfB
  let B' := ENNReal.ofReal B * (free n (shell n δ))⁻¹ + (free n (shell n δ))⁻¹
  have hB' : B' ≠ ∞ := ENNReal.add_ne_top.mpr ⟨hBf,ENNReal.inv_ne_top.mpr hpos⟩
  refine budget_of_reference hK₂ hK₂' hl (lift_meas δ hfm) (ref_meas n δ) hB'
    (fun y => (hGB y).trans le_self_add) (fun y => (ref_le y).trans le_add_self) hC hh hR
    ((lift_mean hdir hpos hfm.ennreal_ofReal).trans hmass).le (lift_contained hδ1) (fun y hy => ?_) ?_
  · by_contra hn
    have h0 : ref n δ y = 0 := by
      by_contra h0; exact hn (shell_energy hδ1 (ref_ne h0))
    apply hy
    unfold Fast.lift
    rw [h0,mul_zero,rel_self]
  · rw [lift_entropy hdir hpos hfm]; exact hent

lemma production_congr (h : CollisionGeometry) {f g : Gas n → ℝ} (he : f =ᵐ[πN n] g) :
    gasD γ b f = gasD γ b g := by
  let _ := angle_probability
  unfold gasD
  congr 1
  have h1 := Measure.ae_ae_of_ae_prod (both_gas_states h (Fin.zero_ne_one (n:=n)) he)
  refine lintegral_congr_ae (h1.mono fun v hv => lintegral_congr_ae (hv.mono fun u hu => ?_))
  dsimp only
  rw [hu.1,hu.2]

/-- The entropy after a fixed time, for many particles and densities with a positive lower bound. -/
theorem one_step (inp : RelaxInputs) (hγ : 0 < γ) (hg : γ ≤ 1) (hb : Cutoff b) :
    ∃ Q C T : ℝ, 0 < Q ∧ 0 < C ∧ 0 < T ∧ ∀ n, 38 ≤ n → ∀ F : ℝ → Gas n → ℝ, CutSolution γ b F →
      Bdd (πN n) (F 0) → (∃ d, 0 < d ∧ ∀ᵐ v ∂πN n, d ≤ F 0 v) →
      H (πN n) (F T) ≤ Q*(H (πN n) (F 0) - H (πN n) (F T)) + H (πN n) (F 0)/2 + C := by
  have hgeo := inp.gas.collision
  obtain ⟨P,hP⟩ := inp.semigroup γ b hγ.le hb
  have hprop := propagates hgeo hγ.le hb hP
  obtain ⟨hang,⟨a₀,m₀,hlow⟩,U,hup⟩ := id hb
  obtain ⟨C₀,hC₀,href⟩ := reference_bounded local_limit
  obtain ⟨A,r₀,c,l₀,S₀,κ,K,K₂,hrates⟩ := choose_rates (U:=U) inp.gas.collision hγ hg hlow.1 hlow.2.2.1 hC₀
  have k := hrates b hang hlow hup
  obtain ⟨Ch,hCh,hhom⟩ := Peel.homogeneous inp.gas.triple (fun n hn => (inp.gas.heat n hn).1)
    (weighted_triples inp.gas.heat)
  obtain ⟨C₂,hC₂,hratio⟩ := Tell.ratio_lower Tell.stirling_gamma
  obtain ⟨C₅,hC₅,htold⟩ := Tell.told_entropy direction_law Tell.normal_tilt hC₂
  obtain ⟨CF,hCF,hfour⟩ := fourth_of_fixed hγ.le inp.gas.quartets (quartet_geometry hγ.le)
    (inp.gas.fixed hγ.le hg hlow.1 hlow.2.1 hlow.2.2.1)
  obtain ⟨C₄,T₁,hC₄,hT₁,hmom⟩ := Near.fourth_moment hgeo hγ hg hb
  let Z := |meanConst γ A r₀ c κ K K₂ C₀|
  let Db := budgetOf C₀ K₂
  have hlog : 0 ≤ log C₀ := log_nonneg hC₀
  have hK₂ := k.hK₂
  have hDb : 0 < Db := by change 0 < 8*(log C₀+1)+2*K₂+8; positivity
  -- the choice of the level
  obtain ⟨L,hL1,hL2,hL3,hL4,hL5,hL6⟩ : ∃ L : ℝ, 1 ≤ L ∧ 1/L ≤ (1/2)^16 ∧ 2*(|l₀|+1) ≤ L ∧
      (48+C₄)/L^2 ≤ 1/16 ∧ 2*C₅*(Z*((L/2)^(-(γ/2))+(L/2)^(-(1:ℝ)))) ≤ 1/16 ∧ 2*C₅*Db/L ≤ 1/16 := by
    have t0 : Tendsto (fun L : ℝ => L/2) atTop atTop := tendsto_id.atTop_div_const two_pos
    have t1 : Tendsto (fun L : ℝ => 1/L) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    have t2 : Tendsto (fun L : ℝ => (48+C₄)/L^2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)
    have t3 : Tendsto (fun L : ℝ => 2*C₅*(Z*((L/2)^(-(γ/2))+(L/2)^(-(1:ℝ))))) atTop (𝓝 0) := by
      have h1 := ((tendsto_rpow_neg_atTop (show 0 < γ/2 by linarith)).comp t0).add
        ((tendsto_rpow_neg_atTop (show (0:ℝ) < 1 by norm_num)).comp t0)
      have h2 := (h1.const_mul Z).const_mul (2*C₅)
      simpa [Function.comp_def] using h2
    have t4 : Tendsto (fun L : ℝ => 2*C₅*Db/L) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    exact ((eventually_ge_atTop 1).and ((t1.eventually_le_const (by positivity)).and
      ((eventually_ge_atTop _).and ((t2.eventually_le_const (by norm_num)).and
        ((t3.eventually_le_const (by norm_num)).and (t4.eventually_le_const (by norm_num))))))).exists
  have hL0 : 0 < L := by linarith
  let a := 1/L^2
  have ha : 0 < a := by positivity
  have ha1 : a ≤ 1 := by unfold a; rw [div_le_one (by positivity)]; exact one_le_pow₀ hL1
  let σ := 1/L
  have hσ : 0 < σ := by positivity
  let C₁ := 4*Ch
  have hC₁ : 0 < C₁ := by unfold C₁; linarith
  let ε := 1/(80*(1+64*C₁/a))
  have hε : 0 < ε := by positivity
  obtain ⟨T₂,ρ,hT₂,hρ,hρ1,hnear⟩ := Near.near_small hgeo hγ hg hb hε
  let r := ρ/2
  have hr : 0 < r := by positivity
  have hr1 : r ≤ 1 := by unfold r; linarith
  let T₀ := max T₁ T₂
  have hT₀ : 0 < T₀ := lt_max_of_lt_left hT₁
  let Q := 32*C₁/(a*r^γ)*(2*CF)
  have hrγ : 0 < r^γ := rpow_pos_of_pos hr _
  have hQ : 0 < Q := by have : 0 < CF := by linarith
                        positivity
  refine ⟨Q,2*C₅*(σ*Db+2)+8+1,T₀+1,hQ,by positivity,by positivity,?_⟩
  intro n hn F hF hBdd ⟨d,hd,hd0⟩
  let _ := gas_probability n
  have hN : 0 < Count n := by unfold Count; positivity
  have hn2 : 2 ≤ n := by omega
  obtain ⟨B₀,hB₀⟩ := hBdd
  have hdB : d ≤ B₀ := by
    obtain ⟨v,h1,h2⟩ := (hB₀.and hd0).exists; exact h2.trans h1
  have hB : 0 < B₀ := hd.trans_le hdB
  obtain ⟨f,R₁,hR0,hfm,hfb,hfs,hfF,hstep⟩ := good_family hgeo hb hγ.le hF hd hdB hd0 hB₀
  have hbox (s) : Boxed (f s) B₀ := ⟨hfm s,fun v => ⟨hd.le.trans (hfb s v).1,(hfb s v).2⟩⟩
  -- a level without particles exactly on it
  obtain ⟨l,hl,hls⟩ := level_generic n (show L/2 < L by linarith)
  have hl48 := k.hl₀
  have hl0a : |l₀| = l₀ := abs_of_nonneg (by linarith)
  rw [hl0a] at hL3
  have hll : l₀ ≤ l := by linarith [hl.1]
  have hl0 : 0 < l := by linarith
  have hal : a*l ≤ σ := by
    have h1 : a*L = σ := by unfold a σ; field_simp
    rw [← h1]; exact mul_le_mul_of_nonneg_left hl.2.le ha.le
  -- the thin shells
  obtain ⟨δ₀,hδ₀,hsh⟩ := href n (by omega)
  have hFB : 0 ≤ 2*(Count n)^2*fluxBound n γ d A B₀ C₀ := by
    have h1 := topRate_nonneg (n:=n) (γ:=γ) k.hA0
    have h2 : 0 ≤ logBound d B₀ C₀ := logBound_nonneg hC₀
    unfold fluxBound; positivity
  let δ₁ := min (min δ₀ 1) (1/(2*(Count n)^2*fluxBound n γ d A B₀ C₀+1))
  have hδ₁ : 0 < δ₁ := by positivity
  let δ := fun k : ℕ => δ₁/((k:ℝ)+1)
  have hδp (k : ℕ) : 0 < δ k := by unfold δ; positivity
  have hδl (k : ℕ) : δ k ≤ δ₁ := div_le_self hδ₁.le (by linarith [k.cast_nonneg (α:=ℝ)])
  have hδ1 (k : ℕ) : δ k ≤ 1 := (hδl k).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hδδ (k : ℕ) : δ k ≤ δ₀ := (hδl k).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hδs (k : ℕ) : δ k*(2*(Count n)^2*fluxBound n γ d A B₀ C₀) ≤ 1 := by
    have h1 : δ k ≤ 1/(2*(Count n)^2*fluxBound n γ d A B₀ C₀+1) := (hδl k).trans (min_le_right _ _)
    rw [le_div_iff₀ (by linarith)] at h1
    linarith [hδp k]
  have hδ0 : Tendsto δ atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).const_mul δ₁
    rw [mul_zero] at this
    exact this.congr fun k => by unfold δ; ring
  have hpos (k : ℕ) := (hsh (δ k) (hδp k) (hδδ k)).1
  have hR (k : ℕ) := (hsh (δ k) (hδp k) (hδδ k)).2
  let H₀ := H (πN n) (F 0)
  let h := H (πN n) (F T₀)
  have hent0 {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) := cutoff_entropy hgeo hb hγ.le hF hB hB₀ hs hst
  have hh : 0 ≤ h := H_nonneg (hF.1.1 T₀ hT₀.le)
  have hhH : h ≤ H₀ := hent0 le_rfl hT₀.le
  have hH₀ : 0 ≤ H₀ := hh.trans hhH
  have hdens (s : ℝ) (hs : 0 ≤ s) : Density (πN n) (f s) := ⟨hfm s,ae_of_all _ fun v => (hbox s).bound v |>.1,
    (integral_congr_ae (hfF s hs)).trans (hF.1.1 s hs).mass⟩
  have hmass (s : ℝ) (hs : T₀ ≤ s) : (∫⁻ v, ENNReal.ofReal (f s v) ∂πN n) = 1 := by
    have hd' := hdens s (hT₀.le.trans hs)
    rw [← ofReal_integral_eq_lintegral_ofReal (density_integrable hd') hd'.nonneg,hd'.mass,ENNReal.ofReal_one]
  have hent (s : ℝ) (hs : T₀ ≤ s) : (∫⁻ v, rel (ENNReal.ofReal (f s v)) 1 ∂πN n) ≤ ENNReal.ofReal h := by
    rw [entropy_sphere (hF.1.1 s (hT₀.le.trans hs)) hd (hfm s) (fun v => (hfb s v).1)
      (fun v => (hfb s v).2) (hfF s (hT₀.le.trans hs))]
    exact ENNReal.ofReal_le_ofReal (hent0 hT₀.le hs)
  have hstep' : ∀ s u, 0 ≤ s → s ≤ u → (∀ᵐ v ∂πN n, |f u v - f s v| ≤ R₁*(u-s)) ∧
      ∀ᵐ v ∂πN n, |f u v - f s v - (u-s)*gasGenerator γ (atZero b) (f u) v| ≤ R₁*(u-s)^2 := by
    rw [atZero_generator hgeo hγ b n]; exact hstep
  have avg (i : ℕ) := shell_average inp.gas.collision k (hδp i) (hδ1 i) (hpos i) (hR i) (hδs i) hd hfm hfb hT₀.le hh
    hR0 hmass hent hstep' hll
  let D := 8*(h+log C₀+1)+2*K₂
  have hD0 : 0 ≤ D := by positivity
  have hDD : D ≤ Db*(H₀+1) := by
    change 8*(h+log C₀+1)+2*K₂ ≤ (8*(log C₀+1)+2*K₂+8)*(H₀+1)
    have : 0 ≤ (8*log C₀+8+2*K₂)*H₀ := by positivity
    nlinarith
  have hbud (s : ℝ) (hs : T₀ ≤ s) (i : ℕ) : Budget l (Fast.lift (n:=n) (δ i) (f s)) D :=
    lift_budget direction_law k.hK₂ k.hK₂' (by linarith) hC₀ hh (hδ1 i) (hpos i)
      (hR i l (hl48.trans hll)) (hfm s) (fun v => (hfb s v).2) (hmass s hs) (hent s hs)
  -- the records of the told sets
  have hrecs (s : ℝ) : ∀ T : Finset (Idx n), ∃ M R, eligible T → 16*T.card ≤ n+2 →
      Tell.Record a C₁ C₂ d B₀ (f s) T M R := fun T => by
    by_cases hT : eligible T ∧ 16*T.card ≤ n+2
    · obtain ⟨M,R,hr⟩ := Tell.make_record inp.gas.triple hCh hhom inp.gas.projection Tell.normal_density Tell.normal_tilt
        hn2 hratio ha.le ha1 (hbox s) (fun v => (hfb s v).1) (hfs s) hT.1 hT.2
      exact ⟨M,R,fun _ _ => hr⟩
    · exact ⟨fun _ => 0,fun _ => 0,fun h1 h2 => absurd ⟨h1,h2⟩ hT⟩
  let Λ := fun s : ℝ => liminf (fun i => ENNReal.ofReal (level l (δ i) (f (max T₀ s)))) atTop
  let G₁ := H₀/8 + 2*C₅*(σ*D+2) + 8
  have hG₁ : 0 ≤ G₁ := by positivity
  -- one time
  have point (s : ℝ) (hs : T₀ ≤ s) : ENNReal.ofReal (H (πN n) (F s)) ≤ ENNReal.ofReal G₁ +
      (ENNReal.ofReal (2*C₅)*Λ s + ENNReal.ofReal (Q*Count n)*gasD γ (step a₀ m₀) (F s)) := by
    have hs0 : 0 ≤ s := hT₀.le.trans hs
    have hC5 : ENNReal.ofReal (2*C₅) ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    have hQN : ENNReal.ofReal (Q*Count n) ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    by_cases hD1 : gasD γ (step a₀ m₀) (F s) = ∞
    · rw [hD1,ENNReal.mul_top hQN,add_top,add_top]; exact le_top
    by_cases hΛ : Λ s = ∞
    · rw [hΛ,ENNReal.mul_top hC5,top_add,add_top]; exact le_top
    have hms : max T₀ s = s := max_eq_right hs
    have hFs := hF.1.1 s hs0
    have hsym := cutoff_symmetry hgeo hγ.le hb n F hF s hs0
    have hsymf : Symmetric (πN n) (f s) := fun e => ae_of_all _ fun v => hfs s e v
    have hBf : Bdd (πN n) (f s) := ⟨B₀,ae_of_all _ fun v => (hfb s v).2⟩
    let D₁ := (gasD γ (step a₀ m₀) (F s)).toReal
    have hD₁ : 0 ≤ D₁ := ENNReal.toReal_nonneg
    have hcg : gasD γ (step a₀ m₀) (f s) = gasD γ (step a₀ m₀) (F s) := production_congr hgeo (hfF s hs0)
    have hfourth : (∫ v, meanWeight γ v*entropyField (f s) v ∂πN n) ≤ 2*(CF*D₁) := by
      refine fourth_mean hn2 (hdens s hs0) hBf hγ.le (by linarith) (by positivity) fun j hj => ?_
      have := hfour (step a₀ m₀) (step_profile hlow.1 hlow.2.1 hlow.2.2.1)
        (step_lower hlow.1 hlow.2.1 hlow.2.2.1) n hn2 (f s) (hdens s hs0) hsymf hBf (by rw [hcg]; exact hD1) j hj
      rwa [hcg] at this
    choose M R hrec using hrecs s
    -- the improbable events
    have hPs := hprop.2 n F (Or.inl ⟨hb,hF⟩) s hs0
    have hact := (hP n).1.act s hs0
    have hF0 := hF.1.1 0 le_rfl
    have hbd0 : Bdd (πN n) (F 0) := ⟨B₀,hB₀⟩
    have heta (φ : Gas n → ℝ) : (∫ v, φ v*eta (f s v) ∂πN n) = ∫ v, φ v*eta (P n s (F 0) v) ∂πN n :=
      integral_congr_ae (((hfF s hs0).trans hPs).mono fun v hv => by dsimp only; rw [hv])
    have hsol (g : Gas n → ℝ) (h1 : Density (πN n) g) (h2 : Bdd (πN n) g) (h3 : Symmetric (πN n) g) :
        CutSolution γ b (fun t => P n t g) ∧ Bdd (πN n) (P n 0 g) := by
      refine ⟨(hP n).2 g h1 h3,?_⟩
      obtain ⟨q,hq⟩ := h2
      exact ⟨q,(((hP n).1.init g h1 h3).and hq).mono fun v hv => by rw [hv.1]; exact hv.2⟩
    have hX : (∫ v, (crowd n r ((n+3)/2)).indicator (fun w => eta (f s w)) v ∂πN n) ≤ 5*ε*H₀ := by
      let φ : Gas n → ℝ := (crowd n r ((n+3)/2)).indicator 1
      have hφm : Measurable φ := measurable_one.indicator (Crowd.crowd_meas r _)
      have hφ0 (v) : 0 ≤ φ v := indicator_nonneg (fun _ _ => zero_le_one) v
      have hφ1 (v) : φ v ≤ 1 := indicator_le_self' (fun _ _ => zero_le_one) v
      have e1 : (∫ v, (crowd n r ((n+3)/2)).indicator (fun w => eta (f s w)) v ∂πN n) =
          ∫ v, φ v*eta (f s v) ∂πN n := by
        refine integral_congr_ae (ae_of_all _ fun v => ?_)
        dsimp only [φ]
        by_cases hv : v ∈ crowd n r ((n+3)/2)
        · rw [indicator_of_mem hv,indicator_of_mem hv]; simp
        · rw [indicator_of_notMem hv,indicator_of_notMem hv,zero_mul]
      rw [e1,heta φ]
      refine Crowd.move_weight hact hφm hφ0 hφ1 (by positivity) (fun g h1 h2 h3 => ?_) hF0 hbd0 hF.2
      obtain ⟨k1,k2⟩ := hsol g h1 h2 h3
      have k3 := hnear n _ k1 k2 s ((le_max_right _ _).trans hs)
      have k4 : 2*r = ρ := by unfold r; ring
      refine Crowd.crowd_mean (r:=r) (k1.1.1 s hs0) (cutoff_symmetry hgeo hγ.le hb n _ k1 s hs0)
        (by omega) (by omega) ?_ hε.le
      rw [k4]; exact k3
    have hXe : (∫ v, Tell.excessive a v*eta (f s v) ∂πN n) ≤ a*(48+C₄)*H₀ := by
      have hsh (T : Finset (Idx n)) (v : Gas n) := Tell.share_nonneg ha.le T v
      have hle (v : Gas n) : (∑ T, Tell.share a T v) ≤ 1 := by
        rw [← Tell.told_sum a v]; exact Finset.sum_le_sum fun T _ => Tell.share_le ha.le T v
      have hexm : Measurable (Tell.excessive (n:=n) a) := by
        unfold Tell.excessive
        exact measurable_const.sub (Finset.measurable_fun_sum _ fun T _ => Tell.share_meas a T)
      have hφ0 (v : Gas n) : 0 ≤ Tell.excessive a v := by unfold Tell.excessive; linarith [hle v]
      have hφ1 (v : Gas n) : Tell.excessive a v ≤ 1 := by
        unfold Tell.excessive
        linarith [Finset.sum_nonneg fun T (_ : T ∈ Finset.univ) => hsh T v]
      rw [heta]
      refine Crowd.move_weight hact hexm hφ0 hφ1 (by positivity) (fun g h1 h2 h3 => ?_) hF0 hbd0 hF.2
      obtain ⟨k1,k2⟩ := hsol g h1 h2 h3
      have hg' := k1.1.1 s hs0
      have hgi := density_integrable hg'
      have i4 (j : Idx n) := Near.fourth_int hg' j
      have i5 : Integrable (fun v => a*(48*P n s g v + (Count n)⁻¹*∑ j, ‖v j‖^4*P n s g v)) (πN n) :=
        ((hgi.const_mul 48).add ((integrable_finsetSum _ fun j _ => i4 j).const_mul _)).const_mul a
      refine (integral_mono_ae (Peel.weight_int hgi hexm (B:=1) (ae_of_all _ fun v => by
        rw [abs_of_nonneg (hφ0 v)]; exact hφ1 v)) i5 ?_).trans ?_
      · filter_upwards [gas_shell n,hg'.nonneg] with v hv hv0
        have := mul_le_mul_of_nonneg_right (Crowd.excessive_bound ha.le v hv.1).2.2 hv0
        refine this.trans (le_of_eq ?_)
        rw [← Finset.sum_mul]; ring
      · rw [integral_const_mul,integral_add (hgi.const_mul 48) ((integrable_finsetSum _ fun j _ => i4 j).const_mul _),
          integral_const_mul,integral_const_mul,integral_finsetSum _ fun j _ => i4 j,hg'.mass]
        have q1 : (∑ j : Idx n, ∫ v, ‖v j‖^4*P n s g v ∂πN n) ≤ Count n*C₄ := by
          refine (Finset.sum_le_sum fun j _ => hmom n _ k1 k2 s ((le_max_left _ _).trans hs) j).trans_eq ?_
          rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
        have q2 : (Count n)⁻¹*(∑ j : Idx n, ∫ v, ‖v j‖^4*P n s g v ∂πN n) ≤ C₄ := by
          rw [inv_mul_eq_div,div_le_iff₀ hN]; linarith
        exact mul_le_mul_of_nonneg_left (by linarith) ha.le
    have hreal : H (πN n) (F s) ≤ G₁ + 2*C₅*(Λ s).toReal + Q*Count n*D₁ := by
      refine le_of_forall_pos_le_add fun η hη => ?_
      let K' := (Λ s).toReal + η/(2*C₅)
      have hη' : 0 < η/(2*C₅) := by positivity
      have hfreq : ∃ᶠ i in atTop, level l (δ i) (f s) ≤ K' := by
        have h1 : Λ s < ENNReal.ofReal K' := by
          rw [← ENNReal.ofReal_toReal hΛ]
          exact (ENNReal.ofReal_lt_ofReal_iff (by have := ENNReal.toReal_nonneg (a:=Λ s); positivity)).mpr
            (by unfold K'; linarith)
        have h2 : ∃ᶠ i in atTop, ENNReal.ofReal (level l (δ i) (f (max T₀ s))) < ENNReal.ofReal K' :=
          frequently_lt_of_liminf_lt (by isBoundedDefault) h1
        rw [hms] at h2
        exact h2.mono fun i hi => (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg).mp hi |>.le
      have hY := htold n a l σ d B₀ D K' C₁ (f s) (F s) ha.le ha1 hl0 hσ hL2 hal hd (hbox s)
        (fun v => (hfb s v).1) hFs (hfF s hs0) hD0 M R hrec δ (fun i => ⟨hδp i,hδ1 i⟩) hδ0 hpos hls
        (hbud s hs) hfreq
      have hst := Crowd.state_bound hγ hg hr hr1 ha ha1 hn inp.gas.triple hC₁.le (hbox s) (hfs s)
        (hdens s hs0) hrec hY hfourth
      have e1 : H (πN n) (f s) = H (πN n) (F s) := entropy_congr (hfF s hs0)
      rw [e1] at hst
      have c1 : (1+64*C₁/a)*(5*ε*H₀) = H₀/16 := by
        have h1 : 0 < 1+64*C₁/a := by positivity
        have h2 : (1+64*C₁/a)*(5*ε) = 1/16 := by unfold ε; field_simp; norm_num
        calc _ = ((1+64*C₁/a)*(5*ε))*H₀ := by ring
          _ = _ := by rw [h2]; ring
      have c2 := mul_le_mul_of_nonneg_left hX (show 0 ≤ 1+64*C₁/a by positivity)
      rw [c1] at c2
      have c3 : a*(48+C₄)*H₀ ≤ H₀/16 := by
        have h1 : a*(48+C₄) ≤ 1/16 := by
          have : a*(48+C₄) = (48+C₄)/L^2 := by unfold a; ring
          rw [this]; exact hL4
        have := mul_le_mul_of_nonneg_right h1 hH₀
        linarith
      have c4 : 2*C₅*K' = 2*C₅*(Λ s).toReal + η := by unfold K'; field_simp
      have c5 : 32*C₁/(a*r^γ)*(Count n*(2*(CF*D₁))) = Q*Count n*D₁ := by unfold Q; ring
      rw [c5] at hst
      change _ ≤ H₀/8 + 2*C₅*(σ*D+2) + 8 + _ + _ + _
      linarith
    have hC50 : 0 ≤ 2*C₅ := by positivity
    have hQ0 : 0 ≤ Q*Count n := by positivity
    calc ENNReal.ofReal (H (πN n) (F s)) ≤ ENNReal.ofReal (G₁ + 2*C₅*(Λ s).toReal + Q*Count n*D₁) :=
          ENNReal.ofReal_le_ofReal hreal
      _ = _ := by
          have hΛ0 : 0 ≤ (Λ s).toReal := ENNReal.toReal_nonneg
          rw [ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_add hG₁ (by positivity),
            ENNReal.ofReal_mul hC50,ENNReal.ofReal_mul hQ0,ENNReal.ofReal_toReal hΛ,ENNReal.ofReal_toReal hD1,
            add_assoc]
  -- the mean over one unit of time
  let u₁ := H (πN n) (F (T₀+1))
  have hu₁ : 0 ≤ u₁ := H_nonneg (hF.1.1 _ (by linarith))
  have hu1h : u₁ ≤ h := hent0 hT₀.le (by linarith)
  have hLm (i : ℕ) : Measurable (fun s => ENNReal.ofReal (level l (δ i) (f (max T₀ s)))) := by
    have h1 := ((avg i).1 l hll).comp_continuous (continuous_const.max continuous_id) (fun s => le_max_left T₀ s)
    exact h1.measurable.ennreal_ofReal
  have hΛm : Measurable Λ := Measurable.liminf hLm
  let Zb := Z*(l^(-(γ/2))+l^(-(1:ℝ)))*(h+1)
  have hlp : 0 ≤ l^(-(γ/2))+l^(-(1:ℝ)) := by positivity
  have hΛi : (∫⁻ s in Icc T₀ (T₀+1), Λ s) ≤ ENNReal.ofReal Zb := by
    refine (lintegral_liminf_le hLm).trans (liminf_le_of_le (by isBoundedDefault) fun y hy => ?_)
    obtain ⟨i,hi⟩ := hy.exists
    refine hi.trans ?_
    have hc := ((avg i).1 l hll).mono (fun s (hs : s ∈ Icc T₀ (T₀+1)) => hs.1)
    have e1 : (∫⁻ s in Icc T₀ (T₀+1), ENNReal.ofReal (level l (δ i) (f (max T₀ s)))) =
        ∫⁻ s in Icc T₀ (T₀+1), ENNReal.ofReal (level l (δ i) (f s)) :=
      setLIntegral_congr_fun measurableSet_Icc fun s hs => by rw [max_eq_right hs.1]
    rw [e1,← ofReal_integral_eq_lintegral_ofReal hc.integrableOn_Icc
      (ae_of_all _ fun s => ENNReal.toReal_nonneg),integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith)]
    refine ENNReal.ofReal_le_ofReal ((avg i).2.trans ?_)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hlp) (by linarith)
  have hloss : (∫⁻ s in Icc T₀ (T₀+1), gasD γ (step a₀ m₀) (F s)) ≤ ENNReal.ofReal ((h-u₁)/Count n) := by
    have h1 := entropy_loss hgeo hγ.le hb hlow hF hB hB₀ T₀ (T₀+1) hT₀.le (by linarith)
    have h2 : ENNReal.ofReal (h/Count n) = ENNReal.ofReal (u₁/Count n) + ENNReal.ofReal ((h-u₁)/Count n) := by
      rw [← ENNReal.ofReal_add (by positivity) (div_nonneg (by linarith) hN.le)]; congr 1; ring
    change ENNReal.ofReal (u₁/Count n) + _ ≤ ENNReal.ofReal (h/Count n) at h1
    rw [h2] at h1
    exact (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).mp h1
  have hall : ENNReal.ofReal u₁ ≤ ENNReal.ofReal G₁ + (ENNReal.ofReal (2*C₅)*ENNReal.ofReal Zb +
      ENNReal.ofReal (Q*Count n)*ENNReal.ofReal ((h-u₁)/Count n)) := by
    have hvol : volume (Icc T₀ (T₀+1)) = 1 := by rw [Real.volume_Icc]; simp
    calc ENNReal.ofReal u₁ = ∫⁻ _s in Icc T₀ (T₀+1), ENNReal.ofReal u₁ := by
          rw [setLIntegral_const,hvol,mul_one]
      _ ≤ ∫⁻ s in Icc T₀ (T₀+1), (ENNReal.ofReal G₁ +
            (ENNReal.ofReal (2*C₅)*Λ s + ENNReal.ofReal (Q*Count n)*gasD γ (step a₀ m₀) (F s))) := by
          refine setLIntegral_mono' measurableSet_Icc fun s hs => ?_
          exact (ENNReal.ofReal_le_ofReal (hent0 (hT₀.le.trans hs.1) hs.2)).trans (point s hs.1)
      _ = ENNReal.ofReal G₁ + (ENNReal.ofReal (2*C₅)*(∫⁻ s in Icc T₀ (T₀+1), Λ s) +
            ENNReal.ofReal (Q*Count n)*∫⁻ s in Icc T₀ (T₀+1), gasD γ (step a₀ m₀) (F s)) := by
          rw [lintegral_add_left measurable_const,setLIntegral_const,hvol,mul_one,
            lintegral_add_left (hΛm.const_mul _),lintegral_const_mul _ hΛm,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ _ := add_le_add le_rfl (add_le_add (mul_le_mul' le_rfl hΛi) (mul_le_mul' le_rfl hloss))
  have hZb : 0 ≤ Zb := by have : 0 ≤ Z := abs_nonneg _
                          positivity
  have hdiff : 0 ≤ (h-u₁)/Count n := div_nonneg (by linarith) hN.le
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),← ENNReal.ofReal_add hG₁ (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hall
  have f1 : Q*Count n*((h-u₁)/Count n) = Q*(h-u₁) := by field_simp
  rw [f1] at hall
  have f2 : Q*(h-u₁) ≤ Q*(H₀-u₁) := mul_le_mul_of_nonneg_left (by linarith) hQ.le
  have f3 : 2*C₅*Zb ≤ (H₀+1)/16 := by
    have g1 : l^(-(γ/2))+l^(-(1:ℝ)) ≤ (L/2)^(-(γ/2))+(L/2)^(-(1:ℝ)) :=
      add_le_add (rpow_le_rpow_of_nonpos (by linarith) hl.1.le (by linarith))
        (rpow_le_rpow_of_nonpos (by linarith) hl.1.le (by norm_num))
    have g2 : Zb ≤ Z*((L/2)^(-(γ/2))+(L/2)^(-(1:ℝ)))*(H₀+1) :=
      mul_le_mul (mul_le_mul_of_nonneg_left g1 (abs_nonneg _)) (by linarith) (by linarith)
        (mul_nonneg (abs_nonneg _) (by positivity))
    have g3 := mul_le_mul_of_nonneg_left g2 (show 0 ≤ 2*C₅ by positivity)
    have g4 := mul_le_mul_of_nonneg_right hL5 (show 0 ≤ H₀+1 by linarith)
    linarith
  have f4 : 2*C₅*(σ*D) ≤ (H₀+1)/16 := by
    have g1 := mul_le_mul_of_nonneg_left hDD (show 0 ≤ 2*C₅*σ by positivity)
    have g2 : 2*C₅*σ*(Db*(H₀+1)) = (2*C₅*Db/L)*(H₀+1) := by unfold σ; ring
    rw [g2] at g1
    have g3 := mul_le_mul_of_nonneg_right hL6 (show 0 ≤ H₀+1 by linarith)
    linarith
  have f5 : 0 ≤ 2*C₅*(σ*Db) := by positivity
  change u₁ ≤ Q*(H₀-u₁)+H₀/2+(2*C₅*(σ*Db+2)+8+1)
  change u₁ ≤ (H₀/8 + 2*C₅*(σ*D+2) + 8) + _ at hall
  linarith

end KacRelaxation.Relax
