-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Proofs.CreateUniform
public import KacRelaxation.Proofs.CreateFinal
public import KacRelaxation.Proofs.Normalize

@[expose] public section
noncomputable section
open Real Set MeasureTheory Filter Topology InnerProductGeometry
open scoped ENNReal

namespace KacRelaxation.Create

variable {b : Kernel} {M₁ g₀ r₀ γ : ℝ}

lemma pair_swap (γ : ℝ) (b : Kernel) (ψ : ℝ → ℝ) (e : ℝ) (v w : V) :
    pairMean γ b ψ e w v = pairMean γ b ψ e v w := by
  have hm := angular_isometry (LinearIsometryEquiv.neg ℝ)
  have h := hm.integral_comp (LinearIsometryEquiv.neg ℝ : V ≃ₗᵢ[ℝ] V).toHomeomorph.measurableEmbedding
    (fun u => rate γ b w v u * pairChange ψ e w v u)
  unfold pairMean
  rw [← h]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  change rate γ b w v (-u) * pairChange ψ e w v (-u) = rate γ b v w u * pairChange ψ e v w u
  have h1 : rate γ b w v (-u) = rate γ b v w u := by
    unfold rate
    rw [norm_sub_rev w v,← neg_sub v w,angle_neg_neg]
  have h2 (z : V) : post w v z = post v w z := by
    unfold post
    rw [norm_sub_rev w v,add_comm w v]
  rw [h1]
  unfold pairChange
  rw [h2,h2,neg_neg]
  ring

/-- The pair inequality with the same constants for all kernels of the class. -/
theorem tame_povzner (h : CollisionGeometry) (hγ : 0 < γ) (hg : γ ≤ 1) (hM : 0 < M₁)
    (hg₀ : 0 < g₀) (hr₀ : 0 < r₀) :
    ∃ (c : ℝ) (K τ₀ : ℝ → ℝ), 0 < c ∧ (∀ ε, 0 < ε → 0 ≤ K ε) ∧ (∀ ε, 0 < ε → 0 < τ₀ ε) ∧
      ∀ b, Tame b M₁ g₀ r₀ → Povzner γ b c K τ₀ := by
  let s := γ/2
  have hs : 0 < s := by unfold s; linarith
  have hs1 : s ≤ 1 := by unfold s; linarith
  have hthr : ∀ ε : ℝ, ∃ A₀ B₀ : ℝ, 0 < ε → 32 ≤ B₀ ∧ 17*B₀ ≤ A₀ ∧
      (∀ Y, B₀ ≤ Y → 4*(24*Y*exp (-(2*Y/5)) + 2*(32*π/√Y/r₀)) ≤ ε) ∧
      ∀ ρ, A₀ ≤ ρ → 4*(3*quad s ρ*exp (-(ρ/5))*M₁) ≤ ε := by
    intro ε
    by_cases hε : 0 < ε
    · obtain ⟨A₀,B₀,h⟩ := thresholds hs hs1 M₁ r₀ hε
      exact ⟨A₀,B₀,fun _ => h⟩
    · exact ⟨0,0,fun h => absurd h hε⟩
  choose A₀ B₀ hAB using hthr
  let c := g₀/(8*(1+g₀))
  have hc : 0 < c := by unfold c; positivity
  let Y₀ := fun ε => (c+4*midRate s (B₀ ε))/ε
  let K := fun ε => 2*coldRate s (A₀ ε)*M₁ + c*(1+A₀ ε*M₁)*exp (A₀ ε/s) + c*(1+M₁) + (1+M₁)
  have hY₀ (ε : ℝ) (hε : 0 < ε) : 0 < Y₀ ε := by
    have := (hAB ε hε).1
    have : 0 < midRate s (B₀ ε) := by unfold midRate; positivity
    unfold Y₀; positivity
  have hK (ε : ℝ) (hε : 0 < ε) : 1+M₁ ≤ K ε := by
    obtain ⟨h1,h2,_⟩ := hAB ε hε
    have hA : 0 ≤ A₀ ε := by linarith
    have := quad_nonneg hs hA
    have h3 : 0 ≤ 2*coldRate s (A₀ ε)*M₁ := by unfold coldRate; positivity
    have h4 : 0 ≤ c*(1+A₀ ε*M₁)*exp (A₀ ε/s) := by positivity
    have h5 : 0 ≤ c*(1+M₁) := by positivity
    unfold K
    linarith
  refine ⟨c,K,fun ε => min 1 (1/(16*Y₀ ε)),hc,fun ε hε => by linarith [hK ε hε],
    fun ε hε => lt_min one_pos (by have := hY₀ ε hε; positivity),?_⟩
  intro b hb ε hε τ hτ hττ
  have hτ1 : τ ≤ 1 := hττ.trans (min_le_left _ _)
  have hY := hY₀ ε hε
  have hτY : 16*(Y₀ ε*τ) ≤ 1 := by
    have := hττ.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  obtain ⟨h1,h2,h3,h4⟩ := hAB ε hε
  refine ⟨output b s τ,output_nonneg hb.cut s τ,fun x e hx hxe => ?_,fun e he v w => ?_⟩
  · obtain ⟨a1,a2⟩ := output_bounds hb hM.le hs.le hs1 hτ hτ1 hx hxe
    refine ⟨a1,a2.trans ?_⟩
    have := (wt_pos s τ e).le
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hK ε hε) (sq_nonneg _)) this
  · have key (v w : V) (hvw : ‖w‖^2 ≤ ‖v‖^2) := ordered_pair (Y₀:=Y₀ ε) (K:=K ε) (c:=c) h hγ hg rfl
      hb hM hg₀ hr₀ hε h1 h2 h3 h4 rfl (by unfold Y₀; rw [← mul_div_assoc,mul_div_cancel_left₀ _ hε.ne']) rfl hτ hτ1 hτY he hvw
    rcases le_total (‖w‖^2) (‖v‖^2) with hvw | hvw
    · exact key v w hvw
    · rw [← pair_swap,add_comm]
      exact key w v hvw

lemma fraction_square {θ : ℝ} : fraction θ ≤ θ^2 := by
  have h1 := one_sub_sq_div_two_le_cos (x:=θ)
  have h2 := le_abs_self (cos θ)
  have h3 := sq_nonneg θ
  unfold fraction
  linarith

/-- All truncations of a profile kernel satisfy the kernel bounds with the same constants. -/
theorem profile_tame (hb : Profile b) : ∃ M₁ g₀ r₀ : ℝ, 0 < M₁ ∧ 0 < g₀ ∧ 0 < r₀ ∧
    ∀ m : ℕ, 1 ≤ m → Tame (truncate b m) M₁ g₀ r₀ := by
  have hcut {m : ℕ} (hm : 1 ≤ m) := truncated_cutoff hb hm
  obtain ⟨hba,b₀,hb₀,hanti,⟨c,C,hc,hC,hcomp⟩,_,hfin⟩ := hb
  let I := fun θ : ℝ => b₀ θ * θ^2 * sin θ
  have hsin {θ : ℝ} (hθ : θ ∈ Ioc 0 π) : 0 ≤ sin θ := sin_nonneg_of_nonneg_of_le_pi hθ.1.le hθ.2
  have hI0 : ∀ᵐ θ ∂volume.restrict (Ioc (0:ℝ) π), 0 ≤ I θ :=
    (ae_restrict_mem measurableSet_Ioc).mono fun θ hθ =>
      mul_nonneg (mul_nonneg (hb₀.2 θ ⟨hθ.1.le,hθ.2⟩) (sq_nonneg _)) (hsin hθ)
  have hIm : Measurable I := (hb₀.1.mul (measurable_id.pow_const 2)).mul measurable_sin
  have hI : IntegrableOn I (Ioc 0 π) := by
    refine ⟨hIm.aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_ofReal hI0]
    exact hfin
  let D := ∫ θ in Ioc 0 π, I θ
  have hD : 0 ≤ D := integral_nonneg_of_ae hI0
  have hint {m : ℕ} (hm : 1 ≤ m) :
      IntegrableOn (fun θ => truncate b m θ * (fraction θ * sin θ)) (Ioc 0 π) :=
    angle_part (hcut hm) fraction_meas fraction_abs
  let r := min 1 (c/C)
  refine ⟨C*D/2+1,effective (truncate b 1),r,by positivity,effective_pos (hcut le_rfl),
    lt_min one_pos (by positivity),fun m hm => ⟨hcut hm,?_,?_,?_⟩⟩
  · rw [← fraction_mean]
    have : (∫ θ in Ioc 0 π, truncate b m θ * (fraction θ * sin θ)) ≤ ∫ θ in Ioc 0 π, C * I θ := by
      refine setIntegral_mono_on (hint hm) (hI.const_mul C) measurableSet_Ioc fun θ hθ => ?_
      have h1 : truncate b m θ ≤ C * b₀ θ := (min_le_left _ _).trans (hcomp θ hθ).2
      have h2 : fraction θ * sin θ ≤ θ^2 * sin θ :=
        mul_le_mul_of_nonneg_right fraction_square (hsin hθ)
      refine (mul_le_mul h1 h2 (mul_nonneg (fraction_bounds θ).1 (hsin hθ))
        (mul_nonneg hC.le (hb₀.2 θ ⟨hθ.1.le,hθ.2⟩))).trans_eq ?_
      unfold I
      ring
    rw [integral_const_mul] at this
    unfold angleMean
    change _ ≤ C * D at this
    linarith
  · rw [← fraction_mean,← fraction_mean]
    refine div_le_div_of_nonneg_right (setIntegral_mono_on (hint le_rfl) (hint hm)
      measurableSet_Ioc fun θ hθ => ?_) zero_le_two
    refine mul_le_mul_of_nonneg_right (min_le_min le_rfl (by exact_mod_cast hm))
      (mul_nonneg (fraction_bounds θ).1 (hsin hθ))
  · refine ⟨fun θ => min (C * b₀ θ) m,(hb₀.1.const_mul C).min measurable_const,?_,?_⟩
    · intro θ hθ η hη hle
      exact min_le_min (mul_le_mul_of_nonneg_left (hanti hθ hη hle) hC.le) le_rfl
    · intro θ hθ
      have h0 := hb₀.2 θ ⟨hθ.1.le,hθ.2⟩
      have hm0 : (0:ℝ) ≤ m := Nat.cast_nonneg _
      have hr0 : 0 ≤ r := le_min zero_le_one (by positivity)
      refine ⟨le_min (by positivity) hm0,le_min ?_ ?_,min_le_min (hcomp θ hθ).2 le_rfl⟩
      · calc r * min (C * b₀ θ) m ≤ (c/C) * (C * b₀ θ) :=
              mul_le_mul (min_le_right _ _) (min_le_left _ _) (le_min (by positivity) hm0)
                (by positivity)
          _ = c * b₀ θ := by field_simp
          _ ≤ _ := (hcomp θ hθ).1
      · exact (mul_le_mul (min_le_left _ _) (min_le_right _ _) (le_min (by positivity) hm0)
          zero_le_one).trans_eq (one_mul _)

/-- Theorem 4.12 for kernels without cut-off. -/
theorem creation_profile (h : CollisionGeometry) (hγ : 0 < γ) (hg : γ ≤ 1) (hb : Profile b) :
    Creation γ b := by
  by_cases hc : Cutoff b
  · exact creation_cutoff h hγ hg hc
  obtain ⟨M₁,g₀,r₀,hM,hg₀,hr₀,ht⟩ := profile_tame hb
  obtain ⟨c,K,τ₀,hc₀,hK,hτ,hp⟩ := tame_povzner h hγ hg hM hg₀ hr₀
  refine creation_limit hγ hg hc₀ hK hτ (fun _ hb => cutoff_symmetry h hγ.le hb)
    (fun h => absurd h hc) ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  exact ⟨truncated_cutoff hb hm,hp _ (ht m hm)⟩

end KacRelaxation.Create
