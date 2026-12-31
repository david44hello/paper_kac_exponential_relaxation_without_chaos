-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import KacRelaxation.Mixture

@[expose] public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace KacRelaxation

namespace Temp

private theorem jump_indices_ne (n : ℕ) : (0 : Idx n) ≠ 1 := by
  intro h
  have hh := congrArg Fin.val h
  change (0 : ℕ) = 1 % (n + 2) at hh
  rw [Nat.mod_eq_of_lt (by omega : 1 < n + 2)] at hh
  exact Nat.zero_ne_one hh

private theorem jump_factor (p : Temp) {n : ℕ} (hZ : 0 < p.Z n)
    (hp : ∀ x : ℝ, 0 < p.w x) (v : Walk n) (θ : ℝ) :
    ∃ C : ℝ, 0 < C ∧
      p.F n v = C * p.w (v 0) * p.w (v 1) ∧
      p.F n (turn 0 1 v θ) =
        C * p.w (turn 0 1 v θ 0) * p.w (turn 0 1 v θ 1) := by
  let s : Finset (Idx n) := Finset.univ.erase 0
  have h1 : (1 : Idx n) ∈ s :=
    Finset.mem_erase.mpr ⟨Ne.symm (jump_indices_ne n), Finset.mem_univ _⟩
  let c := fun u : Walk n => (∏ i ∈ s.erase 1, p.w (u i)) / p.Z n
  have hf (u : Walk n) :
      p.F n u = c u * p.w (u 0) * p.w (u 1) := by
    unfold F raw
    rw [← Finset.mul_prod_erase Finset.univ (fun i : Idx n => p.w (u i))
      (Finset.mem_univ (0 : Idx n))]
    change (p.w (u 0) * (∏ i ∈ s, p.w (u i))) / p.Z n = _
    rw [← Finset.mul_prod_erase s (fun i => p.w (u i)) h1]
    dsimp only [c]
    ring
  have hc : c (turn 0 1 v θ) = c v := by
    dsimp only [c]
    apply congrArg (fun z : ℝ => z / p.Z n)
    refine Finset.prod_congr rfl ?_
    intro i hi
    obtain ⟨hi1, his⟩ := Finset.mem_erase.mp hi
    have hi0 : i ≠ 0 := (Finset.mem_erase.mp his).1
    simp only [turn, Function.update_of_ne hi1, Function.update_of_ne hi0]
  refine ⟨c v, ?_, hf v, ?_⟩
  · dsimp only [c]
    exact div_pos (Finset.prod_pos fun i _ => hp (v i)) hZ
  · rw [hf (turn 0 1 v θ), hc]

private theorem jump_energy {n : ℕ} (v : Walk n) (θ : ℝ) :
    turn 0 1 v θ 0 ^ 2 + turn 0 1 v θ 1 ^ 2 =
      v 0 ^ 2 + v 1 ^ 2 := by
  simp only [turn, Function.update_of_ne (jump_indices_ne n),
    Function.update_self]
  calc
    _ = (sin θ ^ 2 + cos θ ^ 2) * (v 0 ^ 2 + v 1 ^ 2) := by ring
    _ = _ := by rw [Real.sin_sq_add_cos_sq, one_mul]

private theorem jump_remainder (p : Temp) (hp : ∀ x : ℝ, 0 < p.w x)
    (C x y : ℝ) :
    C * p.w x * p.w y -
        C * p.w x * p.w y * (p.posterior x + p.posterior y) =
      C * p.A ^ 2 * exp (-p.B * (x ^ 2 + y ^ 2)) - C * p.d ^ 2 := by
  calc
    _ = C * (p.w x - p.d) * (p.w y - p.d) - C * p.d ^ 2 := by
      have hx := (hp x).ne'
      have hy := (hp y).ne'
      unfold posterior
      field_simp <;> ring
    _ = _ := by
      rw [mul_add (-p.B) (x ^ 2) (y ^ 2), Real.exp_add]
      unfold w
      ring

private theorem jump_log_weight (p : Temp) (x : ℝ)
    (hd : 0 < p.d) (hlo : p.d ≤ p.w x) (hhi : p.w x ≤ 2) :
    -p.L ≤ log (p.w x) ∧ log (p.w x) ≤ p.L := by
  have hT : 0 < p.T := by linarith [p.large]
  have hs : 0 < √p.T := Real.sqrt_pos.2 hT
  have hsT : √p.T ≤ p.T := by
    nlinarith only [Real.sq_sqrt hT.le, sq_nonneg (√p.T - 1), p.large]
  constructor
  · refine le_trans ?_ (Real.log_le_log hd hlo)
    rw [L, d, Real.log_div hT.ne' p.hot.ne',
      Real.log_div p.hot.ne' hs.ne']
    linarith only [Real.log_le_log hs hsT]
  · refine le_trans (Real.log_le_log (hd.trans_le hlo) hhi) ?_
    unfold L
    apply Real.log_le_log (by norm_num)
    apply (le_div_iff₀ p.hot).2
    linarith [p.small, p.large]

theorem mixture_jump (p : Temp) {n : ℕ} (hZ : 0 < p.Z n)
    (hw : ∀ x : ℝ, 0 < p.d ∧ p.d ≤ p.w x ∧ p.w x ≤ 2 ∧
      0 ≤ p.posterior x ∧ p.posterior x ≤ 1)
    (v : Walk n) (θ : ℝ) :
    let R := fun u : Walk n => p.F n u * (p.posterior (u 0) + p.posterior (u 1))
    diss (p.F n v) (p.F n (turn 0 1 v θ)) ≤
      ENNReal.ofReal (4 * p.L * (R v + R (turn 0 1 v θ))) := by
  intro R
  let v' := turn 0 1 v θ
  change diss (p.F n v) (p.F n v') ≤
    ENNReal.ofReal (4 * p.L * (R v + R v'))
  have hp (x : ℝ) : 0 < p.w x :=
    (hw x).1.trans_le (hw x).2.1
  have hF (u : Walk n) : 0 < p.F n u := by
    unfold F raw
    exact div_pos (Finset.prod_pos fun i _ => hp (u i)) hZ
  have hR (u : Walk n) : 0 ≤ R u :=
    mul_nonneg (hF u).le
      (add_nonneg (hw (u 0)).2.2.2.1 (hw (u 1)).2.2.2.1)
  obtain ⟨C, hC, hv, hv'⟩ := jump_factor p hZ hp v θ
  have hrem (u : Walk n)
      (hu : p.F n u = C * p.w (u 0) * p.w (u 1)) :
      p.F n u - R u =
        C * p.A ^ 2 * exp (-p.B * (u 0 ^ 2 + u 1 ^ 2)) - C * p.d ^ 2 := by
    dsimp only [R]
    rw [hu]
    exact jump_remainder p hp C (u 0) (u 1)
  have he : v' 0 ^ 2 + v' 1 ^ 2 = v 0 ^ 2 + v 1 ^ 2 :=
    jump_energy v θ
  have hsame : p.F n v - R v = p.F n v' - R v' := by
    rw [hrem v hv, hrem v' hv', he]
  have hjump : |p.F n v - p.F n v'| ≤ R v + R v' := by
    apply abs_le.mpr
    constructor <;> linarith only [hsame, hR v, hR v']
  have hlw (x : ℝ) : -p.L ≤ log (p.w x) ∧ log (p.w x) ≤ p.L :=
    jump_log_weight p x (hw x).1 (hw x).2.1 (hw x).2.2.1
  have hlogF (u : Walk n)
      (hu : p.F n u = C * p.w (u 0) * p.w (u 1)) :
      log C - 2 * p.L ≤ log (p.F n u) ∧
        log (p.F n u) ≤ log C + 2 * p.L := by
    rw [hu, Real.log_mul (mul_pos hC (hp (u 0))).ne' (hp (u 1)).ne',
      Real.log_mul hC.ne' (hp (u 0)).ne']
    constructor
    · linarith only [(hlw (u 0)).1, (hlw (u 1)).1]
    · linarith only [(hlw (u 0)).2, (hlw (u 1)).2]
  have hlog : |log (p.F n v) - log (p.F n v')| ≤ 4 * p.L := by
    obtain ⟨ha, hb⟩ := hlogF v hv
    obtain ⟨hc, hd⟩ := hlogF v' hv'
    apply abs_le.mpr
    constructor
    · linarith only [ha, hd]
    · linarith only [hb, hc]
  by_cases heq : p.F n v = p.F n v'
  · rw [diss, if_pos heq]
    exact bot_le
  have hn : ¬ (p.F n v = 0 ∨ p.F n v' = 0) :=
    not_or.mpr ⟨(hF v).ne', (hF v').ne'⟩
  rw [diss, if_neg heq, if_neg hn]
  apply ENNReal.ofReal_le_ofReal
  refine (le_abs_self _).trans ?_
  rw [abs_mul, mul_comm (4 * p.L)]
  exact mul_le_mul hjump hlog (abs_nonneg _) (add_nonneg (hR v) (hR v'))

end Temp

end KacRelaxation
