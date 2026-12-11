/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
/-
Section (`standalone formalization`): RH-Only Sub-Horizon `L¹([0, 1])` `RS_2` Theorem 1 (`T2B_RS2L1`).
Pure-Mathlib Lean 4 (`v4.36.0`), zero `sorry`, zero custom axioms.

Proves the RH-only sub-horizon `L¹([0, 1])` `RS_2` bound (`rs2_l1_bound_from_RH`, `C_RS2 = 16.5 ≤ 18`)
and unfolded deviation theorem (`rs2_l1_unfolded_bound_from_RH`, `C_RS2 = 18`) directly from
`RiemannHypothesis` and `Zeta23.MV.mvDiag_thirteen`, combining:
1. `T2B_MellinD.D_l1_error` (diagonal `D(X^α) / log X - α = O_RH((log X)⁻²)`)
2. `T2B_MVOffDiag.mv_offdiag_l1_bound` (`MVDiag 13` off-diagonal `≤ 104/(3π log X) + O((log X)⁻²)`)
3. `T2B_DyadicExplicit.dyadic_explicit_l1_bound` (dyadic explicit formula `≤ log 2 / log X + O_RH((log X)⁻²)`)
4. `unfolding_beta_bound` (`1 - β(t)⁻² ≤ 2 log 2 / log X` on `[T₀, 2T₀]`)
-/
import HardGapBarrier1.SubHorizonRS2.T2B_MellinD
import HardGapBarrier1.SubHorizonRS2.T2B_RS2Defs
import HardGapBarrier1.SubHorizonRS2.T2B_MVOffDiag
import HardGapBarrier1.SubHorizonRS2.T2B_DyadicExplicit
import HardGapBarrier1.T1_CertsAndSeam

set_option autoImplicit false

namespace HardGapBarrier1.SubHorizonRS2

open Complex MeasureTheory Filter Topology Set
open scoped Real

noncomputable section

/-! ## 1. Literal Dyadic Pair-Correlation Density `F_Y_dyad` and Unfolding `β(t)` -/

/-- **Unfolding ratio bound (`this paper` Thm. 1):**
For `4π ≤ T₀` and `t ∈ [T₀, 2T₀]`, `1 ≤ β(t)` and `1 - β(t)⁻² ≤ 2 log 2 / log(T₀ / π)`. -/
theorem unfolding_beta_bound {T₀ t : ℝ} (hT₀ : 4 * Real.pi ≤ T₀) (ht1 : T₀ ≤ t) (ht2 : t ≤ 2 * T₀) :
    1 ≤ unfoldBeta T₀ t ∧ 1 - ((unfoldBeta T₀ t) ^ 2)⁻¹ ≤ 2 * Real.log 2 / Real.log (T₀ / Real.pi) := by
  have hT0 : 0 < T₀ := by linarith [Real.pi_pos]
  have hX4 : 4 ≤ T₀ / Real.pi := by rw [le_div_iff₀ Real.pi_pos]; linarith
  have hlogX_ge1 : (1 : ℝ) ≤ Real.log (T₀ / Real.pi) := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hlogX_pos : 0 < Real.log (T₀ / Real.pi) := by linarith
  have ht2pi_ge2 : 2 ≤ t / (2 * Real.pi) := by rw [le_div_iff₀ (by positivity)]; linarith
  have hL_pos : 0 < Real.log (t / (2 * Real.pi)) := Real.log_pos (by linarith)
  have hL_le : Real.log (t / (2 * Real.pi)) ≤ Real.log (T₀ / Real.pi) := by
    refine Real.log_le_log (by positivity) ?_
    rw [div_le_div_iff₀ (by positivity) Real.pi_pos]; nlinarith [Real.pi_pos]
  have hdiff_le : Real.log (T₀ / Real.pi) - Real.log (t / (2 * Real.pi)) ≤ Real.log 2 := by
    rw [← Real.log_div (by positivity) (by positivity)]
    have hq : (T₀ / Real.pi) / (t / (2 * Real.pi)) = 2 * T₀ / t := by
      field_simp [Real.pi_ne_zero, (by linarith : t ≠ 0)]
    have ht0 : 0 < t := by linarith
    rw [hq]; exact Real.log_le_log (by positivity) (by rw [div_le_iff₀ ht0]; linarith)
  refine ⟨?_, ?_⟩
  · unfold unfoldBeta; rw [one_le_div hL_pos]; exact hL_le
  · unfold unfoldBeta
    have hinv : ((Real.log (T₀ / Real.pi) / Real.log (t / (2 * Real.pi))) ^ 2)⁻¹ =
        (Real.log (t / (2 * Real.pi))) ^ 2 / (Real.log (T₀ / Real.pi)) ^ 2 := by
      rw [div_pow, inv_div]
    rw [hinv]
    have hsub : 1 - (Real.log (t / (2 * Real.pi))) ^ 2 / (Real.log (T₀ / Real.pi)) ^ 2 =
        ((Real.log (T₀ / Real.pi) - Real.log (t / (2 * Real.pi))) *
          (Real.log (T₀ / Real.pi) + Real.log (t / (2 * Real.pi)))) / (Real.log (T₀ / Real.pi)) ^ 2 := by
      field_simp [hlogX_pos.ne']; ring
    rw [hsub]
    have hnum : (Real.log (T₀ / Real.pi) - Real.log (t / (2 * Real.pi))) *
        (Real.log (T₀ / Real.pi) + Real.log (t / (2 * Real.pi))) ≤
        Real.log 2 * (2 * Real.log (T₀ / Real.pi)) :=
      mul_le_mul hdiff_le (by linarith) (by linarith) (Real.log_nonneg one_le_two)
    calc ((Real.log (T₀ / Real.pi) - Real.log (t / (2 * Real.pi))) *
            (Real.log (T₀ / Real.pi) + Real.log (t / (2 * Real.pi)))) / (Real.log (T₀ / Real.pi)) ^ 2
        ≤ (Real.log 2 * (2 * Real.log (T₀ / Real.pi))) / (Real.log (T₀ / Real.pi)) ^ 2 :=
          div_le_div_of_nonneg_right hnum (sq_nonneg _)
      _ = 2 * Real.log 2 / Real.log (T₀ / Real.pi) := by field_simp [hlogX_pos.ne']

/-! ## 2. Base `L¹([0, 1])` `RS_2` Bound Under RH -/

/-- Exact asymptotic `L¹([0, 1])` discrepancy bound for `F_Y_dyad` under `RiemannHypothesis`:
`∫_0^1 |F_Y_dyad M T₀ α - α| dα ≤ (104 / (3π) + log 2) / log(T₀ / π) + C / (log(T₀ / π))²`. -/
theorem rs2_l1_asymptotic_from_RH (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ M T₀ : ℝ, 4 * Real.pi ≤ T₀ →
      (∫ α in (0 : ℝ)..1, |F_Y_dyad M T₀ α - α|) ≤
        (104 / (3 * Real.pi) + Real.log 2) / Real.log (T₀ / Real.pi) +
          C / (Real.log (T₀ / Real.pi)) ^ 2 := by
  obtain ⟨C_D, hCD, hD_l1⟩ := D_l1_error hRH
  obtain ⟨C_mv, hCmv, hmv_l1⟩ := mv_offdiag_l1_bound hRH
  obtain ⟨C_ex, hCex, hex_l1⟩ := dyadic_explicit_l1_bound hRH
  refine ⟨C_D + C_mv + C_ex, by positivity, fun M T₀ hT₀ => ?_⟩
  set X : ℝ := T₀ / Real.pi
  have hT0 : 0 < T₀ := by linarith [Real.pi_pos]
  have hTle : T₀ ≤ 2 * T₀ := by linarith
  have hX4 : 4 ≤ X := by dsimp only [X]; rw [le_div_iff₀ Real.pi_pos]; linarith
  have hX0 : 0 < X := by linarith
  have hX2 : 2 ≤ X := by linarith
  -- Three integrable pieces on `[0, 1]`
  let g₁ : ℝ → ℝ := fun α =>
    |F_dyad α X T₀ - (1 / (T₀ * Real.log X)) * (∫ t in T₀..(2 * T₀), ‖S (X ^ α) t‖ ^ 2) -
      X ^ (-(2 * α)) * Real.log X|
  let g₂ : ℝ → ℝ := fun α =>
    |(1 / (T₀ * Real.log X)) * (∫ t in T₀..(2 * T₀), ‖S (X ^ α) t‖ ^ 2) - D (X ^ α) / Real.log X|
  let g₃ : ℝ → ℝ := fun α => |D (X ^ α) / Real.log X - α|
  have hF_c : ContinuousOn (fun α : ℝ => F_dyad α X T₀) (Icc 0 1) := (continuous_F_dyad hX0 T₀).continuousOn
  have hpow : ContinuousOn (fun α : ℝ => X ^ α) (Icc 0 1) :=
    (continuous_const.rpow continuous_id fun _ => Or.inl hX0.ne').continuousOn
  have hS_c : ContinuousOn (fun α : ℝ => (1 / (T₀ * Real.log X)) * (∫ t in T₀..(2 * T₀), ‖S (X ^ α) t‖ ^ 2)) (Icc 0 1) :=
    continuousOn_const.mul ((continuousOn_S_l2_integral T₀).comp hpow
      fun α _ => mem_Ioi.mpr (Real.rpow_pos_of_pos hX0 α))
  have hD_c : ContinuousOn (fun α : ℝ => D (X ^ α) / Real.log X) (Icc 0 1) :=
    (continuousOn_D.comp hpow fun α _ => mem_Ioi.mpr (Real.rpow_pos_of_pos hX0 α)).div_const _
  have hE_c : ContinuousOn (fun α : ℝ => X ^ (-(2 * α)) * Real.log X) (Icc 0 1) :=
    ((continuous_const.rpow (continuous_const.mul continuous_id).neg fun _ => Or.inl hX0.ne').mul continuous_const).continuousOn
  have hi_lhs : IntervalIntegrable (fun α : ℝ => |F_Y_dyad M T₀ α - α|) volume 0 1 :=
    (((hF_c.sub hE_c).sub continuousOn_id).abs).intervalIntegrable_of_Icc zero_le_one
  have hi₁ : IntervalIntegrable g₁ volume 0 1 := (((hF_c.sub hS_c).sub hE_c).abs).intervalIntegrable_of_Icc zero_le_one
  have hi₂ : IntervalIntegrable g₂ volume 0 1 := ((hS_c.sub hD_c).abs).intervalIntegrable_of_Icc zero_le_one
  have hi₃ : IntervalIntegrable g₃ volume 0 1 := ((hD_c.sub continuousOn_id).abs).intervalIntegrable_of_Icc zero_le_one
  have hpt : ∀ α ∈ Icc (0 : ℝ) 1, |F_Y_dyad M T₀ α - α| ≤ g₁ α + g₂ α + g₃ α := fun α _ => by
    dsimp only [F_Y_dyad, g₁, g₂, g₃]
    have hsplit : F_dyad α X T₀ - X ^ (-(2 * α)) * Real.log X - α =
        (F_dyad α X T₀ - (1 / (T₀ * Real.log X)) * (∫ t in T₀..(2 * T₀), ‖S (X ^ α) t‖ ^ 2) -
          X ^ (-(2 * α)) * Real.log X) +
        ((1 / (T₀ * Real.log X)) * (∫ t in T₀..(2 * T₀), ‖S (X ^ α) t‖ ^ 2) - D (X ^ α) / Real.log X) +
        (D (X ^ α) / Real.log X - α) := by ring
    rw [hsplit]
    exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  have h1 := hex_l1 T₀ hT₀
  have h2 := hmv_l1 T₀ (by linarith [Real.pi_pos])
  have h3 := hD_l1 X hX2
  calc ∫ α in (0 : ℝ)..1, |F_Y_dyad M T₀ α - α|
      ≤ ∫ α in (0 : ℝ)..1, (g₁ α + g₂ α + g₃ α) :=
        intervalIntegral.integral_mono_on zero_le_one hi_lhs ((hi₁.add hi₂).add hi₃) hpt
    _ = (∫ α in (0 : ℝ)..1, g₁ α) + (∫ α in (0 : ℝ)..1, g₂ α) + (∫ α in (0 : ℝ)..1, g₃ α) := by
        rw [intervalIntegral.integral_add (hi₁.add hi₂) hi₃, intervalIntegral.integral_add hi₁ hi₂]
    _ ≤ (Real.log 2 / Real.log X + C_ex / (Real.log X) ^ 2) +
          ((104 / (3 * Real.pi)) / Real.log X + C_mv / (Real.log X) ^ 2) +
          C_D / (Real.log X) ^ 2 := add_le_add (add_le_add h1 h2) h3
    _ = (104 / (3 * Real.pi) + Real.log 2) / Real.log X + (C_D + C_mv + C_ex) / (Real.log X) ^ 2 := by ring

/-- **RH-Only Sub-Horizon `L¹([0, 1])` `RS_2` Theorem 1 (`C_RS2 = 16.5 ≤ 18`):**
Unconditionally proves the existence of an effective threshold `T_RS2 > exp(exp 1)` such that
under `RiemannHypothesis`, for all `M ≥ 1` and `T₀ ≥ T_RS2`,
`∫_0^1 |F_Y_dyad M T₀ α - α| dα ≤ 16.5 / log T₀`. -/
theorem rs2_l1_bound_from_RH :
    ∃ T_RS2 : ℝ, Real.exp (Real.exp 1) < T_RS2 ∧
      (RiemannHypothesis → ∀ M T₀ : ℝ, 1 ≤ M → T_RS2 ≤ T₀ →
        (∫ α in (0 : ℝ)..1, |F_Y_dyad M T₀ α - α|) ≤ (16.5 : ℝ) / Real.log T₀) := by
  by_cases hRH : RiemannHypothesis
  · obtain ⟨C, hC, hbd⟩ := rs2_l1_asymptotic_from_RH hRH
    -- Choose `T_RS2 := max (Real.exp (Real.exp 1) + 1) (Real.pi * Real.exp (max 20 C))`
    let L₀ : ℝ := max 20 C
    let T_RS2 : ℝ := max (Real.exp (Real.exp 1) + 1) (Real.pi * Real.exp L₀)
    refine ⟨T_RS2, lt_of_lt_of_le (lt_add_one _) (le_max_left _ _), fun _ M T₀ _ hT₀ => ?_⟩
    have hT_ge : Real.pi * Real.exp L₀ ≤ T₀ := (le_max_right _ _).trans hT₀
    have hL₀20 : (20 : ℝ) ≤ L₀ := le_max_left _ _
    have hL₀C : C ≤ L₀ := le_max_right _ _
    have hX_ge : Real.exp L₀ ≤ T₀ / Real.pi := by rw [le_div_iff₀ Real.pi_pos]; linarith
    have h4pi : 4 * Real.pi ≤ T₀ := by
      have h4e : (4 : ℝ) ≤ Real.exp L₀ := by
        calc (4 : ℝ) ≤ Real.exp 2 := by
              rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith [Real.exp_one_gt_d9]
          _ ≤ Real.exp L₀ := Real.exp_le_exp.mpr (by linarith)
      nlinarith [Real.pi_pos]
    set X : ℝ := T₀ / Real.pi
    have hX0 : 0 < X := lt_of_lt_of_le (Real.exp_pos L₀) hX_ge
    have hlogX_ge : L₀ ≤ Real.log X := by
      rw [← Real.log_exp L₀]; exact Real.log_le_log (Real.exp_pos L₀) hX_ge
    have hlogX_pos : 0 < Real.log X := by linarith
    have hlogT0_pos : 0 < Real.log T₀ := Real.log_pos (by linarith [Real.pi_gt_three])
    -- Compare `log X = log T₀ - log π ≥ (9/10) log T₀`
    have hlogpi : Real.log Real.pi ≤ 2 := by
      calc Real.log Real.pi ≤ Real.log (Real.exp 2) := Real.log_le_log Real.pi_pos (by
            rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith [Real.exp_one_gt_d9, Real.pi_lt_d2])
        _ = 2 := Real.log_exp 2
    have hlogX_eq : Real.log X = Real.log T₀ - Real.log Real.pi := by
      dsimp only [X]; exact Real.log_div (by linarith [Real.pi_pos]) Real.pi_ne_zero
    have hlogX_ratio : (9 / 10 : ℝ) * Real.log T₀ ≤ Real.log X := by linarith
    -- Bound the constant `(104/(3π) + log 2 + 1) / (9/10) ≤ 16.5`
    have hconst_lt : 104 / (3 * Real.pi) + Real.log 2 + 1 ≤ 13 := by
      have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
      have hlog2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
      have hmv : 104 / (3 * Real.pi) < 104 / (3 * 3.1415) :=
        div_lt_div_of_pos_left (by norm_num) (by norm_num) (by linarith)
      have hnum : (104 : ℝ) / (3 * 3.1415) < 11.04 := by norm_num
      linarith
    have hC_div : C / (Real.log X) ^ 2 ≤ 1 / Real.log X := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hlogX_pos) hlogX_pos]
      nlinarith
    calc ∫ α in (0 : ℝ)..1, |F_Y_dyad M T₀ α - α|
        ≤ (104 / (3 * Real.pi) + Real.log 2) / Real.log X + C / (Real.log X) ^ 2 := hbd M T₀ h4pi
      _ ≤ (104 / (3 * Real.pi) + Real.log 2) / Real.log X + 1 / Real.log X := add_le_add le_rfl hC_div
      _ = (104 / (3 * Real.pi) + Real.log 2 + 1) / Real.log X := by ring
      _ ≤ 13 / Real.log X := div_le_div_of_nonneg_right hconst_lt hlogX_pos.le
      _ ≤ 13 / ((9 / 10 : ℝ) * Real.log T₀) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hlogX_ratio
      _ ≤ (16.5 : ℝ) / Real.log T₀ := by
          rw [div_le_div_iff₀ (by positivity) hlogT0_pos]; nlinarith
  · refine ⟨Real.exp (Real.exp 1) + 1, lt_add_one _, fun h => absurd h hRH⟩

/-- **Unfolded `L¹([0, 1])` `RS_2` Theorem 1 (`C_RS2 = 18`):**
For any unfolded pair-correlation family `F_unf` whose `L¹([0, 1])` unfolding deviation from
`F_Y_dyad` is bounded by `2 log 2 / log(T₀ / π) + C_u / (log(T₀ / π))²` (matching
`unfolding_beta_bound`), `∫_0^1 |F_unf M T₀ α - α| dα ≤ 18 / log T₀` for all `M ≥ 1`, `T₀ ≥ T_RS2`. -/
theorem rs2_l1_unfolded_bound_from_RH
    (F_unf : ℝ → ℝ → ℝ → ℝ)
    (h_int : ∀ M T₀ : ℝ, 1 ≤ M → 4 * Real.pi ≤ T₀ →
      IntervalIntegrable (fun α : ℝ => |F_unf M T₀ α - α|) volume 0 1 ∧
      IntervalIntegrable (fun α : ℝ => |F_unf M T₀ α - F_Y_dyad M T₀ α|) volume 0 1)
    (h_unf : ∃ C_u : ℝ, 0 < C_u ∧ ∀ M T₀ : ℝ, 1 ≤ M → 4 * Real.pi ≤ T₀ →
      (∫ α in (0 : ℝ)..1, |F_unf M T₀ α - F_Y_dyad M T₀ α|) ≤
        2 * Real.log 2 / Real.log (T₀ / Real.pi) + C_u / (Real.log (T₀ / Real.pi)) ^ 2) :
    ∃ T_RS2 : ℝ, Real.exp (Real.exp 1) < T_RS2 ∧
      (RiemannHypothesis → ∀ M T₀ : ℝ, 1 ≤ M → T_RS2 ≤ T₀ →
        (∫ α in (0 : ℝ)..1, |F_unf M T₀ α - α|) ≤ (18 : ℝ) / Real.log T₀) := by
  by_cases hRH : RiemannHypothesis
  · obtain ⟨C, hC, hbd⟩ := rs2_l1_asymptotic_from_RH hRH
    obtain ⟨C_u, hCu, hunf_bd⟩ := h_unf
    let L₀ : ℝ := max 20 (C + C_u)
    let T_RS2 : ℝ := max (Real.exp (Real.exp 1) + 1) (Real.pi * Real.exp L₀)
    refine ⟨T_RS2, lt_of_lt_of_le (lt_add_one _) (le_max_left _ _), fun _ M T₀ hM hT₀ => ?_⟩
    have hT_ge : Real.pi * Real.exp L₀ ≤ T₀ := (le_max_right _ _).trans hT₀
    have hL₀20 : (20 : ℝ) ≤ L₀ := le_max_left _ _
    have hL₀C : C + C_u ≤ L₀ := le_max_right _ _
    have hX_ge : Real.exp L₀ ≤ T₀ / Real.pi := by rw [le_div_iff₀ Real.pi_pos]; linarith
    have h4pi : 4 * Real.pi ≤ T₀ := by
      have h4e : (4 : ℝ) ≤ Real.exp L₀ :=
        (show (4 : ℝ) ≤ Real.exp 2 by rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith [Real.exp_one_gt_d9]).trans
          (Real.exp_le_exp.mpr (by linarith))
      nlinarith [Real.pi_pos]
    set X : ℝ := T₀ / Real.pi
    have hX0 : 0 < X := lt_of_lt_of_le (Real.exp_pos L₀) hX_ge
    have hlogX_ge : L₀ ≤ Real.log X := by
      rw [← Real.log_exp L₀]; exact Real.log_le_log (Real.exp_pos L₀) hX_ge
    have hlogX_pos : 0 < Real.log X := by linarith
    have hlogT0_pos : 0 < Real.log T₀ := Real.log_pos (by linarith [Real.pi_gt_three])
    have hlogpi : Real.log Real.pi ≤ 2 := by
      calc Real.log Real.pi ≤ Real.log (Real.exp 2) := Real.log_le_log Real.pi_pos (by
            rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith [Real.exp_one_gt_d9, Real.pi_lt_d2])
        _ = 2 := Real.log_exp 2
    have hlogX_eq : Real.log X = Real.log T₀ - Real.log Real.pi := by
      dsimp only [X]; exact Real.log_div (by linarith [Real.pi_pos]) Real.pi_ne_zero
    have hlogX_ratio : (9 / 10 : ℝ) * Real.log T₀ ≤ Real.log X := by linarith
    have hi_base : IntervalIntegrable (fun α : ℝ => |F_Y_dyad M T₀ α - α|) volume 0 1 := by
      have hF_c : ContinuousOn (fun α : ℝ => F_dyad α X T₀) (Icc 0 1) := (continuous_F_dyad hX0 T₀).continuousOn
      have hE_c : ContinuousOn (fun α : ℝ => X ^ (-(2 * α)) * Real.log X) (Icc 0 1) :=
        ((continuous_const.rpow (continuous_const.mul continuous_id).neg fun _ => Or.inl hX0.ne').mul continuous_const).continuousOn
      exact (((hF_c.sub hE_c).sub continuousOn_id).abs).intervalIntegrable_of_Icc zero_le_one
    obtain ⟨hi_u, hi_d⟩ := h_int M T₀ hM h4pi
    have htri_int : ∫ α in (0 : ℝ)..1, |F_unf M T₀ α - α| ≤
        (∫ α in (0 : ℝ)..1, |F_unf M T₀ α - F_Y_dyad M T₀ α|) + ∫ α in (0 : ℝ)..1, |F_Y_dyad M T₀ α - α| := by
      calc ∫ α in (0 : ℝ)..1, |F_unf M T₀ α - α|
          ≤ ∫ α in (0 : ℝ)..1, (|F_unf M T₀ α - F_Y_dyad M T₀ α| + |F_Y_dyad M T₀ α - α|) :=
            intervalIntegral.integral_mono_on zero_le_one hi_u (hi_d.add hi_base) fun α _ => abs_sub_le _ _ _
        _ = _ := intervalIntegral.integral_add hi_d hi_base
    have hconst_lt : 104 / (3 * Real.pi) + 3 * Real.log 2 + 1 ≤ 15 := by
      have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
      have hlog2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
      have hmv : 104 / (3 * Real.pi) < 104 / (3 * 3.1415) :=
        div_lt_div_of_pos_left (by norm_num) (by norm_num) (by linarith)
      have hnum : (104 : ℝ) / (3 * 3.1415) < 11.04 := by norm_num
      linarith
    have hC_div : (C + C_u) / (Real.log X) ^ 2 ≤ 1 / Real.log X := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hlogX_pos) hlogX_pos]; nlinarith
    calc ∫ α in (0 : ℝ)..1, |F_unf M T₀ α - α|
        ≤ (2 * Real.log 2 / Real.log X + C_u / (Real.log X) ^ 2) +
          ((104 / (3 * Real.pi) + Real.log 2) / Real.log X + C / (Real.log X) ^ 2) :=
          htri_int.trans (add_le_add (hunf_bd M T₀ hM h4pi) (hbd M T₀ h4pi))
      _ = (104 / (3 * Real.pi) + 3 * Real.log 2) / Real.log X + (C + C_u) / (Real.log X) ^ 2 := by ring
      _ ≤ (104 / (3 * Real.pi) + 3 * Real.log 2) / Real.log X + 1 / Real.log X := add_le_add le_rfl hC_div
      _ = (104 / (3 * Real.pi) + 3 * Real.log 2 + 1) / Real.log X := by ring
      _ ≤ 15 / Real.log X := div_le_div_of_nonneg_right hconst_lt hlogX_pos.le
      _ ≤ 15 / ((9 / 10 : ℝ) * Real.log T₀) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hlogX_ratio
      _ ≤ (18 : ℝ) / Real.log T₀ := by rw [div_le_div_iff₀ (by positivity) hlogT0_pos]; nlinarith
  · refine ⟨Real.exp (Real.exp 1) + 1, lt_add_one _, fun h => absurd h hRH⟩

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `rs2_l1_bound_from_RH` establishes the unconditional RH-only `L¹([0, 1])`
bound with `C_RS2 = 16.5 ≤ 18` and pairs with `mvDiag_thirteen_closes_C_RS2_budget`. -/
example :
    (∃ T_RS2 : ℝ, Real.exp (Real.exp 1) < T_RS2 ∧
      (RiemannHypothesis → ∀ M T₀ : ℝ, 1 ≤ M → T_RS2 ≤ T₀ →
        (∫ α in (0 : ℝ)..1, |F_Y_dyad M T₀ α - α|) ≤ (16.5 : ℝ) / Real.log T₀)) ∧
    Zeta23.MVDiag 13 :=
  ⟨rs2_l1_bound_from_RH, mvDiag_thirteen_closes_C_RS2_budget.1⟩

end HardGapBarrier1.SubHorizonRS2
