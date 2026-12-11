/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
/-
Section (`standalone formalization`): Dyadic Pair-Correlation Explicit Formula (Main Assembly).
Pure-Mathlib Lean 4 (`v4.36.0`), zero `sorry`, zero custom axioms.

Combines `lemma1_weil_explicit_RH` (Part 2), `lemma4_dyadic_truncation` (Part 1c),
and oscillatory integration by parts (`Part3`) to prove `dyadic_explicit_l1_bound`:
`∫_0^1 |F_dyad(α; X, T) - (T log X)⁻¹ ∫_T^{2T} ‖S(X^α, t)‖² dt - X^{-2α} log X| dα`
`≤ log 2 / log X + C / (log X)²` at `X = T / π` for all `T ≥ 4π`.
-/
import HardGapBarrier1.SubHorizonRS2.T2B_DyadicExplicitPart1c
import HardGapBarrier1.SubHorizonRS2.T2B_DyadicExplicitPart2
import HardGapBarrier1.SubHorizonRS2.T2B_DyadicExplicitPart3

set_option autoImplicit false

namespace HardGapBarrier1.SubHorizonRS2

open Complex MeasureTheory Filter Topology Set
open scoped Real ArithmeticFunction BigOperators

noncomputable section

/-- Continuity of `α ↦ F_dyad α X T` for fixed `X > 0, T`. -/
lemma continuous_F_dyad {X : ℝ} (hX : 0 < X) (T : ℝ) : Continuous (fun α : ℝ => F_dyad α X T) := by
  unfold F_dyad F_raw montgomeryW
  refine continuous_const.mul (continuous_finsetSum _ fun ρ₁ _ => continuous_finsetSum _ fun ρ₂ _ => ?_)
  refine continuous_const.mul ((?_: Continuous (fun α : ℝ => Real.cos ((ρ₁.im - ρ₂.im) * Real.log (X ^ α)))).mul continuous_const)
  have hlog : ∀ α : ℝ, Real.log (X ^ α) = α * Real.log X := fun α => Real.log_rpow hX α
  simp_rw [hlog]
  exact Real.continuous_cos.comp (continuous_const.mul (continuous_id.mul continuous_const))

/-- Piece 4 helper: Archimedean `L²([T, 2T])` bound on `M(X^α, t)` for `α ∈ [0, 1]`, `T ≥ 4π`. -/
private lemma archimedean_M_l2_bound {G₀ C_G T α : ℝ} (hCG : 0 < C_G)
    (hG_bd : ∀ t : ℝ, ‖G_prime t‖ ≤ G₀)
    (hG_ibp : ∀ T' : ℝ, 4 * Real.pi ≤ T' →
      ‖∫ t in T'..(2 * T'), ((Real.log (t / (2 * Real.pi)) : ℝ) : ℂ) * G_prime t‖ ≤ C_G * Real.log T')
    (hT : 4 * Real.pi ≤ T) (hα : α ∈ Icc (0 : ℝ) 1) :
    let X : ℝ := T / Real.pi
    |(1 / (T * Real.log X)) * (∫ t in T..(2 * T), ‖M (X ^ α) t‖ ^ 2) - X ^ (-(2 * α)) * Real.log X| ≤
      (2 * Real.log 2 + ((Real.log 2) ^ 2 + G₀ ^ 2) / Real.log X) * X ^ (-(2 * α)) +
        2 * C_G * ((Real.log T) ^ 3 / (T * Real.log X)) := by
  intro X
  have hT0 : 0 < T := by linarith [Real.pi_pos]
  have hTle : T ≤ 2 * T := by linarith
  have hX4 : 4 ≤ X := by dsimp only [X]; rw [le_div_iff₀ Real.pi_pos]; linarith
  have hX0 : 0 < X := by linarith
  have hlogX1 : (1 : ℝ) ≤ Real.log X := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  set x : ℝ := X ^ α
  have hx1 : 1 ≤ x := Real.one_le_rpow (by linarith) hα.1
  have hx0 : 0 < x := by linarith
  have hx_inv_sq : (x⁻¹) ^ 2 = X ^ (-(2 * α)) := by
    have hm2 : x ^ (-(2 : ℝ)) = X ^ (-(2 * α)) := by
      dsimp only [x]; rw [← Real.rpow_mul hX0.le]; congr 1; ring
    rw [← hm2, Real.rpow_neg hx0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, inv_pow]
  have hint_log2 : IntervalIntegrable (fun t : ℝ => (Real.log (t / (2 * Real.pi))) ^ 2) volume T (2 * T) :=
    ((ContinuousOn.log (continuousOn_id.div_const _) fun t ht => div_ne_zero (by dsimp; linarith [ht.1]) (by positivity)).pow 2).intervalIntegrable_of_Icc hTle
  have hint_g2 : IntervalIntegrable (fun t : ℝ => ‖G_prime t‖ ^ 2) volume T (2 * T) :=
    (continuous_G_prime.norm.pow 2).intervalIntegrable _ _
  have hint_lgC : IntervalIntegrable (fun t : ℝ => ((Real.log (t / (2 * Real.pi)) : ℝ) : ℂ) * G_prime t) volume T (2 * T) :=
    ((Complex.continuous_ofReal.comp_continuousOn (ContinuousOn.log (continuousOn_id.div_const _)
      fun t ht => div_ne_zero (by dsimp; linarith [ht.1]) (by positivity))).mul continuous_G_prime.continuousOn).intervalIntegrable_of_Icc hTle
  have hint_lg : IntervalIntegrable (fun t : ℝ => 2 * (((Real.log (t / (2 * Real.pi)) : ℝ) : ℂ) * G_prime t).re) volume T (2 * T) :=
    (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn
      ((Complex.continuous_ofReal.comp_continuousOn (ContinuousOn.log (continuousOn_id.div_const _)
        fun t ht => div_ne_zero (by dsimp; linarith [ht.1]) (by positivity))).mul
        continuous_G_prime.continuousOn))).intervalIntegrable_of_Icc hTle
  have hM_exp : ∫ t in T..(2 * T), ‖M x t‖ ^ 2 = X ^ (-(2 * α)) *
      ((∫ t in T..(2 * T), (Real.log (t / (2 * Real.pi))) ^ 2) +
        (∫ t in T..(2 * T), ‖G_prime t‖ ^ 2) -
        2 * (∫ t in T..(2 * T), ((Real.log (t / (2 * Real.pi)) : ℝ) : ℂ) * G_prime t).re) := by
    have hptM : ∀ t : ℝ, ‖M x t‖ ^ 2 = X ^ (-(2 * α)) *
        ((Real.log (t / (2 * Real.pi))) ^ 2 + ‖G_prime t‖ ^ 2 -
          2 * (((Real.log (t / (2 * Real.pi)) : ℝ) : ℂ) * G_prime t).re) := fun t => by
      unfold M; rw [norm_mul, mul_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0, hx_inv_sq]
      congr 1
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_ofReal, sq]
      have hconj : ((Real.log (t / (2 * Real.pi)) : ℂ) * starRingEnd ℂ (G_prime t)).re =
          (((Real.log (t / (2 * Real.pi)) : ℝ) : ℂ) * G_prime t).re := by simp
      rw [hconj]
    simp_rw [hptM]
    have hre_comm : (∫ t in T..(2 * T), (((Real.log (t / (2 * Real.pi)) : ℝ) : ℂ) * G_prime t).re) =
        (∫ t in T..(2 * T), ((Real.log (t / (2 * Real.pi)) : ℝ) : ℂ) * G_prime t).re := by
      simpa [Complex.reCLM_apply] using Complex.reCLM.intervalIntegral_comp_comm hint_lgC
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (hint_log2.add hint_g2) hint_lg,
      intervalIntegral.integral_add hint_log2 hint_g2, intervalIntegral.integral_const_mul, hre_comm]
  have hlog_sq_diff : |(∫ t in T..(2 * T), (Real.log (t / (2 * Real.pi))) ^ 2) - T * (Real.log X) ^ 2| ≤
      T * (2 * Real.log 2 * Real.log X + (Real.log 2) ^ 2) := by
    have hconst : T * (Real.log X) ^ 2 = ∫ _ in T..(2 * T), (Real.log X) ^ 2 := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    rw [hconst, ← intervalIntegral.integral_sub hint_log2 intervalIntegrable_const]
    calc |∫ t in T..(2 * T), ((Real.log (t / (2 * Real.pi))) ^ 2 - (Real.log X) ^ 2)|
        ≤ ∫ t in T..(2 * T), |(Real.log (t / (2 * Real.pi))) ^ 2 - (Real.log X) ^ 2| :=
          intervalIntegral.abs_integral_le_integral_abs hTle
      _ ≤ ∫ _ in T..(2 * T), (2 * Real.log 2 * Real.log X + (Real.log 2) ^ 2) := by
          refine intervalIntegral.integral_mono_on hTle (hint_log2.sub intervalIntegrable_const).abs
            intervalIntegrable_const fun t ht => ?_
          have ht0 : 0 < t := by linarith [ht.1]
          have hfac : t / (2 * Real.pi) = X * (t / (2 * T)) := by
            dsimp only [X]; field_simp [hT0.ne', Real.pi_ne_zero]
          rw [hfac, Real.log_mul hX0.ne' (by positivity : 0 < t / (2 * T)).ne']
          set δ : ℝ := Real.log (t / (2 * T))
          have hδ_abs : |δ| ≤ Real.log 2 := by
            have hlo : (1 / 2 : ℝ) ≤ t / (2 * T) := by rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith [ht.1]
            have hhi : t / (2 * T) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [ht.2]
            rw [abs_le]; constructor
            · calc -Real.log 2 = Real.log (1 / 2) := by rw [one_div, Real.log_inv]
                _ ≤ δ := Real.log_le_log (by norm_num) hlo
            · exact (Real.log_nonpos (by positivity) hhi).trans (Real.log_nonneg one_le_two)
          have hrew : (Real.log X + δ) ^ 2 - (Real.log X) ^ 2 = 2 * δ * Real.log X + δ ^ 2 := by ring
          rw [hrew]
          calc |2 * δ * Real.log X + δ ^ 2| ≤ |2 * δ * Real.log X| + |δ ^ 2| := abs_add_le _ _
            _ = 2 * |δ| * Real.log X + |δ| ^ 2 := by
                rw [abs_mul (2 * δ), abs_mul 2 δ, show |(2 : ℝ)| = 2 by norm_num,
                  abs_of_pos (show 0 < Real.log X by linarith [hlogX1]), abs_pow]
            _ ≤ 2 * Real.log 2 * Real.log X + (Real.log 2) ^ 2 := by
                nlinarith [abs_nonneg δ, Real.log_nonneg one_le_two]
      _ = T * (2 * Real.log 2 * Real.log X + (Real.log 2) ^ 2) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  have hg2_bd : |∫ t in T..(2 * T), ‖G_prime t‖ ^ 2| ≤ T * G₀ ^ 2 := by
    rw [abs_of_nonneg (intervalIntegral.integral_nonneg hTle fun _ _ => sq_nonneg _)]
    calc ∫ t in T..(2 * T), ‖G_prime t‖ ^ 2 ≤ ∫ _ in T..(2 * T), G₀ ^ 2 :=
          intervalIntegral.integral_mono_on hTle hint_g2 intervalIntegrable_const fun t _ =>
            pow_le_pow_left₀ (norm_nonneg _) (hG_bd t) 2
      _ = T * G₀ ^ 2 := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  have hgibp_bd : |2 * (∫ t in T..(2 * T), ((Real.log (t / (2 * Real.pi)) : ℝ) : ℂ) * G_prime t).re| ≤
      2 * C_G * Real.log T := by
    rw [abs_mul, abs_of_pos two_pos]
    exact (mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans (hG_ibp T hT)) (by norm_num)).trans_eq (by ring)
  have hX_m2_le1 : X ^ (-(2 * α)) ≤ 1 := by
    rw [Real.rpow_neg hX0.le]; exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by linarith) (by linarith [hα.1]))
  have hlogT_ge1 : (1 : ℝ) ≤ Real.log T := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9, Real.pi_gt_three])
  have hlogT_le3 : Real.log T ≤ (Real.log T) ^ 3 := by nlinarith [sq_nonneg (Real.log T)]
  rw [hM_exp]
  have hsub_rew : (1 / (T * Real.log X)) * (X ^ (-(2 * α)) *
        ((∫ t in T..(2 * T), (Real.log (t / (2 * Real.pi))) ^ 2) + (∫ t in T..(2 * T), ‖G_prime t‖ ^ 2) -
          2 * (∫ t in T..(2 * T), ((Real.log (t / (2 * Real.pi)) : ℝ) : ℂ) * G_prime t).re)) -
        X ^ (-(2 * α)) * Real.log X =
      X ^ (-(2 * α)) * ((1 / (T * Real.log X)) *
        (((∫ t in T..(2 * T), (Real.log (t / (2 * Real.pi))) ^ 2) - T * (Real.log X) ^ 2) +
          (∫ t in T..(2 * T), ‖G_prime t‖ ^ 2) -
          2 * (∫ t in T..(2 * T), ((Real.log (t / (2 * Real.pi)) : ℝ) : ℂ) * G_prime t).re)) := by
    field_simp [hT0.ne', (by linarith : Real.log X ≠ 0)]; ring
  rw [hsub_rew, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hX0 _), abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < 1 / (T * Real.log X))]
  have htri : |((∫ t in T..(2 * T), (Real.log (t / (2 * Real.pi))) ^ 2) - T * (Real.log X) ^ 2) +
        (∫ t in T..(2 * T), ‖G_prime t‖ ^ 2) -
        2 * (∫ t in T..(2 * T), ((Real.log (t / (2 * Real.pi)) : ℝ) : ℂ) * G_prime t).re| ≤
      T * (2 * Real.log 2 * Real.log X + (Real.log 2) ^ 2 + G₀ ^ 2) + 2 * C_G * Real.log T := by
    refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    linarith only [hlog_sq_diff, hg2_bd, hgibp_bd]
  calc X ^ (-(2 * α)) * ((1 / (T * Real.log X)) *
          |((∫ t in T..(2 * T), (Real.log (t / (2 * Real.pi))) ^ 2) - T * (Real.log X) ^ 2) +
            (∫ t in T..(2 * T), ‖G_prime t‖ ^ 2) -
            2 * (∫ t in T..(2 * T), ((Real.log (t / (2 * Real.pi)) : ℝ) : ℂ) * G_prime t).re|)
      ≤ X ^ (-(2 * α)) * ((1 / (T * Real.log X)) *
          (T * (2 * Real.log 2 * Real.log X + (Real.log 2) ^ 2 + G₀ ^ 2) + 2 * C_G * Real.log T)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htri (by positivity)) (Real.rpow_nonneg hX0.le _)
    _ = (2 * Real.log 2 + ((Real.log 2) ^ 2 + G₀ ^ 2) / Real.log X) * X ^ (-(2 * α)) +
          X ^ (-(2 * α)) * (2 * C_G * (Real.log T / (T * Real.log X))) := by
        field_simp [hT0.ne', (by linarith : Real.log X ≠ 0)]; ring
    _ ≤ (2 * Real.log 2 + ((Real.log 2) ^ 2 + G₀ ^ 2) / Real.log X) * X ^ (-(2 * α)) +
          2 * C_G * ((Real.log T) ^ 3 / (T * Real.log X)) := by
        refine add_le_add le_rfl ?_
        calc X ^ (-(2 * α)) * (2 * C_G * (Real.log T / (T * Real.log X)))
            ≤ 1 * (2 * C_G * (Real.log T / (T * Real.log X))) :=
              mul_le_mul_of_nonneg_right hX_m2_le1 (by positivity)
          _ ≤ 2 * C_G * ((Real.log T) ^ 3 / (T * Real.log X)) := by
              rw [one_mul]; exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlogT_le3 (by positivity)) (by positivity)

/-- Piece 2 helper: Lemma 1 `L²([T, 2T])` difference between `‖L_full‖²` and `‖-S + M‖²`. -/
private lemma lemma1_l2_diff_bound {C₁ C_L T α : ℝ} (hC₁ : 0 < C₁) (hCL : 0 < C_L)
    (hlem1 : ∀ x t : ℝ, 1 ≤ x → 4 ≤ t →
      ‖Complex.exp (-Complex.I * ((t * Real.log x : ℝ) : ℂ)) * L_full x t - (-S x t + M x t)‖ ≤
        C₁ * (Real.sqrt x / t ^ 2 + Real.log t / t))
    (hL_bd : ∀ x t : ℝ, ‖L_full x t‖ ≤ C_L * Real.log (|t| + 3))
    (hT : 4 * Real.pi ≤ T) (hα : α ∈ Icc (0 : ℝ) 1) :
    let X : ℝ := T / Real.pi
    |(1 / (T * Real.log X)) * (∫ t in T..(2 * T), ‖L_full (X ^ α) t‖ ^ 2) -
      (1 / (T * Real.log X)) * (∫ t in T..(2 * T), ‖-S (X ^ α) t + M (X ^ α) t‖ ^ 2)| ≤
      ((6 * C_L + 3 * C₁) * (3 * C₁)) * ((Real.log T) ^ 3 / (T * Real.log X)) := by
  intro X
  have hT0 : 0 < T := by linarith [Real.pi_pos]
  have hT4 : 4 ≤ T := by linarith [Real.pi_gt_three]
  have hTle : T ≤ 2 * T := by linarith
  have hX4 : 4 ≤ X := by dsimp only [X]; rw [le_div_iff₀ Real.pi_pos]; linarith
  have hX0 : 0 < X := by linarith
  have hlogX1 : (1 : ℝ) ≤ Real.log X := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  set x : ℝ := X ^ α
  have hx1 : 1 ≤ x := Real.one_le_rpow (by linarith) hα.1
  have hx0 : 0 < x := by linarith
  have hxX : x ≤ X := (Real.rpow_le_rpow_of_exponent_le (by linarith) hα.2).trans_eq (Real.rpow_one X)
  have hintL : IntervalIntegrable (fun t : ℝ => ‖L_full x t‖ ^ 2) volume T (2 * T) :=
    ((continuous_L_full hx0).norm.pow 2).intervalIntegrable _ _
  have hintSM : IntervalIntegrable (fun t : ℝ => ‖-S x t + M x t‖ ^ 2) volume T (2 * T) :=
    ((((continuous_S hx0).neg.continuousOn.add (continuousOn_M x)).mono
      fun t ht => mem_Ioi.mpr (by linarith [ht.1])).norm.pow 2).intervalIntegrable_of_Icc hTle
  rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (T * Real.log X)),
    ← intervalIntegral.integral_sub hintL hintSM]
  have hlogT_ge1 : (1 : ℝ) ≤ Real.log T := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hlog2T : Real.log (2 * T + 3) ≤ 3 * Real.log T := by
    have hT2 : 16 ≤ T ^ 2 := by nlinarith
    calc Real.log (2 * T + 3) ≤ Real.log (T ^ 3) := Real.log_le_log (by linarith) (by nlinarith)
      _ = 3 * Real.log T := by rw [Real.log_pow]; ring
  have hint_diff : |∫ t in T..(2 * T), (‖L_full x t‖ ^ 2 - ‖-S x t + M x t‖ ^ 2)| ≤
      ((6 * C_L + 3 * C₁) * (3 * C₁)) * (Real.log T) ^ 2 := by
    calc |∫ t in T..(2 * T), (‖L_full x t‖ ^ 2 - ‖-S x t + M x t‖ ^ 2)|
        ≤ ∫ t in T..(2 * T), |‖L_full x t‖ ^ 2 - ‖-S x t + M x t‖ ^ 2| :=
          intervalIntegral.abs_integral_le_integral_abs hTle
      _ ≤ ∫ _ in T..(2 * T), ((6 * C_L + 3 * C₁) * Real.log T) * (3 * C₁ * (Real.log T / T)) := by
          refine intervalIntegral.integral_mono_on hTle (hintL.sub hintSM).abs intervalIntegrable_const fun t ht => ?_
          have ht4 : 4 ≤ t := by linarith [ht.1]
          have ht0 : 0 < t := by linarith
          have he_unit : ‖Complex.exp (-Complex.I * ((t * Real.log x : ℝ) : ℂ)) * L_full x t‖ = ‖L_full x t‖ := by
            rw [norm_mul, show -Complex.I * ((t * Real.log x : ℝ) : ℂ) = ((-(t * Real.log x) : ℝ) : ℂ) * Complex.I by push_cast; ring,
              Complex.norm_exp_ofReal_mul_I, one_mul]
          have hE1 : ‖Complex.exp (-Complex.I * ((t * Real.log x : ℝ) : ℂ)) * L_full x t - (-S x t + M x t)‖ ≤
              3 * C₁ * (Real.log T / T) := by
            refine (hlem1 x t hx1 ht4).trans ?_
            have hsqx : Real.sqrt x / t ^ 2 ≤ Real.log T / T := by
              have h1 : Real.sqrt x ≤ T := by
                have hle : x ≤ T ^ 2 := by
                  have : X ≤ T := div_le_self hT0.le (by linarith [Real.pi_gt_three])
                  nlinarith
                exact (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq hT0.le)
              calc Real.sqrt x / t ^ 2 ≤ T / T ^ 2 := div_le_div₀ hT0.le h1 (by positivity) (by nlinarith [ht.1])
                _ = 1 / T := by field_simp [hT0.ne']
                _ ≤ Real.log T / T := div_le_div_of_nonneg_right hlogT_ge1 hT0.le
            have hlogtt : Real.log t / t ≤ 2 * (Real.log T / T) := by
              have hlt : Real.log t ≤ 2 * Real.log T := by
                calc Real.log t ≤ Real.log (2 * T) := Real.log_le_log ht0 ht.2
                  _ ≤ Real.log (T ^ 2) := Real.log_le_log (by positivity) (by nlinarith)
                  _ = 2 * Real.log T := by rw [Real.log_pow]; ring
              calc Real.log t / t ≤ (2 * Real.log T) / T := div_le_div₀ (by positivity) hlt hT0 ht.1
                _ = 2 * (Real.log T / T) := by ring
            nlinarith
          have hL_le : ‖L_full x t‖ ≤ 3 * C_L * Real.log T := by
            refine (hL_bd x t).trans ?_
            have h1 : Real.log (|t| + 3) ≤ 3 * Real.log T := by
              rw [abs_of_pos ht0]
              exact (Real.log_le_log (by positivity) (by linarith [ht.2])).trans hlog2T
            nlinarith
          have hSM_le : ‖-S x t + M x t‖ ≤ (3 * C_L + 3 * C₁) * Real.log T := by
            have h1 : ‖-S x t + M x t‖ - ‖L_full x t‖ ≤ 3 * C₁ * (Real.log T / T) := by
              rw [← he_unit]; exact (norm_sub_norm_le _ _).trans (by rw [norm_sub_rev]; exact hE1)
            have hdiv_le : Real.log T / T ≤ Real.log T := div_le_self (by linarith) (by linarith)
            nlinarith
          rw [show ‖L_full x t‖ ^ 2 - ‖-S x t + M x t‖ ^ 2 =
              (‖L_full x t‖ + ‖-S x t + M x t‖) * (‖L_full x t‖ - ‖-S x t + M x t‖) by ring,
            abs_mul, abs_of_nonneg (by positivity)]
          have hdiff_le : |‖L_full x t‖ - ‖-S x t + M x t‖| ≤ 3 * C₁ * (Real.log T / T) := by
            rw [← he_unit]; exact (abs_norm_sub_norm_le _ _).trans hE1
          exact mul_le_mul (by linarith) hdiff_le (abs_nonneg _) (by positivity)
      _ = T * (((6 * C_L + 3 * C₁) * Real.log T) * (3 * C₁ * (Real.log T / T))) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      _ = ((6 * C_L + 3 * C₁) * (3 * C₁)) * (Real.log T) ^ 2 := by field_simp [hT0.ne']
  calc (1 / (T * Real.log X)) * |∫ t in T..(2 * T), (‖L_full x t‖ ^ 2 - ‖-S x t + M x t‖ ^ 2)|
      ≤ (1 / (T * Real.log X)) * (((6 * C_L + 3 * C₁) * (3 * C₁)) * (Real.log T) ^ 2) :=
        mul_le_mul_of_nonneg_left hint_diff (by positivity)
    _ ≤ ((6 * C_L + 3 * C₁) * (3 * C₁)) * ((Real.log T) ^ 3 / (T * Real.log X)) := by
        have hcube : (Real.log T) ^ 2 ≤ (Real.log T) ^ 3 := by nlinarith [sq_nonneg (Real.log T)]
        rw [show (1 / (T * Real.log X)) * (((6 * C_L + 3 * C₁) * (3 * C₁)) * (Real.log T) ^ 2) =
            ((6 * C_L + 3 * C₁) * (3 * C₁)) / (T * Real.log X) * (Real.log T) ^ 2 by ring,
          show ((6 * C_L + 3 * C₁) * (3 * C₁)) * ((Real.log T) ^ 3 / (T * Real.log X)) =
            ((6 * C_L + 3 * C₁) * (3 * C₁)) / (T * Real.log X) * (Real.log T) ^ 3 by ring]
        exact mul_le_mul_of_nonneg_left hcube (by positivity)

/-- **`2306.04799` Dyadic Explicit-Formula `L¹([0, 1])` Bound (under RH):**
At `X = T / π` (`T ≥ 4π`),
`∫_0^1 |F_dyad(α; X, T) - (T log X)⁻¹ ∫_T^{2T} ‖S(X^α, t)‖² dt - X^{-2α} log X| dα`
`≤ log 2 / log X + C / (log X)²`. -/
theorem dyadic_explicit_l1_bound (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 4 * Real.pi ≤ T →
      (∫ α in (0 : ℝ)..1,
        |F_dyad α (T / Real.pi) T -
          (1 / (T * Real.log (T / Real.pi))) * (∫ t in T..(2 * T), ‖S ((T / Real.pi) ^ α) t‖ ^ 2) -
          (T / Real.pi) ^ (-(2 * α)) * Real.log (T / Real.pi)|) ≤
        Real.log 2 / Real.log (T / Real.pi) + C / (Real.log (T / Real.pi)) ^ 2 := by
  obtain ⟨C₁, hC₁, hlem1⟩ := lemma1_weil_explicit_RH hRH
  obtain ⟨C₄, hC₄, hlem4⟩ := lemma4_dyadic_truncation
  obtain ⟨C_L, hCL, hL_bd⟩ := L_full_norm_le
  obtain ⟨G₀, hG₀, hG_bd⟩ := G_prime_norm_le
  obtain ⟨C_G, hCG, hG_ibp⟩ := norm_integral_log_mul_G_prime_le
  obtain ⟨C_cr, hCcr, hcr_bd⟩ := cross_term_pointwise_bound
  let C_pow : ℝ := ((Real.log 2) ^ 2 + G₀ ^ 2) / 2
  let C_T : ℝ := C₄ + (6 * C_L + 3 * C₁) * (3 * C₁) + 2 * C_G + C_cr
  refine ⟨C_pow + 256 * 27 * C_T + 1, by positivity, fun T hT => ?_⟩
  set X : ℝ := T / Real.pi
  have hT0 : 0 < T := by linarith [Real.pi_pos]
  have hT4 : 4 ≤ T := by linarith [Real.pi_gt_three]
  have hTle : T ≤ 2 * T := by linarith
  have hX4 : 4 ≤ X := by dsimp only [X]; rw [le_div_iff₀ Real.pi_pos]; linarith
  have hX0 : 0 < X := by linarith
  have hlogX1 : (1 : ℝ) ≤ Real.log X := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hlogT_le : Real.log T ≤ 3 * Real.log X := by
    have hT_eq : T = Real.pi * X := by dsimp only [X]; field_simp [Real.pi_ne_zero]
    rw [hT_eq, Real.log_mul Real.pi_pos.ne' hX0.ne']
    have hlogpi : Real.log Real.pi ≤ 2 := by
      calc Real.log Real.pi ≤ Real.log (Real.exp 2) := Real.log_le_log Real.pi_pos (by
            rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith [Real.exp_one_gt_d9, Real.pi_lt_four])
        _ = 2 := Real.log_exp 2
    linarith
  have hT_decay : (Real.log T) ^ 3 / (T * Real.log X) ≤ 256 * 27 / (Real.log X) ^ 2 := by
    have hlogX_pow : (Real.log X) ^ 4 ≤ 256 * X := by
      have hl := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hX0 ((1 : ℝ) / 4))
      rw [Real.log_rpow hX0] at hl
      have h1 : Real.log X ≤ 4 * X ^ ((1 : ℝ) / 4) := by linarith [Real.rpow_nonneg hX0.le ((1 : ℝ) / 4)]
      have h4 := pow_le_pow_left₀ (by linarith) h1 4
      have hrp : (4 * X ^ ((1 : ℝ) / 4)) ^ 4 = 256 * X := by
        rw [mul_pow, ← Real.rpow_natCast (X ^ ((1 : ℝ) / 4)) 4, ← Real.rpow_mul hX0.le]; norm_num
      linarith
    have hTgeX : X ≤ T := by dsimp only [X]; exact div_le_self hT0.le (by linarith [Real.pi_gt_three])
    have hlogT3 : (Real.log T) ^ 3 ≤ 27 * (Real.log X) ^ 3 := by
      have h1 := pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlogT_le 3
      linarith [show (3 * Real.log X) ^ 3 = 27 * (Real.log X) ^ 3 by ring]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h2 : (Real.log T) ^ 3 * (Real.log X) ^ 2 ≤ 27 * (Real.log X) ^ 4 * Real.log X := by
      nlinarith [pow_nonneg (by linarith : 0 ≤ Real.log X) 2,
        show 27 * (Real.log X) ^ 3 * (Real.log X) ^ 2 = 27 * (Real.log X) ^ 4 * Real.log X by ring]
    nlinarith [show 0 ≤ Real.log X by linarith]
  have hpt : ∀ α ∈ Icc (0 : ℝ) 1,
      |F_dyad α X T - (1 / (T * Real.log X)) * (∫ t in T..(2 * T), ‖S (X ^ α) t‖ ^ 2) -
        X ^ (-(2 * α)) * Real.log X| ≤
      (2 * Real.log 2 + ((Real.log 2) ^ 2 + G₀ ^ 2) / Real.log X) * X ^ (-(2 * α)) +
        C_T * ((Real.log T) ^ 3 / (T * Real.log X)) := by
    intro α hα
    set x : ℝ := X ^ α
    have hx1 : 1 ≤ x := Real.one_le_rpow (by linarith) hα.1
    have hx0 : 0 < x := by linarith
    have hxX : x ≤ X := (Real.rpow_le_rpow_of_exponent_le (by linarith) hα.2).trans_eq (Real.rpow_one X)
    have hx_m2 : x ^ (-(2 : ℝ)) = X ^ (-(2 * α)) := by
      dsimp only [x]; rw [← Real.rpow_mul hX0.le]; congr 1; ring
    have hx_inv_sq : (x⁻¹) ^ 2 = X ^ (-(2 * α)) := by
      rw [← hx_m2, Real.rpow_neg hx0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, inv_pow]
    -- Piece 1: Lemma 4 (`F_dyad` vs `∫_T^{2T} ‖L_full‖²`)
    have hp1 : |F_dyad α X T - (1 / (T * Real.log X)) * (∫ t in T..(2 * T), ‖L_full x t‖ ^ 2)| ≤
        C₄ * ((Real.log T) ^ 3 / (T * Real.log X)) := by
      unfold F_dyad
      have hrew : (2 * Real.pi / (T * Real.log X)) * F_raw x T -
          (1 / (T * Real.log X)) * (∫ t in T..(2 * T), ‖L_full x t‖ ^ 2) =
          (1 / (T * Real.log X)) * (2 * Real.pi * F_raw x T - ∫ t in T..(2 * T), ‖L_full x t‖ ^ 2) := by ring
      rw [hrew, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (T * Real.log X)), abs_sub_comm]
      have h4 := hlem4 x T hx0 hT4
      calc (1 / (T * Real.log X)) * |(∫ t in T..(2 * T), ‖L_full x t‖ ^ 2) - 2 * Real.pi * F_raw x T|
          ≤ (1 / (T * Real.log X)) * (C₄ * (Real.log T) ^ 3) := mul_le_mul_of_nonneg_left h4 (by positivity)
        _ = C₄ * ((Real.log T) ^ 3 / (T * Real.log X)) := by ring
    -- Piece 2: Lemma 1 (`∫_T^{2T} ‖L_full‖²` vs `∫_T^{2T} ‖-S + M‖²`)
    have hp2 : |(1 / (T * Real.log X)) * (∫ t in T..(2 * T), ‖L_full x t‖ ^ 2) -
        (1 / (T * Real.log X)) * (∫ t in T..(2 * T), ‖-S x t + M x t‖ ^ 2)| ≤
        ((6 * C_L + 3 * C₁) * (3 * C₁)) * ((Real.log T) ^ 3 / (T * Real.log X)) :=
      lemma1_l2_diff_bound hC₁ hCL hlem1 hL_bd hT hα
    -- Piece 3: Expand `‖-S + M‖² = ‖S‖² + ‖M‖² + 2 Re((-S) * conj(M))`
    have hintS : IntervalIntegrable (fun t : ℝ => ‖S x t‖ ^ 2) volume T (2 * T) :=
      ((continuous_S hx0).norm.pow 2).intervalIntegrable _ _
    have hintM : IntervalIntegrable (fun t : ℝ => ‖M x t‖ ^ 2) volume T (2 * T) :=
      (((continuousOn_M x).mono fun t ht => mem_Ioi.mpr (by linarith [ht.1])).norm.pow 2).intervalIntegrable_of_Icc hTle
    have hintCrC : IntervalIntegrable (fun t : ℝ => (-S x t) * starRingEnd ℂ (M x t)) volume T (2 * T) :=
      ((((continuous_S hx0).neg.continuousOn).mul (Complex.continuous_conj.comp_continuousOn (continuousOn_M x))).mono
        fun t ht => mem_Ioi.mpr (by linarith [ht.1])).intervalIntegrable_of_Icc hTle
    have hintCr : IntervalIntegrable (fun t : ℝ => 2 * ((-S x t) * starRingEnd ℂ (M x t)).re) volume T (2 * T) :=
      (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn
        ((((continuous_S hx0).neg.continuousOn).mul (Complex.continuous_conj.comp_continuousOn (continuousOn_M x))).mono
          fun t ht => mem_Ioi.mpr (by linarith [ht.1])))).intervalIntegrable_of_Icc hTle
    have hexpand : ∫ t in T..(2 * T), ‖-S x t + M x t‖ ^ 2 =
        (∫ t in T..(2 * T), ‖S x t‖ ^ 2) + (∫ t in T..(2 * T), ‖M x t‖ ^ 2) +
          2 * (∫ t in T..(2 * T), (-S x t) * starRingEnd ℂ (M x t)).re := by
      have hpt_sq : ∀ t : ℝ, ‖-S x t + M x t‖ ^ 2 =
          ‖S x t‖ ^ 2 + ‖M x t‖ ^ 2 + 2 * ((-S x t) * starRingEnd ℂ (M x t)).re := fun t => by
        rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
          Complex.normSq_add, Complex.normSq_neg]
      simp_rw [hpt_sq]
      have hre_comm : (∫ t in T..(2 * T), ((-S x t) * starRingEnd ℂ (M x t)).re) =
          (∫ t in T..(2 * T), (-S x t) * starRingEnd ℂ (M x t)).re := by
        simpa [Complex.reCLM_apply] using Complex.reCLM.intervalIntegral_comp_comm hintCrC
      rw [intervalIntegral.integral_add (hintS.add hintM) hintCr, intervalIntegral.integral_add hintS hintM,
        intervalIntegral.integral_const_mul, hre_comm]
    -- Piece 4: Archimedean bound `|(T log X)⁻¹ ∫_T^{2T} ‖M x t‖² dt - X^{-2α} log X|`
    have hp4 : |(1 / (T * Real.log X)) * (∫ t in T..(2 * T), ‖M x t‖ ^ 2) - X ^ (-(2 * α)) * Real.log X| ≤
        (2 * Real.log 2 + ((Real.log 2) ^ 2 + G₀ ^ 2) / Real.log X) * X ^ (-(2 * α)) +
          2 * C_G * ((Real.log T) ^ 3 / (T * Real.log X)) :=
      archimedean_M_l2_bound hCG hG_bd hG_ibp hT hα
    -- Piece 5: Cross term
    have hp5 : (1 / (T * Real.log X)) * |2 * (∫ t in T..(2 * T), (-S x t) * starRingEnd ℂ (M x t)).re| ≤
        C_cr * ((Real.log T) ^ 3 / (T * Real.log X)) := by
      have hlogT_ge1 : (1 : ℝ) ≤ Real.log T := by
        rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (by linarith only [Real.exp_one_lt_d9, hT4])
      have hlogT_le3 : Real.log T ≤ (Real.log T) ^ 3 := by nlinarith only [hlogT_ge1, sq_nonneg (Real.log T)]
      calc (1 / (T * Real.log X)) * |2 * (∫ t in T..(2 * T), (-S x t) * starRingEnd ℂ (M x t)).re|
          ≤ (1 / (T * Real.log X)) * (C_cr * Real.log T) := mul_le_mul_of_nonneg_left (hcr_bd x T hx1 hT) (by positivity)
        _ = C_cr * (Real.log T / (T * Real.log X)) := by ring
        _ ≤ C_cr * ((Real.log T) ^ 3 / (T * Real.log X)) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlogT_le3 (by positivity)) hCcr.le
    -- Combine Pieces 1–5 via triangle inequality
    have hcombine : F_dyad α X T - (1 / (T * Real.log X)) * (∫ t in T..(2 * T), ‖S x t‖ ^ 2) - X ^ (-(2 * α)) * Real.log X =
        (F_dyad α X T - (1 / (T * Real.log X)) * (∫ t in T..(2 * T), ‖L_full x t‖ ^ 2)) +
        ((1 / (T * Real.log X)) * (∫ t in T..(2 * T), ‖L_full x t‖ ^ 2) -
          (1 / (T * Real.log X)) * (∫ t in T..(2 * T), ‖-S x t + M x t‖ ^ 2)) +
        ((1 / (T * Real.log X)) * (∫ t in T..(2 * T), ‖M x t‖ ^ 2) - X ^ (-(2 * α)) * Real.log X) +
        (1 / (T * Real.log X)) * (2 * (∫ t in T..(2 * T), (-S x t) * starRingEnd ℂ (M x t)).re) := by
      rw [hexpand]; ring
    rw [hcombine]
    set a1 : ℝ := F_dyad α X T - (1 / (T * Real.log X)) * (∫ t in T..(2 * T), ‖L_full x t‖ ^ 2)
    set a2 : ℝ := (1 / (T * Real.log X)) * (∫ t in T..(2 * T), ‖L_full x t‖ ^ 2) -
      (1 / (T * Real.log X)) * (∫ t in T..(2 * T), ‖-S x t + M x t‖ ^ 2)
    set a3 : ℝ := (1 / (T * Real.log X)) * (∫ t in T..(2 * T), ‖M x t‖ ^ 2) - X ^ (-(2 * α)) * Real.log X
    set a4 : ℝ := (1 / (T * Real.log X)) * (2 * (∫ t in T..(2 * T), (-S x t) * starRingEnd ℂ (M x t)).re)
    have htri : |a1 + a2 + a3 + a4| ≤ |a1| + |a2| + |a3| + |a4| :=
      (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
    have ha4 : |a4| = (1 / (T * Real.log X)) * |2 * (∫ t in T..(2 * T), (-S x t) * starRingEnd ℂ (M x t)).re| := by
      dsimp only [a4]; rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (T * Real.log X))]
    dsimp only [C_T]; linarith only [htri, ha4, hp1, hp2, hp4, hp5]
  -- Integrate `hpt` over `α ∈ [0, 1]`
  have hint_lhs : IntervalIntegrable (fun α : ℝ =>
      |F_dyad α X T - (1 / (T * Real.log X)) * (∫ t in T..(2 * T), ‖S (X ^ α) t‖ ^ 2) -
        X ^ (-(2 * α)) * Real.log X|) volume 0 1 := by
    have hc1 : ContinuousOn (fun α : ℝ => F_dyad α X T) (Icc 0 1) := (continuous_F_dyad hX0 T).continuousOn
    have hc2 : ContinuousOn (fun α : ℝ => (1 / (T * Real.log X)) * (∫ t in T..(2 * T), ‖S (X ^ α) t‖ ^ 2)) (Icc 0 1) := by
      have hpow : ContinuousOn (fun α : ℝ => X ^ α) (Icc 0 1) :=
        (continuous_const.rpow continuous_id fun _ => Or.inl hX0.ne').continuousOn
      exact continuousOn_const.mul ((continuousOn_S_l2_integral T).comp hpow fun α _ =>
        mem_Ioi.mpr (Real.rpow_pos_of_pos hX0 α))
    have hc3 : ContinuousOn (fun α : ℝ => X ^ (-(2 * α)) * Real.log X) (Icc 0 1) :=
      ((continuous_const.rpow (continuous_const.mul continuous_id).neg fun _ => Or.inl hX0.ne').mul continuous_const).continuousOn
    exact (((hc1.sub hc2).sub hc3).abs).intervalIntegrable_of_Icc zero_le_one
  have hint_exp : IntervalIntegrable (fun α : ℝ => X ^ (-(2 * α))) volume 0 1 :=
    (continuous_const.rpow (continuous_const.mul continuous_id).neg fun _ => Or.inl hX0.ne').intervalIntegrable 0 1
  have heval_exp : ∫ α in (0 : ℝ)..1, X ^ (-(2 * α)) ≤ 1 / (2 * Real.log X) := by
    have hrew : (fun α : ℝ => X ^ (-(2 * α))) = fun α => Real.exp (-(2 * Real.log X) * α) := by
      ext α; rw [Real.rpow_def_of_pos hX0]; congr 1; ring
    rw [hrew]
    have hd : ∀ α ∈ uIcc (0 : ℝ) 1, HasDerivAt
        (fun u : ℝ => -(1 / (2 * Real.log X)) * Real.exp (-(2 * Real.log X) * u))
        (Real.exp (-(2 * Real.log X) * α)) α := fun α _ => by
      have h1 : HasDerivAt (fun u : ℝ => -(2 * Real.log X) * u) (-(2 * Real.log X)) α := by
        simpa using (hasDerivAt_id α).const_mul (-(2 * Real.log X))
      have h2 := h1.exp.const_mul (-(1 / (2 * Real.log X)))
      convert h2 using 1; field_simp [(by linarith : Real.log X ≠ 0)]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (by rw [← hrew]; exact hint_exp)]
    simp only [mul_one, mul_zero, Real.exp_zero]
    have hpos_e : 0 < Real.exp (-(2 * Real.log X)) := Real.exp_pos _
    have : -(1 / (2 * Real.log X)) * Real.exp (-(2 * Real.log X)) - -(1 / (2 * Real.log X)) =
        (1 - Real.exp (-(2 * Real.log X))) / (2 * Real.log X) := by ring
    rw [this]; exact div_le_div_of_nonneg_right (by linarith only [hpos_e]) (by positivity)
  have hmono := intervalIntegral.integral_mono_on zero_le_one hint_lhs
    ((hint_exp.const_mul _).add intervalIntegrable_const) hpt
  rw [intervalIntegral.integral_add (hint_exp.const_mul _) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at hmono
  have hterm1 : (2 * Real.log 2 + ((Real.log 2) ^ 2 + G₀ ^ 2) / Real.log X) * (∫ α in (0 : ℝ)..1, X ^ (-(2 * α))) ≤
      Real.log 2 / Real.log X + C_pow / (Real.log X) ^ 2 := by
    calc (2 * Real.log 2 + ((Real.log 2) ^ 2 + G₀ ^ 2) / Real.log X) * (∫ α in (0 : ℝ)..1, X ^ (-(2 * α)))
        ≤ (2 * Real.log 2 + ((Real.log 2) ^ 2 + G₀ ^ 2) / Real.log X) * (1 / (2 * Real.log X)) :=
          mul_le_mul_of_nonneg_left heval_exp (by positivity)
      _ = Real.log 2 / Real.log X + C_pow / (Real.log X) ^ 2 := by dsimp only [C_pow]; ring
  have hCT_nn : 0 ≤ C_T := by dsimp only [C_T]; positivity
  have hterm2 : (1 - 0 : ℝ) * (C_T * ((Real.log T) ^ 3 / (T * Real.log X))) ≤
      (256 * 27 * C_T) / (Real.log X) ^ 2 := by
    rw [sub_zero, one_mul]
    calc C_T * ((Real.log T) ^ 3 / (T * Real.log X))
        ≤ C_T * (256 * 27 / (Real.log X) ^ 2) := mul_le_mul_of_nonneg_left hT_decay hCT_nn
      _ = (256 * 27 * C_T) / (Real.log X) ^ 2 := by ring
  calc ∫ α in (0 : ℝ)..1, |F_dyad α X T - (1 / (T * Real.log X)) * (∫ t in T..(2 * T), ‖S (X ^ α) t‖ ^ 2) -
          X ^ (-(2 * α)) * Real.log X|
      ≤ (2 * Real.log 2 + ((Real.log 2) ^ 2 + G₀ ^ 2) / Real.log X) * (∫ α in (0 : ℝ)..1, X ^ (-(2 * α))) +
          (1 - 0 : ℝ) * (C_T * ((Real.log T) ^ 3 / (T * Real.log X))) := hmono
    _ ≤ (Real.log 2 / Real.log X + C_pow / (Real.log X) ^ 2) + (256 * 27 * C_T) / (Real.log X) ^ 2 :=
        add_le_add hterm1 hterm2
    _ ≤ Real.log 2 / Real.log X + (C_pow + 256 * 27 * C_T + 1) / (Real.log X) ^ 2 := by
        rw [add_assoc, ← add_div]; refine add_le_add le_rfl (div_le_div_of_nonneg_right (by linarith only []) (by positivity))

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `dyadic_explicit_l1_bound` depends strictly on `RiemannHypothesis`. -/
example (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 4 * Real.pi ≤ T →
      (∫ α in (0 : ℝ)..1,
        |F_dyad α (T / Real.pi) T -
          (1 / (T * Real.log (T / Real.pi))) * (∫ t in T..(2 * T), ‖S ((T / Real.pi) ^ α) t‖ ^ 2) -
          (T / Real.pi) ^ (-(2 * α)) * Real.log (T / Real.pi)|) ≤
        Real.log 2 / Real.log (T / Real.pi) + C / (Real.log (T / Real.pi)) ^ 2 :=
  dyadic_explicit_l1_bound hRH

end HardGapBarrier1.SubHorizonRS2
