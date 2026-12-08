/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import HardGapBarrier1.SubHorizonRS2.T2B_MellinDPart2
import FormalMath.Zeta23.WeilEF.VerticalLine
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Section (`standalone formalization`) — Mellin Inversion for `D(x)` & `Q(x)` (`T2B_MellinD`)

Proves under `RiemannHypothesis` (100% Pure-Mathlib, zero `sorry`, standard axioms only):
1. `D_eq_log_add_error`: `|D x - log x| ≤ C * x^{-1/4}` for all `x ≥ 1` (zero `1/s` residue).
2. `Q_eq_main_add_error`: `|Q x - (4/3) x log x - (8/9) x| ≤ C * x^{3/4}` for all `x ≥ 1`.
3. `D_l1_error`: `∫₀¹ |D(X^α) / log X - α| dα ≤ C / (log X)²` for all `X ≥ 2`.
-/

set_option autoImplicit false

open scoped BigOperators ArithmeticFunction Topology
open Complex MeasureTheory Set Filter

namespace HardGapBarrier1.SubHorizonRS2

noncomputable section

/-- **Main Mellin Diagonal Theorem (`D_eq_log_add_error`):**
Under `RiemannHypothesis`, `D(x) = log x + O_RH(x^{-1/4})` for all `x ≥ 1` (zero `1/s` residue). -/
theorem D_eq_log_add_error (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x → |D x - Real.log x| ≤ C * x ^ (-(1 / 4 : ℝ)) := by
  obtain ⟨C_reg, hC_reg, hL2⟩ := L2_reg_norm_le_log_of_RH hRH
  obtain ⟨hint_log, htop_log, hbot_log⟩ := log_div_one_add_sq_props
  set I₀ : ℝ := ∫ t : ℝ, Real.log (|t| + 3) / (1 + t ^ 2)
  have hI₀_nn : 0 ≤ I₀ := integral_nonneg fun t =>
    div_nonneg (Real.log_nonneg (by linarith [abs_nonneg t])) (by positivity)
  refine ⟨(1 / (2 * Real.pi)) * (4 * (1 + 4 * C_reg) * I₀) + 1, by positivity, fun x hx => ?_⟩
  have hx0 : 0 < x := by linarith
  let H : ℂ → ℂ := fun s => ((1 + 4 * L2_reg (1 + s)) / (4 - s ^ 2)) * (x : ℂ) ^ s
  have hH_diff : ∀ s : ℂ, -(1 / 4 : ℝ) ≤ s.re → s.re ≤ 1 → DifferentiableAt ℂ H s := by
    intro s hs_lo hs_hi
    have hL : DifferentiableAt ℂ (fun u => L2_reg (1 + u)) s :=
      (L2_reg_differentiableAt hRH (by simp; linarith)).comp s (differentiableAt_id.const_add 1)
    have hden : (4 : ℂ) - s ^ 2 ≠ 0 := by
      have hge := norm_four_sub_sq_ge (σ := s.re) (t := s.im) hs_lo (by linarith)
      rw [show ((s.re : ℂ) + (s.im : ℂ) * Complex.I) = s from Complex.re_add_im s] at hge
      intro h; rw [h, norm_zero] at hge; nlinarith [sq_nonneg s.im]
    have hcp : DifferentiableAt ℂ (fun u : ℂ => (x : ℂ) ^ u) s :=
      differentiableAt_id.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hx0.ne'))
    have hden_diff : DifferentiableAt ℂ (fun u : ℂ => (4 : ℂ) - u ^ 2) s :=
      (differentiableAt_const (4 : ℂ)).sub (differentiableAt_id.pow 2)
    exact (((hL.const_mul (4 : ℂ)).const_add (1 : ℂ)).div hden_diff hden).mul hcp
  have hH_bd : ∀ (σ t : ℝ), -(1 / 4 : ℝ) ≤ σ → σ ≤ 1 →
      ‖H ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        (4 * (1 + 4 * C_reg) * x ^ σ) * (Real.log (|t| + 3) / (1 + t ^ 2)) := by
    intro σ t hlo hhi
    dsimp only [H]
    rw [norm_mul, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hx0]
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero]
    have hden := norm_four_sub_sq_ge (σ := σ) (t := t) hlo (by linarith)
    have hL := hL2 (1 + ((σ : ℂ) + (t : ℂ) * Complex.I)) (by simp; linarith) (by simp; linarith)
    rw [show (1 + ((σ : ℂ) + (t : ℂ) * Complex.I)).im = t by simp] at hL
    have hlog1 : (1 : ℝ) ≤ Real.log (|t| + 3) := by
      have : Real.exp 1 ≤ |t| + 3 := by linarith [abs_nonneg t, Real.exp_one_lt_d9]
      rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) this
    have hnum : ‖(1 : ℂ) + 4 * L2_reg (1 + ((σ : ℂ) + (t : ℂ) * Complex.I))‖ ≤
        (1 + 4 * C_reg) * Real.log (|t| + 3) := by
      calc ‖(1 : ℂ) + 4 * L2_reg (1 + ((σ : ℂ) + (t : ℂ) * Complex.I))‖
          ≤ ‖(1 : ℂ)‖ + ‖(4 : ℂ) * L2_reg (1 + ((σ : ℂ) + (t : ℂ) * Complex.I))‖ := norm_add_le _ _
        _ = 1 + 4 * ‖L2_reg (1 + ((σ : ℂ) + (t : ℂ) * Complex.I))‖ := by rw [norm_one, norm_mul]; norm_num
        _ ≤ (1 + 4 * C_reg) * Real.log (|t| + 3) := by nlinarith
    calc ‖(1 : ℂ) + 4 * L2_reg (1 + ((σ : ℂ) + (t : ℂ) * Complex.I))‖ /
          ‖(4 : ℂ) - ((σ : ℂ) + (t : ℂ) * Complex.I) ^ 2‖ * x ^ σ
        ≤ ((1 + 4 * C_reg) * Real.log (|t| + 3)) / ((1 / 4 : ℝ) * (1 + t ^ 2)) * x ^ σ :=
          mul_le_mul_of_nonneg_right (div_le_div₀ (by positivity) hnum (by positivity) hden)
            (Real.rpow_nonneg hx0.le _)
      _ = (4 * (1 + 4 * C_reg) * x ^ σ) * (Real.log (|t| + 3) / (1 + t ^ 2)) := by field_simp
  have hshift := Zeta23.WeilEF.vertical_line_shift (f := H) (a := -(1 / 4 : ℝ)) (b := 1) (by norm_num)
    hH_diff (φ := fun t => (4 * (1 + 4 * C_reg) * x) * (Real.log (|t| + 3) / (1 + t ^ 2)))
    (hint_log.const_mul _)
    (fun σ t hlo hhi => (hH_bd σ t hlo hhi).trans (by
      have hxσ : x ^ σ ≤ x := by
        calc x ^ σ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx hhi
          _ = x := Real.rpow_one x
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hxσ (by positivity))
        (div_nonneg (Real.log_nonneg (by linarith [abs_nonneg t])) (by positivity))))
    (by simpa using htop_log.const_mul (4 * (1 + 4 * C_reg) * x))
    (by simpa using hbot_log.const_mul (4 * (1 + 4 * C_reg) * x))
  have hlhs : (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ, H (((1 : ℝ) : ℂ) + (t : ℂ) * Complex.I) =
      ((D x - Real.log x : ℝ) : ℂ) := by
    rw [Complex.ofReal_sub, D_eq_mellin_integral hx0, ← inv_laplace_sq_pos one_pos hx, ← mul_sub]
    congr 1
    have hH1_int : Integrable (fun t : ℝ => H (((1 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) :=
      Zeta23.WeilEF.integrable_line (fun t => hH_diff _ (by simp; norm_num) (by simp))
        (hint_log.const_mul (4 * (1 + 4 * C_reg) * x))
        (fun t => by simpa [Real.rpow_one] using hH_bd 1 t (by norm_num) le_rfl)
    have hP_int : Integrable (fun t : ℝ =>
        (x : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I) / (((1 : ℂ) + (t : ℂ) * Complex.I) ^ 2)) := by
      have hmaj : Integrable (fun t : ℝ => x * (1 + t ^ 2)⁻¹) := integrable_inv_one_add_sq.const_mul x
      refine hmaj.mono' ?_ (Eventually.of_forall fun t => ?_)
      · have hcp : Continuous (fun t : ℝ => (x : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I)) := by
          have heq : (fun t : ℝ => (x : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I)) =
              fun t : ℝ => Complex.exp (Complex.log (x : ℂ) * ((1 : ℂ) + (t : ℂ) * Complex.I)) := by
            ext t; exact Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx0.ne') _
          rw [heq]
          exact Complex.continuous_exp.comp
            (continuous_const.mul (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)))
        have hsq : Continuous (fun t : ℝ => ((1 : ℂ) + (t : ℂ) * Complex.I) ^ 2) :=
          (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).pow 2
        refine (Continuous.div hcp hsq fun t => pow_ne_zero 2 ?_).aestronglyMeasurable
        intro h; have := congrArg Complex.re h; simp at this
      · rw [norm_div, norm_pow, Complex.norm_cpow_eq_rpow_re_of_pos hx0, ← Complex.normSq_eq_norm_sq,
          Complex.normSq_apply]
        have hre : ((1 : ℂ) + (t : ℂ) * Complex.I).re = 1 := by simp
        have him : ((1 : ℂ) + (t : ℂ) * Complex.I).im = t := by simp
        rw [hre, him, Real.rpow_one, div_eq_mul_inv]; exact le_of_eq (by ring)
    have hpt : ∀ t : ℝ, H (((1 : ℝ) : ℂ) + (t : ℂ) * Complex.I) =
        (4 / (4 - ((1 : ℂ) + (t : ℂ) * Complex.I) ^ 2)) *
          (x : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I) * L2 (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) -
        (x : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I) / (((1 : ℂ) + (t : ℂ) * Complex.I) ^ 2) := by
      intro t
      set s : ℂ := (1 : ℂ) + (t : ℂ) * Complex.I
      have hs1 : 1 + s = ((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I := by push_cast [s]; ring
      have hL := L2_eq_inv_sq_add_L2_reg (w := ((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) (by simp)
      rw [show (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) - 1 = s by push_cast [s]; ring, ← hs1] at hL
      have hs0 : s ≠ 0 := fun h => by have := congrArg Complex.re h; simp [s] at this
      have h4s : (4 : ℂ) - s ^ 2 ≠ 0 := by
        have hge := norm_four_sub_sq_ge (σ := 1) (t := t) (by norm_num) (by norm_num)
        intro h; rw [show ((1 : ℝ) : ℂ) = (1 : ℂ) by norm_num] at hge
        rw [h, norm_zero] at hge; nlinarith [sq_nonneg t]
      dsimp only [H]; rw [show (((1 : ℝ) : ℂ) + (t : ℂ) * Complex.I) = s by simp [s], ← hs1, hL]
      field_simp [hs0, h4s]; ring
    have hadd_int : Integrable (fun t : ℝ =>
        (4 / (4 - ((1 : ℂ) + (t : ℂ) * Complex.I) ^ 2)) *
          (x : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I) * L2 (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) :=
      (hH1_int.add hP_int).congr (Eventually.of_forall fun t => by simp only [Pi.add_apply, hpt t]; ring)
    simp only [Complex.ofReal_one]
    rw [← integral_sub hadd_int hP_int]
    exact integral_congr_ae (Eventually.of_forall fun t => by simpa [Complex.ofReal_one] using hpt t)
  have hnorm_eq : |D x - Real.log x| = ‖((D x - Real.log x : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm_eq, ← hlhs, hshift, norm_mul,
    show ‖(1 / (2 * Real.pi) : ℂ)‖ = 1 / (2 * Real.pi) by
      rw [show (1 / (2 * Real.pi) : ℂ) = ((1 / (2 * Real.pi) : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]]
  have hint_bd : ‖∫ t : ℝ, H (((-(1 / 4 : ℝ) : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      (4 * (1 + 4 * C_reg) * x ^ (-(1 / 4 : ℝ))) * I₀ := by
    calc ‖∫ t : ℝ, H (((-(1 / 4 : ℝ) : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖
        ≤ ∫ t : ℝ, ‖H (((-(1 / 4 : ℝ) : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ t : ℝ, (4 * (1 + 4 * C_reg) * x ^ (-(1 / 4 : ℝ))) * (Real.log (|t| + 3) / (1 + t ^ 2)) :=
          integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
            (hint_log.const_mul _) (Eventually.of_forall fun t => hH_bd (-(1 / 4)) t le_rfl (by norm_num))
      _ = (4 * (1 + 4 * C_reg) * x ^ (-(1 / 4 : ℝ))) * I₀ := integral_const_mul _ _
  have hmul := mul_le_mul_of_nonneg_left hint_bd (by positivity : (0 : ℝ) ≤ 1 / (2 * Real.pi))
  have hx_nn : 0 ≤ x ^ (-(1 / 4 : ℝ)) := Real.rpow_nonneg hx0.le _
  nlinarith

/-- **Mellin Second-Moment Theorem (`Q_eq_main_add_error`):**
Under `RiemannHypothesis`, `Q(x) = (4/3) x log x + (8/9) x + O_RH(x^{3/4})` for all `x ≥ 1`. -/
theorem Q_eq_main_add_error (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x →
      |Q x - (4 / 3 : ℝ) * x * Real.log x - (8 / 9 : ℝ) * x| ≤ C * x ^ ((3 / 4 : ℝ)) := by
  obtain ⟨C_reg, hC_reg, hL2⟩ := L2_reg_norm_le_log_of_RH hRH
  obtain ⟨hint_log, htop_log, hbot_log⟩ := log_div_one_add_sq_props
  set I₀ : ℝ := ∫ t : ℝ, Real.log (|t| + 3) / (1 + t ^ 2)
  have hI₀_nn : 0 ≤ I₀ := integral_nonneg fun t =>
    div_nonneg (Real.log_nonneg (by linarith [abs_nonneg t])) (by positivity)
  set K_Q : ℝ := 16 * C_reg + 20
  refine ⟨(1 / (2 * Real.pi)) * (K_Q * I₀) + 2, by positivity, fun x hx => ?_⟩
  have hx0 : 0 < x := by linarith
  let H : ℂ → ℂ := fun s =>
    ((4 / (4 - s ^ 2)) * L2_reg s + 4 * (7 * s + 13) / (9 * (4 - s ^ 2) * (s + 1))) * (x : ℂ) ^ s
  have hH_diff : ∀ s : ℂ, (3 / 4 : ℝ) ≤ s.re → s.re ≤ 3 / 2 → DifferentiableAt ℂ H s := by
    intro s hs_lo hs_hi
    have h4s : (4 : ℂ) - s ^ 2 ≠ 0 := by
      have hge := norm_four_sub_sq_ge (σ := s.re) (t := s.im) (by linarith) hs_hi
      rw [show ((s.re : ℂ) + (s.im : ℂ) * Complex.I) = s from Complex.re_add_im s] at hge
      intro h; rw [h, norm_zero] at hge; nlinarith [sq_nonneg s.im]
    have hs1 : s + 1 ≠ 0 := fun h => by have := congrArg Complex.re h; simp at this; linarith
    have hid : DifferentiableAt ℂ (fun u : ℂ => u) s := differentiableAt_id
    have hden_diff : DifferentiableAt ℂ (fun u : ℂ => (4 : ℂ) - u ^ 2) s :=
      (differentiableAt_const (4 : ℂ)).sub (hid.pow 2)
    have h1 : DifferentiableAt ℂ (fun u : ℂ => ((4 : ℂ) / ((4 : ℂ) - u ^ 2)) * L2_reg u) s :=
      ((differentiableAt_const (4 : ℂ)).div hden_diff h4s).mul
        (L2_reg_differentiableAt hRH (by linarith))
    have h2_num : DifferentiableAt ℂ (fun u : ℂ => (4 : ℂ) * ((7 : ℂ) * u + (13 : ℂ))) s :=
      ((hid.const_mul (7 : ℂ)).add (differentiableAt_const (13 : ℂ))).const_mul (4 : ℂ)
    have h2_den : DifferentiableAt ℂ (fun u : ℂ => (9 : ℂ) * ((4 : ℂ) - u ^ 2) * (u + (1 : ℂ))) s :=
      (hden_diff.const_mul (9 : ℂ)).mul (hid.add (differentiableAt_const (1 : ℂ)))
    have h2 : DifferentiableAt ℂ (fun u : ℂ => (4 : ℂ) * ((7 : ℂ) * u + (13 : ℂ)) / ((9 : ℂ) * ((4 : ℂ) - u ^ 2) * (u + (1 : ℂ)))) s :=
      h2_num.div h2_den (mul_ne_zero (mul_ne_zero (by norm_num) h4s) hs1)
    exact (h1.add h2).mul (hid.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hx0.ne')))
  have hH_bd : ∀ (σ t : ℝ), (3 / 4 : ℝ) ≤ σ → σ ≤ 3 / 2 →
      ‖H ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        (K_Q * x ^ σ) * (Real.log (|t| + 3) / (1 + t ^ 2)) := by
    intro σ t hlo hhi
    set s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
    have hden := norm_four_sub_sq_ge (σ := σ) (t := t) (by linarith) hhi
    have hL := hL2 s (by simp [s]; linarith) (by simp [s]; linarith)
    rw [show s.im = t by simp [s]] at hL
    have hlog1 : (1 : ℝ) ≤ Real.log (|t| + 3) := by
      have : Real.exp 1 ≤ |t| + 3 := by linarith [abs_nonneg t, Real.exp_one_lt_d9]
      rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) this
    have ht1 : ‖(4 / (4 - s ^ 2)) * L2_reg s‖ ≤ 16 * C_reg * (Real.log (|t| + 3) / (1 + t ^ 2)) := by
      rw [norm_mul, norm_div, show ‖(4 : ℂ)‖ = 4 by norm_num]
      calc 4 / ‖(4 : ℂ) - s ^ 2‖ * ‖L2_reg s‖
          ≤ 4 / ((1 / 4 : ℝ) * (1 + t ^ 2)) * (C_reg * Real.log (|t| + 3)) :=
            mul_le_mul (div_le_div_of_nonneg_left (by norm_num) (by positivity) hden)
              hL (norm_nonneg _) (by positivity)
        _ = 16 * C_reg * (Real.log (|t| + 3) / (1 + t ^ 2)) := by field_simp; ring
    have ht2 : ‖4 * (7 * s + 13) / (9 * (4 - s ^ 2) * (s + 1))‖ ≤
        20 * (Real.log (|t| + 3) / (1 + t ^ 2)) := by
      have hfrac : ‖(7 * s + 13) / (s + 1)‖ ≤ 11 := by
        have hsp : (7 / 4 : ℝ) ≤ ‖s + 1‖ := by
          have := Complex.abs_re_le_norm (s + 1); simp [s] at this; linarith [le_abs_self (σ + 1)]
        have hs1 : s + 1 ≠ 0 := fun h => by rw [h, norm_zero] at hsp; linarith
        rw [show (7 * s + 13) / (s + 1) = 7 + 6 / (s + 1) by field_simp [hs1]; ring]
        calc ‖(7 : ℂ) + 6 / (s + 1)‖ ≤ ‖(7 : ℂ)‖ + ‖(6 : ℂ) / (s + 1)‖ := norm_add_le _ _
          _ = 7 + 6 / ‖s + 1‖ := by rw [norm_div]; norm_num
          _ ≤ 7 + 6 / (7 / 4) := by gcongr
          _ ≤ 11 := by norm_num
      have h4s_ne : (4 : ℂ) - s ^ 2 ≠ 0 := by
        intro h; rw [show s = ((σ : ℂ) + (t : ℂ) * Complex.I) from rfl] at h
        rw [h, norm_zero] at hden; nlinarith [sq_nonneg t]
      have hs1_ne : s + 1 ≠ 0 := by
        intro h; have := congrArg Complex.re h; simp [s] at this; linarith
      rw [show 4 * (7 * s + 13) / (9 * (4 - s ^ 2) * (s + 1)) =
          (4 / 9 : ℂ) * (1 / (4 - s ^ 2)) * ((7 * s + 13) / (s + 1)) by field_simp [h4s_ne, hs1_ne],
        norm_mul, norm_mul, show ‖(4 / 9 : ℂ)‖ = 4 / 9 by norm_num, norm_div, norm_one]
      calc (4 / 9 : ℝ) * (1 / ‖(4 : ℂ) - s ^ 2‖) * ‖(7 * s + 13) / (s + 1)‖
          ≤ (4 / 9 : ℝ) * (1 / ((1 / 4 : ℝ) * (1 + t ^ 2))) * 11 :=
            mul_le_mul (mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_left zero_le_one (by positivity) hden) (by norm_num))
              hfrac (norm_nonneg _) (by positivity)
        _ = (176 / 9 : ℝ) / (1 + t ^ 2) := by field_simp; ring
        _ ≤ (20 * Real.log (|t| + 3)) / (1 + t ^ 2) :=
            div_le_div_of_nonneg_right (by linarith) (by positivity)
        _ = 20 * (Real.log (|t| + 3) / (1 + t ^ 2)) := by ring
    dsimp only [H]
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0]
    change ‖(4 / (4 - s ^ 2)) * L2_reg s + 4 * (7 * s + 13) / (9 * (4 - s ^ 2) * (s + 1))‖ * x ^ s.re ≤ _
    rw [show s.re = σ by simp [s]]
    have hadd := (norm_add_le _ _).trans (add_le_add ht1 ht2)
    calc ‖(4 / (4 - s ^ 2)) * L2_reg s + 4 * (7 * s + 13) / (9 * (4 - s ^ 2) * (s + 1))‖ * x ^ σ
        ≤ (16 * C_reg * (Real.log (|t| + 3) / (1 + t ^ 2)) + 20 * (Real.log (|t| + 3) / (1 + t ^ 2))) *
            x ^ σ := mul_le_mul_of_nonneg_right hadd (Real.rpow_nonneg hx0.le _)
      _ = (K_Q * x ^ σ) * (Real.log (|t| + 3) / (1 + t ^ 2)) := by ring
  have hshift := Zeta23.WeilEF.vertical_line_shift (f := H) (a := 3 / 4) (b := 3 / 2) (by norm_num)
    hH_diff (φ := fun t => (K_Q * x ^ ((3 / 2 : ℝ))) * (Real.log (|t| + 3) / (1 + t ^ 2)))
    (hint_log.const_mul _)
    (fun σ t hlo hhi => (hH_bd σ t hlo hhi).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx hhi) (by positivity))
      (div_nonneg (Real.log_nonneg (by linarith [abs_nonneg t])) (by positivity))))
    (by simpa using htop_log.const_mul (K_Q * x ^ ((3 / 2 : ℝ))))
    (by simpa using hbot_log.const_mul (K_Q * x ^ ((3 / 2 : ℝ))))
  have hlhs : (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ, H (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) =
      ((Q x - (4 / 3 : ℝ) * x * Real.log x - (8 / 9 : ℝ) * (x - x⁻¹) : ℝ) : ℂ) := by
    have hP1 : (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ,
        (4 / 3 : ℂ) * ((x : ℂ) ^ (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) /
          ((((3 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) - 1) ^ 2) =
        (((4 / 3 : ℝ) * x * Real.log x : ℝ) : ℂ) := by
      have hmul := congrArg (fun z : ℂ => (4 / 3 : ℂ) * (x : ℂ) * z)
        (inv_laplace_sq_pos (a := 1 / 2) (by norm_num) hx)
      rw [show (4 / 3 : ℂ) * (x : ℂ) * (Real.log x : ℂ) = (((4 / 3 : ℝ) * x * Real.log x : ℝ) : ℂ) by
        push_cast; ring] at hmul
      rw [← hmul, mul_left_comm]
      apply congrArg ((1 / (2 * (Real.pi : ℂ))) * ·)
      rw [← Zeta23.EF.cintegral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      dsimp only
      have hcp : (x : ℂ) ^ (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) =
          (x : ℂ) * (x : ℂ) ^ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) := by
        rw [show ((3 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I =
            1 + (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) by push_cast; ring,
          Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hx0.ne'), Complex.cpow_one]
      rw [hcp, show (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) - 1 =
          (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) by push_cast; ring]; ring
    have hP2 : (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ,
        (8 / 9 : ℂ) * (2 * (x : ℂ) ^ (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) /
          (((((3 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) - 1) *
            ((((3 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) + 1))) =
        (((8 / 9 : ℝ) * (x - x⁻¹) : ℝ) : ℂ) := by
      have hmul := congrArg (fun z : ℂ => (8 / 9 : ℂ) * z)
        (inv_laplace_two_poles_right (c := 3 / 2) (by norm_num) hx)
      rw [show (8 / 9 : ℂ) * ((x - x⁻¹ : ℝ) : ℂ) = (((8 / 9 : ℝ) * (x - x⁻¹) : ℝ) : ℂ) by
        push_cast; ring] at hmul
      rw [← hmul, mul_left_comm]
      apply congrArg ((1 / (2 * (Real.pi : ℂ))) * ·)
      exact Zeta23.EF.cintegral_const_mul _ _
    rw [Complex.ofReal_sub, Complex.ofReal_sub, Q_eq_mellin_integral hx0, ← hP1, ← hP2,
      ← mul_sub, ← mul_sub]
    apply congrArg ((1 / (2 * (Real.pi : ℂ))) * ·)
    have hH_int : Integrable (fun t : ℝ => H (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) :=
      Zeta23.WeilEF.integrable_line (fun t => hH_diff _ (by simp; norm_num) (by simp))
        (hint_log.const_mul (K_Q * x ^ ((3 / 2 : ℝ))))
        (fun t => hH_bd (3 / 2) t (by norm_num) le_rfl)
    have hcp_cont : Continuous (fun t : ℝ => (x : ℂ) ^ (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) := by
      have heq : (fun t : ℝ => (x : ℂ) ^ (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) =
          fun t : ℝ => Complex.exp (Complex.log (x : ℂ) * (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) := by
        ext t; exact Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx0.ne') _
      rw [heq]
      exact Complex.continuous_exp.comp
        (continuous_const.mul (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)))
    have hP1_int : Integrable (fun t : ℝ =>
        (4 / 3 : ℂ) * ((x : ℂ) ^ (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) /
          ((((3 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) - 1) ^ 2)) := by
      refine (integrable_inv_one_add_sq.const_mul (16 / 3 * x ^ ((3 / 2 : ℝ)))).mono' ?_
        (Eventually.of_forall fun t => ?_)
      · refine (continuous_const.mul (Continuous.div hcp_cont
          (((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).sub continuous_const).pow 2)
          fun t => pow_ne_zero 2 (fun h => by have := congrArg Complex.re h; simp at this; norm_num at this))).aestronglyMeasurable
      · rw [norm_mul, show ‖(4 / 3 : ℂ)‖ = 4 / 3 by norm_num, norm_div, norm_pow,
          Complex.norm_cpow_eq_rpow_re_of_pos hx0,
          ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
          show ((((3 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) - 1).re = 1 / 2 by simp; norm_num,
          show ((((3 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) - 1).im = t by simp,
          show (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I).re = 3 / 2 by simp]
        calc (4 / 3 : ℝ) * (x ^ ((3 / 2 : ℝ)) / ((1 / 2) * (1 / 2) + t * t))
            ≤ (4 / 3 : ℝ) * (x ^ ((3 / 2 : ℝ)) / ((1 / 4 : ℝ) * (1 + t ^ 2))) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (Real.rpow_nonneg hx0.le _)
                (by positivity) (by nlinarith)) (by norm_num)
          _ = (16 / 3 * x ^ ((3 / 2 : ℝ))) * (1 + t ^ 2)⁻¹ := by field_simp; ring
    have hP2_int : Integrable (fun t : ℝ =>
        (8 / 9 : ℂ) * (2 * (x : ℂ) ^ (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) /
          (((((3 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) - 1) *
            ((((3 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) + 1)))) := by
      refine (integrable_inv_one_add_sq.const_mul (64 / 9 * x ^ ((3 / 2 : ℝ)))).mono' ?_
        (Eventually.of_forall fun t => ?_)
      · refine (continuous_const.mul (Continuous.div (continuous_const.mul hcp_cont)
          (((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).sub continuous_const).mul
            ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).add continuous_const))
          fun t => mul_ne_zero (fun h => by have := congrArg Complex.re h; simp at this; norm_num at this)
            (fun h => by have := congrArg Complex.re h; simp at this; norm_num at this))).aestronglyMeasurable
      · rw [norm_mul, show ‖(8 / 9 : ℂ)‖ = 8 / 9 by norm_num, norm_div, norm_mul, norm_mul,
          Complex.norm_cpow_eq_rpow_re_of_pos hx0,
          show (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I).re = 3 / 2 by simp,
          show ‖(2 : ℂ)‖ = 2 by norm_num]
        have h1 : (1 / 4 : ℝ) * (1 + t ^ 2) ≤ ‖(((3 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) - 1‖ ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
            show ((((3 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) - 1).re = 1 / 2 by simp; norm_num,
            show ((((3 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) - 1).im = t by simp]; nlinarith
        have h2 : (1 / 4 : ℝ) * (1 + t ^ 2) ≤ ‖(((3 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) + 1‖ ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
            show ((((3 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) + 1).re = 5 / 2 by simp; norm_num,
            show ((((3 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) + 1).im = t by simp]; nlinarith
        have hprod : (1 / 4 : ℝ) * (1 + t ^ 2) ≤
            ‖(((3 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) - 1‖ *
              ‖(((3 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) + 1‖ := by
          have hnn : 0 ≤ ‖(((3 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) - 1‖ *
              ‖(((3 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) + 1‖ := by positivity
          have hsq := mul_le_mul h1 h2 (by positivity) (by positivity)
          nlinarith
        calc (8 / 9 : ℝ) * (2 * x ^ ((3 / 2 : ℝ)) /
              (‖(((3 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) - 1‖ *
                ‖(((3 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) + 1‖))
            ≤ (8 / 9 : ℝ) * (2 * x ^ ((3 / 2 : ℝ)) / ((1 / 4 : ℝ) * (1 + t ^ 2))) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) (by positivity) hprod)
                (by norm_num)
          _ = (64 / 9 * x ^ ((3 / 2 : ℝ))) * (1 + t ^ 2)⁻¹ := by field_simp; ring
    have hpt : ∀ t : ℝ, H (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) =
        ((4 / (4 - (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) ^ 2)) *
          (x : ℂ) ^ (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
          L2 (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) -
        (4 / 3 : ℂ) * ((x : ℂ) ^ (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) /
          ((((3 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) - 1) ^ 2)) -
        (8 / 9 : ℂ) * (2 * (x : ℂ) ^ (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) /
          (((((3 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) - 1) *
            ((((3 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) + 1))) := by
      intro t
      set s : ℂ := ((3 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I
      have hL := L2_eq_inv_sq_add_L2_reg (w := s) (by simp [s]; norm_num)
      have hs1 : s - 1 ≠ 0 := fun h => by have := congrArg Complex.re h; simp [s] at this; norm_num at this
      have hsp1 : s + 1 ≠ 0 := fun h => by have := congrArg Complex.re h; simp [s] at this; norm_num at this
      have h4s : (4 : ℂ) - s ^ 2 ≠ 0 := by
        have hge := norm_four_sub_sq_ge (σ := 3 / 2) (t := t) (by norm_num) le_rfl
        intro h; rw [show s = ((3 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I from rfl] at h
        rw [h, norm_zero] at hge; nlinarith [sq_nonneg t]
      dsimp only [H]; rw [hL]; field_simp [hs1, hsp1, h4s]; ring
    have hQ_int : Integrable (fun t : ℝ =>
        (4 / (4 - (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) ^ 2)) *
          (x : ℂ) ^ (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
          L2 (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) :=
      ((hH_int.add hP2_int).add hP1_int).congr (Eventually.of_forall fun t => by simp only [Pi.add_apply, hpt t]; ring)
    have hQP1_int : Integrable (fun t : ℝ =>
        (4 / (4 - (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) ^ 2)) *
          (x : ℂ) ^ (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
          L2 (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) -
        (4 / 3 : ℂ) * ((x : ℂ) ^ (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) /
          ((((3 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) - 1) ^ 2)) := hQ_int.sub hP1_int
    rw [← integral_sub hQ_int hP1_int, ← integral_sub hQP1_int hP2_int]
    exact integral_congr_ae (Eventually.of_forall hpt)
  have hbound_shift : |Q x - (4 / 3 : ℝ) * x * Real.log x - (8 / 9 : ℝ) * (x - x⁻¹)| ≤
      (1 / (2 * Real.pi)) * (K_Q * x ^ ((3 / 4 : ℝ)) * I₀) := by
    have hnorm_eq : |Q x - (4 / 3 : ℝ) * x * Real.log x - (8 / 9 : ℝ) * (x - x⁻¹)| =
        ‖((Q x - (4 / 3 : ℝ) * x * Real.log x - (8 / 9 : ℝ) * (x - x⁻¹) : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm_eq, ← hlhs, hshift, norm_mul,
      show ‖(1 / (2 * Real.pi) : ℂ)‖ = 1 / (2 * Real.pi) by
        rw [show (1 / (2 * Real.pi) : ℂ) = ((1 / (2 * Real.pi) : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ‖∫ t : ℝ, H (((3 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖
        ≤ ∫ t : ℝ, ‖H (((3 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ t : ℝ, (K_Q * x ^ ((3 / 4 : ℝ))) * (Real.log (|t| + 3) / (1 + t ^ 2)) :=
          integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
            (hint_log.const_mul _) (Eventually.of_forall fun t => hH_bd (3 / 4) t le_rfl (by norm_num))
      _ = K_Q * x ^ ((3 / 4 : ℝ)) * I₀ := integral_const_mul _ _
  have hinv_le : (8 / 9 : ℝ) * x⁻¹ ≤ x ^ ((3 / 4 : ℝ)) := by
    have h1 : x⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hx
    have h2 : (1 : ℝ) ≤ x ^ ((3 / 4 : ℝ)) := Real.one_le_rpow hx (by norm_num)
    linarith
  have htri : |Q x - (4 / 3 : ℝ) * x * Real.log x - (8 / 9 : ℝ) * x| ≤
      |Q x - (4 / 3 : ℝ) * x * Real.log x - (8 / 9 : ℝ) * (x - x⁻¹)| + (8 / 9 : ℝ) * x⁻¹ := by
    rw [show Q x - (4 / 3 : ℝ) * x * Real.log x - (8 / 9 : ℝ) * x =
        (Q x - (4 / 3 : ℝ) * x * Real.log x - (8 / 9 : ℝ) * (x - x⁻¹)) - (8 / 9 : ℝ) * x⁻¹ by ring]
    calc |(Q x - 4 / 3 * x * Real.log x - 8 / 9 * (x - x⁻¹)) - 8 / 9 * x⁻¹|
        ≤ |Q x - 4 / 3 * x * Real.log x - 8 / 9 * (x - x⁻¹)| + |8 / 9 * x⁻¹| := abs_sub _ _
      _ = _ := by rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 8 / 9 * x⁻¹)]
  have hx34 : 0 ≤ x ^ ((3 / 4 : ℝ)) := Real.rpow_nonneg hx0.le _
  nlinarith

/-- `D(x)` is continuous on `(0, ∞)`. -/
lemma continuousOn_D : ContinuousOn D (Ioi (0 : ℝ)) := by
  intro x hx
  have hx0 : 0 < x := mem_Ioi.mp hx
  have hnbhd : Ioo (x / 2) (2 * x) ∈ 𝓝 x := Ioo_mem_nhds (by linarith) (by linarith)
  have hcont : ContinuousOn D (Ioo (x / 2) (2 * x)) := by
    have hsum_maj : Summable (fun n : ℕ => (64 * (2 * x) ^ 2) * ((n : ℝ) ^ ((7 : ℝ) / 4))⁻¹) :=
      (Real.summable_nat_rpow_inv.mpr (by norm_num)).mul_left _
    refine continuousOn_tsum (fun n => ?_) hsum_maj (fun n y hy => ?_)
    · have h1 : ContinuousOn (fun y : ℝ => montgomeryWeight y n) (Ioo (x / 2) (2 * x)) :=
        ((continuousOn_const (c := (n : ℝ))).div (continuousOn_id (s := Ioo (x / 2) (2 * x)))
          fun y hy => (by linarith [hy.1] : y ≠ 0)).inf
          ((continuousOn_id (s := Ioo (x / 2) (2 * x))).div_const (n : ℝ))
      exact continuousOn_const.mul (h1.pow 2)
    · rw [Real.norm_of_nonneg (by positivity)]
      rcases eq_or_ne n 0 with rfl | hn
      · simp
      have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
      have hy0 : 0 < y := by linarith [hy.1]
      have hdiv : Λ n ^ 2 / (n : ℝ) ≤ Real.log n ^ 2 :=
        (div_le_self (sq_nonneg _) hn1).trans
          (pow_le_pow_left₀ ArithmeticFunction.vonMangoldt_nonneg ArithmeticFunction.vonMangoldt_le_log 2)
      have hw : (montgomeryWeight y n) ^ 2 ≤ (2 * x / (n : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (montgomeryWeight_nonneg hy0 n)
          ((montgomeryWeight_le_div n).trans (div_le_div_of_nonneg_right hy.2.le hn0.le)) 2
      calc (Λ n ^ 2 / (n : ℝ)) * (montgomeryWeight y n) ^ 2
          ≤ Real.log n ^ 2 * (2 * x / (n : ℝ)) ^ 2 := mul_le_mul hdiv hw (sq_nonneg _) (sq_nonneg _)
        _ ≤ (64 * (n : ℝ) ^ ((1 : ℝ) / 4)) * ((2 * x) ^ 2 / (n : ℝ) ^ 2) := by
            rw [div_pow]; exact mul_le_mul_of_nonneg_right (log_sq_le_rpow_quarter n) (by positivity)
        _ = (64 * (2 * x) ^ 2) * ((n : ℝ) ^ ((7 : ℝ) / 4))⁻¹ := by
            have hpow : (n : ℝ) ^ ((1 : ℝ) / 4) / (n : ℝ) ^ 2 = ((n : ℝ) ^ ((7 : ℝ) / 4))⁻¹ := by
              rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_sub hn0, ← Real.rpow_neg hn0.le]; norm_num
            calc (64 * (n : ℝ) ^ ((1 : ℝ) / 4)) * ((2 * x) ^ 2 / (n : ℝ) ^ 2)
                = (64 * (2 * x) ^ 2) * ((n : ℝ) ^ ((1 : ℝ) / 4) / (n : ℝ) ^ 2) := by ring
              _ = (64 * (2 * x) ^ 2) * ((n : ℝ) ^ ((7 : ℝ) / 4))⁻¹ := by rw [hpow]
  exact (hcont.continuousAt hnbhd).continuousWithinAt

/-- **`L¹([0, 1])` Diagonal Discrepancy Bound (`D_l1_error`):**
Under `RiemannHypothesis`, `∫₀¹ |D(X^α) / log X - α| dα ≤ C / (log X)²` for all `X ≥ 2`. -/
theorem D_l1_error (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 2 ≤ X →
      (∫ α in (0 : ℝ)..1, |D (X ^ α) / Real.log X - α|) ≤ C / (Real.log X) ^ 2 := by
  obtain ⟨C₀, hC₀, hD⟩ := D_eq_log_add_error hRH
  refine ⟨4 * C₀, by positivity, fun X hX => ?_⟩
  have hX0 : 0 < X := by linarith
  have hlX : 0 < Real.log X := Real.log_pos (by linarith)
  have hcont_f : ContinuousOn (fun α : ℝ => |D (X ^ α) / Real.log X - α|) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    have hpow : ContinuousOn (fun α : ℝ => X ^ α) (Icc 0 1) :=
      (continuous_const.rpow continuous_id (fun _ => Or.inl hX0.ne')).continuousOn
    exact (((continuousOn_D.comp hpow fun α _ => Real.rpow_pos_of_pos hX0 α).div_const
      (Real.log X)).sub continuousOn_id).abs
  have hcont_g : ContinuousOn (fun α : ℝ => (C₀ / Real.log X) * Real.exp (-(1 / 4 : ℝ) * Real.log X * α))
      (uIcc 0 1) :=
    (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn
  have hmono : (∫ α in (0 : ℝ)..1, |D (X ^ α) / Real.log X - α|) ≤
      ∫ α in (0 : ℝ)..1, (C₀ / Real.log X) * Real.exp (-(1 / 4 : ℝ) * Real.log X * α) := by
    refine intervalIntegral.integral_mono_on zero_le_one
      hcont_f.intervalIntegrable hcont_g.intervalIntegrable fun α hα => ?_
    have hx1 : (1 : ℝ) ≤ X ^ α := Real.one_le_rpow (by linarith) hα.1
    have hrew : D (X ^ α) / Real.log X - α = (D (X ^ α) - Real.log (X ^ α)) / Real.log X := by
      rw [Real.log_rpow hX0 α]; field_simp [hlX.ne']
    rw [hrew, abs_div, abs_of_pos hlX]
    have hpow_eq : (X ^ α) ^ (-(1 / 4 : ℝ)) = Real.exp (-(1 / 4 : ℝ) * Real.log X * α) := by
      rw [← Real.rpow_mul hX0.le, Real.rpow_def_of_pos hX0]; congr 1; ring
    calc |D (X ^ α) - Real.log (X ^ α)| / Real.log X
        ≤ (C₀ * (X ^ α) ^ (-(1 / 4 : ℝ))) / Real.log X :=
          div_le_div_of_nonneg_right (hD (X ^ α) hx1) hlX.le
      _ = (C₀ / Real.log X) * Real.exp (-(1 / 4 : ℝ) * Real.log X * α) := by rw [hpow_eq]; ring
  have heval : (∫ α in (0 : ℝ)..1, (C₀ / Real.log X) * Real.exp (-(1 / 4 : ℝ) * Real.log X * α)) =
      (4 * C₀ / (Real.log X) ^ 2) * (1 - Real.exp (-(1 / 4 : ℝ) * Real.log X)) := by
    set k : ℝ := -(1 / 4 : ℝ) * Real.log X
    have hk : k ≠ 0 := by
      have : k < 0 := by dsimp only [k]; nlinarith
      exact this.ne
    rw [intervalIntegral.integral_const_mul]
    have hprim : ∀ α ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun u : ℝ => Real.exp (k * u) / k) (Real.exp (k * α)) α := by
      intro α _
      have h1 : HasDerivAt (fun u : ℝ => k * u) k α := by simpa using (hasDerivAt_id α).const_mul k
      convert (h1.exp).div_const k using 1; field_simp [hk]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1)]
    simp only [mul_one, mul_zero, Real.exp_zero]
    dsimp only [k]; field_simp [hlX.ne']; ring
  have h1sub : 1 - Real.exp (-(1 / 4 : ℝ) * Real.log X) ≤ 1 := by
    linarith [Real.exp_pos (-(1 / 4 : ℝ) * Real.log X)]
  calc (∫ α in (0 : ℝ)..1, |D (X ^ α) / Real.log X - α|)
      ≤ (4 * C₀ / (Real.log X) ^ 2) * (1 - Real.exp (-(1 / 4 : ℝ) * Real.log X)) := hmono.trans heval.le
    _ ≤ (4 * C₀ / (Real.log X) ^ 2) * 1 := mul_le_mul_of_nonneg_left h1sub (by positivity)
    _ = 4 * C₀ / (Real.log X) ^ 2 := mul_one _

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `D_l1_error` yields an `O((log X)⁻²)` bound under `RiemannHypothesis`. -/
example : RiemannHypothesis →
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 2 ≤ X →
      (∫ α in (0 : ℝ)..1, |D (X ^ α) / Real.log X - α|) ≤ C / (Real.log X) ^ 2 :=
  D_l1_error

end HardGapBarrier1.SubHorizonRS2
