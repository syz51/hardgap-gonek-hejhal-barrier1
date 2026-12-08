/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import HardGapBarrier1.AdjointConservation.T2C_UniformH1Part1

/-!
# Barrier 1 Section — Uniform `L^∞`, Positivity `ψ* > 0` & Derivative Bound `‖(ψ*)'‖_∞` (`T2C_UniformH1`)

100% Mathlib-only pointwise convergence, strict positivity (`ψ* ≥ 1/3 > 0` for `M ≥ M0_pos m.v_max`),
and uniform derivative bound `‖(ψ*)'‖_{L^∞} ≤ 63 m.v1 / (1 - m.v_max)²` for `M ≥ (1 - m.v_max)⁻²`
(`standalone formalization`).
-/

set_option autoImplicit false

open scoped BigOperators ENNReal
open Complex MeasureTheory Set AddCircle ContinuousLinearMap Filter Topology
open Foundations.LibOp

namespace HardGapBarrier1.AdjointConservation

noncomputable section

/-! ## 1. `L^∞` Convergence of `η` and Real Continuous Evaluation -/

lemma rpow_three_quarters_sq {M : ℝ} (hM : 0 ≤ M) :
    (M ^ ((3 : ℝ) / 4)) ^ 2 = M * Real.sqrt M := by
  rw [← Real.rpow_natCast (M ^ ((3 : ℝ) / 4)) 2, ← Real.rpow_mul hM, Real.sqrt_eq_rpow]
  have h1 : (3 : ℝ) / 4 * (2 : ℕ) = 1 + (1 : ℝ) / 2 := by norm_num
  rw [h1]
  by_cases h0 : M = 0
  · subst h0; rw [Real.zero_rpow (by norm_num)]; simp
  · rw [Real.rpow_add (lt_of_le_of_ne hM (Ne.symm h0)), Real.rpow_one]

/-- Absolute summability of Fourier modes of `η` for all `M > 0`. -/
theorem eta_fourier_summable (m : UncorrelatedBlockPhaseModel) {M : ℝ} (hM : 0 < M) :
    Summable (fun k : ℤ => ‖fourierEquiv2 (eta m M hM) k‖) :=
  (gagliardo_nirenberg_l1 (eta_inH1 m hM) (fourierEquiv2_eta_zero m hM)).1

/-- Uniform `ℓ¹` Fourier norm bound on `η`:
`∑'_k ‖η̂(k)‖ ≤ 5 m.v1 / ((1 - m.v_max)² M^{3/4})` for all `M ≥ 1`. -/
theorem tsum_norm_fourierEquiv2_eta_le (m : UncorrelatedBlockPhaseModel) {M : ℝ} (hM : 1 ≤ M) :
    ∑' k : ℤ, ‖fourierEquiv2 (eta m M (by linarith)) k‖ ≤
      5 * m.v1 / ((1 - m.v_max) ^ 2 * M ^ ((3 : ℝ) / 4)) := by
  have hM_pos : 0 < M := by linarith
  have h1mv : 0 < 1 - m.v_max := sub_pos.mpr m.hv_max_lt_one
  have h1mv_le : 1 - m.v_max ≤ 1 := by linarith [v_max_nonneg m]
  have hgn := (gagliardo_nirenberg_l1 (eta_inH1 m hM_pos) (fourierEquiv2_eta_zero m hM_pos)).2
  have hL2 := norm_eta_le m hM
  have hH1 := norm_weakDeriv_eta_le_allM m hM
  have hsq : (Real.sqrt 2 * Real.sqrt ‖eta m M hM_pos‖ *
        Real.sqrt ‖weakDeriv (eta m M hM_pos) (eta_inH1 m hM_pos)‖) ^ 2 ≤
      (5 * m.v1 / ((1 - m.v_max) ^ 2 * M ^ ((3 : ℝ) / 4))) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (norm_nonneg _),
      Real.sq_sqrt (norm_nonneg _), div_pow, mul_pow, mul_pow, rpow_three_quarters_sq hM_pos.le]
    have hprod : 2 * ‖eta m M hM_pos‖ * ‖weakDeriv (eta m M hM_pos) (eta_inH1 m hM_pos)‖ ≤
        2 * (m.v1 / ((1 - m.v_max) * M)) * (11 * m.v1 / ((1 - m.v_max) ^ 2 * Real.sqrt M)) := by
      have h1 := mul_le_mul hL2 hH1 (norm_nonneg _) (by positivity [m.v1_pos])
      linarith
    have hpow3 : (1 - m.v_max) ^ 4 ≤ (1 - m.v_max) ^ 3 := by
      have h3 : 0 ≤ (1 - m.v_max) ^ 3 := pow_nonneg h1mv.le 3
      nlinarith [show (1 - m.v_max) ^ 4 = (1 - m.v_max) * (1 - m.v_max) ^ 3 by ring]
    have hden : ((1 - m.v_max) ^ 2) ^ 2 * (M * Real.sqrt M) ≤
        (1 - m.v_max) ^ 3 * (M * Real.sqrt M) := by
      have : ((1 - m.v_max) ^ 2) ^ 2 = (1 - m.v_max) ^ 4 := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right hpow3 (by positivity)
    have hsimp : 2 * (m.v1 / ((1 - m.v_max) * M)) * (11 * m.v1 / ((1 - m.v_max) ^ 2 * Real.sqrt M)) =
        22 * m.v1 ^ 2 / ((1 - m.v_max) ^ 3 * (M * Real.sqrt M)) := by
      have hsqM : Real.sqrt M ≠ 0 := (Real.sqrt_pos.mpr hM_pos).ne'
      field_simp [h1mv.ne', hM_pos.ne', hsqM]; ring
    have h22 : 22 * m.v1 ^ 2 / ((1 - m.v_max) ^ 3 * (M * Real.sqrt M)) ≤
        5 ^ 2 * m.v1 ^ 2 / (((1 - m.v_max) ^ 2) ^ 2 * (M * Real.sqrt M)) :=
      le_trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hden)
        (div_le_div_of_nonneg_right (by nlinarith [sq_nonneg m.v1]) (by positivity))
    linarith
  have h1 : Real.sqrt 2 * Real.sqrt ‖eta m M hM_pos‖ *
      Real.sqrt ‖weakDeriv (eta m M hM_pos) (eta_inH1 m hM_pos)‖ ≤
      5 * m.v1 / ((1 - m.v_max) ^ 2 * M ^ ((3 : ℝ) / 4)) := by
    nlinarith [show 0 ≤ Real.sqrt 2 * Real.sqrt ‖eta m M hM_pos‖ *
        Real.sqrt ‖weakDeriv (eta m M hM_pos) (eta_inH1 m hM_pos)‖ by positivity,
      show 0 ≤ 5 * m.v1 / ((1 - m.v_max) ^ 2 * M ^ ((3 : ℝ) / 4)) by positivity [m.v1_pos]]
  exact le_trans hgn h1

/-- If `IsRealL2 f` and `∑ ‖f̂(k)‖ < ∞`, then `fourierEval f t` is real for every `t`. -/
lemma fourierEval_im_zero_of_isRealL2 {f : Circle2L2} (hr : IsRealL2 f)
    (hs : Summable (fun k : ℤ => ‖fourierEquiv2 f k‖)) (t : AddCircle (2 : ℝ)) :
    (fourierEval f t).im = 0 := by
  have hs_term : Summable (fun k : ℤ => fourierEquiv2 f k * fourier (T := (2 : ℝ)) k t) :=
    (hs.of_nonneg_of_le (fun _ => norm_nonneg _) fun k => by
      rw [norm_mul, show ‖fourier (T := (2 : ℝ)) k t‖ = 1 by rw [fourier_apply]; exact Circle.norm_coe _,
        mul_one]).of_norm
  have hconj : starRingEnd ℂ (fourierEval f t) = fourierEval f t := by
    unfold fourierEval
    change Complex.conjCLE (∑' k : ℤ, fourierEquiv2 f k * fourier (T := (2 : ℝ)) k t) = _
    rw [Complex.conjCLE.map_tsum]
    have hterm : ∀ k : ℤ,
        Complex.conjCLE (fourierEquiv2 f k * fourier (T := (2 : ℝ)) k t) =
        fourierEquiv2 f (-k) * fourier (T := (2 : ℝ)) (-k) t := by
      intro k
      change starRingEnd ℂ (fourierEquiv2 f k * fourier (T := (2 : ℝ)) k t) = _
      rw [map_mul, hr k]
      congr 1
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective t
      rw [fourier_coe_apply, fourier_coe_apply, ← Complex.exp_conj]
      congr 1; simp [map_ofNat]
    simp_rw [hterm]
    exact Equiv.tsum_eq (Equiv.neg ℤ) (fun k : ℤ => fourierEquiv2 f k * fourier (T := (2 : ℝ)) k t)
  have him := congr_arg Complex.im hconj
  simp only [Complex.conj_im] at him
  linarith

/-- Continuous real-valued representative of `η` on `AddCircle (2 : ℝ)`. -/
def etaFun (m : UncorrelatedBlockPhaseModel) (M : ℝ) (hM : 0 < M) (t : AddCircle (2 : ℝ)) : ℝ :=
  (fourierEval (eta m M hM) t).re

lemma etaFun_ofReal (m : UncorrelatedBlockPhaseModel) {M : ℝ} (hM : 0 < M) (t : AddCircle (2 : ℝ)) :
    (etaFun m M hM t : ℂ) = fourierEval (eta m M hM) t := by
  apply Complex.ext
  · rfl
  · simp [fourierEval_im_zero_of_isRealL2 (eta_isRealL2 m hM) (eta_fourier_summable m hM) t]

lemma continuous_etaFun (m : UncorrelatedBlockPhaseModel) {M : ℝ} (hM : 0 < M) :
    Continuous (etaFun m M hM) :=
  Complex.continuous_re.comp (continuous_fourierEval (eta_fourier_summable m hM))

lemma etaFun_ae_eq (m : UncorrelatedBlockPhaseModel) {M : ℝ} (hM : 0 < M) :
    (fun t => (etaFun m M hM t : ℂ)) =ᵐ[haar2] (eta m M hM : AddCircle (2 : ℝ) → ℂ) := by
  filter_upwards [fourierEval_ae_eq (eta_fourier_summable m hM)] with t ht
  rw [etaFun_ofReal m hM t, ht]

/-- Pointwise `L^∞` convergence of `η`: `|η(t)| ≤ 5 m.v1 / ((1 - m.v_max)² M^{3/4})`. -/
theorem abs_etaFun_le (m : UncorrelatedBlockPhaseModel) {M : ℝ} (hM : 1 ≤ M)
    (t : AddCircle (2 : ℝ)) :
    |etaFun m M (by linarith) t| ≤ 5 * m.v1 / ((1 - m.v_max) ^ 2 * M ^ ((3 : ℝ) / 4)) := by
  have hM_pos : 0 < M := by linarith
  have h1 : |etaFun m M hM_pos t| = ‖fourierEval (eta m M hM_pos) t‖ := by
    rw [← etaFun_ofReal m hM_pos t, Complex.norm_real, Real.norm_eq_abs]
  rw [h1]
  exact le_trans (norm_fourierEval_le (eta_fourier_summable m hM_pos) t)
    (tsum_norm_fourierEquiv2_eta_le m hM)

lemma integral_etaFun (m : UncorrelatedBlockPhaseModel) {M : ℝ} (hM : 0 < M) :
    ∫ t : AddCircle (2 : ℝ), etaFun m M hM t ∂haar2 = 0 := by
  have hc : ((∫ t : AddCircle (2 : ℝ), etaFun m M hM t ∂haar2 : ℝ) : ℂ) = 0 := by
    rw [← Complex.ofRealCLM_apply, ← Complex.ofRealCLM.integral_comp_comm
      ((continuous_etaFun m hM).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    have h1 : ∫ t : AddCircle (2 : ℝ), (etaFun m M hM t : ℂ) ∂haar2 =
        ∫ t : AddCircle (2 : ℝ), (eta m M hM : AddCircle (2 : ℝ) → ℂ) t ∂haar2 :=
      integral_congr_ae (etaFun_ae_eq m hM)
    have h2 : ∫ t : AddCircle (2 : ℝ), (eta m M hM : AddCircle (2 : ℝ) → ℂ) t ∂haar2 =
        fourierEquiv2 (eta m M hM) 0 := by
      rw [fourierEquiv2_apply]; congr 1; ext t; simp [fourier_apply]
    simpa [Complex.ofRealCLM_apply] using h1.trans (h2.trans (fourierEquiv2_eta_zero m hM))
  exact Complex.ofReal_injective hc

/-! ## 2. Normalized Dual Witness `ψ* = c₀ (1 + η)` & Strict Positivity -/

/-- Continuous real-valued representative of `ψ_ex = 1 + η`. -/
def psiExFun (m : UncorrelatedBlockPhaseModel) (M : ℝ) (hM : 0 < M) (t : AddCircle (2 : ℝ)) : ℝ :=
  1 + etaFun m M hM t

lemma continuous_psiExFun (m : UncorrelatedBlockPhaseModel) {M : ℝ} (hM : 0 < M) :
    Continuous (psiExFun m M hM) :=
  continuous_const.add (continuous_etaFun m hM)

lemma integral_psiExFun (m : UncorrelatedBlockPhaseModel) {M : ℝ} (hM : 0 < M) :
    ∫ t : AddCircle (2 : ℝ), psiExFun m M hM t ∂haar2 = 1 := by
  unfold psiExFun
  rw [integral_add (integrable_const _)
    ((continuous_etaFun m hM).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
    integral_const, integral_etaFun m hM]
  simp [haar2]

/-- Supremum norm `‖ψ_ex‖_∞` on `AddCircle (2 : ℝ)`. -/
def psiExMax (m : UncorrelatedBlockPhaseModel) (M : ℝ) (hM : 0 < M) : ℝ :=
  sSup (Set.range (fun t : AddCircle (2 : ℝ) => |psiExFun m M hM t|))

lemma bddAbove_range_abs_psiExFun (m : UncorrelatedBlockPhaseModel) {M : ℝ} (hM : 0 < M) :
    BddAbove (Set.range (fun t : AddCircle (2 : ℝ) => |psiExFun m M hM t|)) :=
  (isCompact_range (continuous_abs.comp (continuous_psiExFun m hM))).bddAbove

lemma abs_psiExFun_le_psiExMax (m : UncorrelatedBlockPhaseModel) {M : ℝ} (hM : 0 < M)
    (t : AddCircle (2 : ℝ)) : |psiExFun m M hM t| ≤ psiExMax m M hM :=
  le_csSup (bddAbove_range_abs_psiExFun m hM) ⟨t, rfl⟩

lemma one_le_psiExMax (m : UncorrelatedBlockPhaseModel) {M : ℝ} (hM : 0 < M) :
    1 ≤ psiExMax m M hM := by
  have hint : Integrable (psiExFun m M hM) haar2 :=
    (continuous_psiExFun m hM).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  calc
    (1 : ℝ) = |∫ t : AddCircle (2 : ℝ), psiExFun m M hM t ∂haar2| := by
          rw [integral_psiExFun m hM, abs_one]
    _ ≤ ∫ t : AddCircle (2 : ℝ), |psiExFun m M hM t| ∂haar2 := by
          simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (psiExFun m M hM)
    _ ≤ ∫ _t : AddCircle (2 : ℝ), psiExMax m M hM ∂haar2 :=
          integral_mono hint.abs (integrable_const _) (abs_psiExFun_le_psiExMax m hM)
    _ = psiExMax m M hM := by simp [haar2]

lemma psiExMax_le (m : UncorrelatedBlockPhaseModel) {M : ℝ} (hM : 1 ≤ M) :
    psiExMax m M (by linarith) ≤ 1 + 5 * m.v1 / ((1 - m.v_max) ^ 2 * M ^ ((3 : ℝ) / 4)) := by
  have hM_pos : 0 < M := by linarith
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨t, rfl⟩
  have h1 := abs_etaFun_le m hM t
  unfold psiExFun
  have htri : |1 + etaFun m M hM_pos t| ≤ 1 + |etaFun m M hM_pos t| := by
    simpa [abs_one] using abs_add_le (1 : ℝ) (etaFun m M hM_pos t)
  linarith

/-- Normalization constant `c₀(M, ν) := ‖ψ_ex‖_∞⁻¹ ∈ (0, 1]`. -/
def c0Val (m : UncorrelatedBlockPhaseModel) (M : ℝ) (hM : 0 < M) : ℝ :=
  (psiExMax m M hM)⁻¹

lemma c0Val_pos (m : UncorrelatedBlockPhaseModel) {M : ℝ} (hM : 0 < M) : 0 < c0Val m M hM :=
  inv_pos.mpr (lt_of_lt_of_le zero_lt_one (one_le_psiExMax m hM))
lemma c0Val_le_one (m : UncorrelatedBlockPhaseModel) {M : ℝ} (hM : 0 < M) : c0Val m M hM ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_psiExMax m hM)

lemma inv_le_c0Val (m : UncorrelatedBlockPhaseModel) {M : ℝ} (hM : 1 ≤ M) :
    (1 + 5 * m.v1 / ((1 - m.v_max) ^ 2 * M ^ ((3 : ℝ) / 4)))⁻¹ ≤ c0Val m M (by linarith) :=
  inv_anti₀ (lt_of_lt_of_le zero_lt_one (one_le_psiExMax m (by linarith))) (psiExMax_le m hM)

/-- Normalized dual witness `ψ*(t) := c₀ * (1 + η(t))`, satisfying `‖ψ*‖_∞ = 1`. -/
def psiStarFun (m : UncorrelatedBlockPhaseModel) (M : ℝ) (hM : 0 < M) (t : AddCircle (2 : ℝ)) : ℝ :=
  c0Val m M hM * psiExFun m M hM t

/-- Normalized dual witness as an element of `L²(ℝ/2ℤ, ℂ)`. -/
def psiStarL2 (m : UncorrelatedBlockPhaseModel) (M : ℝ) (hM : 0 < M) : Circle2L2 :=
  (c0Val m M hM : ℂ) • psiEx m M hM

lemma continuous_psiStarFun (m : UncorrelatedBlockPhaseModel) {M : ℝ} (hM : 0 < M) :
    Continuous (psiStarFun m M hM) := continuous_const.mul (continuous_psiExFun m hM)

lemma abs_psiStarFun_le_one (m : UncorrelatedBlockPhaseModel) {M : ℝ} (hM : 0 < M)
    (t : AddCircle (2 : ℝ)) : |psiStarFun m M hM t| ≤ 1 := by
  unfold psiStarFun c0Val
  have hpos : 0 < psiExMax m M hM := lt_of_lt_of_le zero_lt_one (one_le_psiExMax m hM)
  rw [abs_mul, abs_of_pos (inv_pos.mpr hpos)]
  simpa [inv_mul_cancel₀ hpos.ne'] using
    mul_le_mul_of_nonneg_left (abs_psiExFun_le_psiExMax m hM t) (inv_nonneg.mpr hpos.le)

/-- Uniform `L^∞` convergence `‖ψ* - c₀‖_∞ ≤ 5 m.v1 / ((1 - m.v_max)² M^{3/4})`. -/
theorem abs_psiStarFun_sub_c0Val_le (m : UncorrelatedBlockPhaseModel) {M : ℝ} (hM : 1 ≤ M)
    (t : AddCircle (2 : ℝ)) :
    |psiStarFun m M (by linarith) t - c0Val m M (by linarith)| ≤
      5 * m.v1 / ((1 - m.v_max) ^ 2 * M ^ ((3 : ℝ) / 4)) := by
  have hM_pos : 0 < M := by linarith
  rw [show psiStarFun m M hM_pos t - c0Val m M hM_pos = c0Val m M hM_pos * etaFun m M hM_pos t by
    unfold psiStarFun psiExFun; ring, abs_mul, abs_of_pos (c0Val_pos m hM_pos)]
  exact le_trans (le_trans (mul_le_mul_of_nonneg_right (c0Val_le_one m hM_pos) (abs_nonneg _))
    (by rw [one_mul])) (abs_etaFun_le m hM t)

/-- Explicit positivity threshold `M₀(v_max) := (10 / (1 - v_max)²)^{4/3} + 1`. -/
def M0_pos (v_max : ℝ) : ℝ :=
  (10 / (1 - v_max) ^ 2) ^ ((4 : ℝ) / 3) + 1

lemma one_le_M0_pos {v_max : ℝ} (hv : v_max < 1) : 1 ≤ M0_pos v_max := by
  unfold M0_pos
  have h1mv : 0 < 1 - v_max := sub_pos.mpr hv
  have hnn : 0 ≤ (10 / (1 - v_max) ^ 2) ^ ((4 : ℝ) / 3) := by positivity
  linarith

/-- **Strict Positivity `ψ*(t) ≥ 1 / 3 > 0`:** for all `M ≥ M0_pos m.v_max` and every `t`. -/
theorem psiStarFun_ge_one_third (m : UncorrelatedBlockPhaseModel) {M : ℝ}
    (hM : M0_pos m.v_max ≤ M) (t : AddCircle (2 : ℝ)) :
    (1 : ℝ) / 3 ≤ psiStarFun m M (by linarith [one_le_M0_pos m.hv_max_lt_one]) t := by
  have hM1 : 1 ≤ M := le_trans (one_le_M0_pos m.hv_max_lt_one) hM
  have hM_pos : 0 < M := by linarith
  have h1mv : 0 < 1 - m.v_max := sub_pos.mpr m.hv_max_lt_one
  have hv1_lt1 : m.v1 < 1 := lt_of_le_of_lt m.v1_le_vmax m.hv_max_lt_one
  have hA_pos : 0 < 10 / (1 - m.v_max) ^ 2 := by positivity
  have hM_ge : (10 / (1 - m.v_max) ^ 2) ^ ((4 : ℝ) / 3) ≤ M := by unfold M0_pos at hM; linarith
  have hpow : 10 / (1 - m.v_max) ^ 2 ≤ M ^ ((3 : ℝ) / 4) := by
    have h1 := Real.rpow_le_rpow (by positivity) hM_ge (show (0 : ℝ) ≤ 3 / 4 by norm_num)
    rw [← Real.rpow_mul hA_pos.le, show ((4 : ℝ) / 3) * ((3 : ℝ) / 4) = 1 by norm_num, Real.rpow_one] at h1
    exact h1
  have heta_half : 5 * m.v1 / ((1 - m.v_max) ^ 2 * M ^ ((3 : ℝ) / 4)) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    have hmul := mul_le_mul_of_nonneg_left hpow (sq_nonneg (1 - m.v_max))
    rw [mul_div_cancel₀ _ (sq_pos_of_pos h1mv).ne'] at hmul
    nlinarith [m.v1_pos]
  have hpsi_lo : (1 : ℝ) / 2 ≤ psiExFun m M hM_pos t := by
    have h1 := (abs_le.mp (abs_etaFun_le m hM1 t)).1
    unfold psiExFun; linarith
  have hmax_hi : psiExMax m M hM_pos ≤ 3 / 2 := by linarith [psiExMax_le m hM1]
  have hc0_lo : (2 : ℝ) / 3 ≤ c0Val m M hM_pos := by
    unfold c0Val
    have h1 := inv_anti₀ (lt_of_lt_of_le zero_lt_one (one_le_psiExMax m hM_pos)) hmax_hi
    linarith [show ((3 : ℝ) / 2)⁻¹ = 2 / 3 by norm_num]
  unfold psiStarFun
  nlinarith

theorem psiStarFun_pos (m : UncorrelatedBlockPhaseModel) {M : ℝ}
    (hM : M0_pos m.v_max ≤ M) (t : AddCircle (2 : ℝ)) :
    0 < psiStarFun m M (by linarith [one_le_M0_pos m.hv_max_lt_one]) t :=
  lt_of_lt_of_le (by norm_num) (psiStarFun_ge_one_third m hM t)

/-! ## 3. Uniform Derivative Bound `‖(ψ*)'‖_{L^∞} ≪ v₁ / (1 - v_max)²` -/

/-- Exact weak-derivative identity for `(1 - v₁) η'`:
`D η - M_{v₁}(D η) = M_{v₁'} η + v₁' - K_{2M} v₁' - K_{2M}(D(M_{v₁} η))`. -/
lemma weakDeriv_eta_sub_mulV1 (m : UncorrelatedBlockPhaseModel) {M : ℝ} (hM : 0 < M) :
    weakDeriv (eta m M hM) (eta_inH1 m hM) - mulV1Op m (weakDeriv (eta m M hM) (eta_inH1 m hM)) =
      mulV1DerivOp m (eta m M hM) + v1DerivL2 m - fejerOp M hM (v1DerivL2 m) -
      fejerOp M hM (weakDeriv (mulV1Op m (eta m M hM)) ((eta_inH1 m hM).apply_mulV1Op m)) := by
  have heta := eta_inH1 m hM
  have h1 := eta_eq_T_add m hM
  have h2 : InH1 (((1 : Circle2L2 →L[ℂ] Circle2L2) - fejerOp M hM) (v1L2 m)) :=
    (v1L2_inH1 m).apply_one_sub_fejerOp hM
  have h3 : InH1 (adjointT m M hM (eta m M hM)) := (heta.apply_mulV1Op m).apply_one_sub_fejerOp hM
  have hD : weakDeriv (eta m M hM) heta =
      ((1 : Circle2L2 →L[ℂ] Circle2L2) - fejerOp M hM) (v1DerivL2 m) +
      ((1 : Circle2L2 →L[ℂ] Circle2L2) - fejerOp M hM)
        (weakDeriv (mulV1Op m (eta m M hM)) (heta.apply_mulV1Op m)) := by
    apply weakDeriv_eq_of_fourier; intro j
    have hsumD : weakDeriv (((1 : Circle2L2 →L[ℂ] Circle2L2) - fejerOp M hM) (v1L2 m) +
          adjointT m M hM (eta m M hM)) (h2.add h3) =
        ((1 : Circle2L2 →L[ℂ] Circle2L2) - fejerOp M hM) (v1DerivL2 m) +
        ((1 : Circle2L2 →L[ℂ] Circle2L2) - fejerOp M hM)
          (weakDeriv (mulV1Op m (eta m M hM)) (heta.apply_mulV1Op m)) := by
      rw [weakDeriv_add h2 h3, weakDeriv_one_sub_fejerOp_comm (v1L2_inH1 m) hM, weakDeriv_v1L2]
      congr 1; exact weakDeriv_one_sub_fejerOp_comm (heta.apply_mulV1Op m) hM
    rw [← hsumD, fourierEquiv2_weakDeriv (h2.add h3), ← h1]
  have hsub1 : ((1 : Circle2L2 →L[ℂ] Circle2L2) - fejerOp M hM) (v1DerivL2 m) =
      v1DerivL2 m - fejerOp M hM (v1DerivL2 m) := by simp
  have hsub2 : ((1 : Circle2L2 →L[ℂ] Circle2L2) - fejerOp M hM)
        (weakDeriv (mulV1Op m (eta m M hM)) (heta.apply_mulV1Op m)) =
      (mulV1DerivOp m (eta m M hM) + mulV1Op m (weakDeriv (eta m M hM) heta)) -
        fejerOp M hM (weakDeriv (mulV1Op m (eta m M hM)) (heta.apply_mulV1Op m)) := by
    simp only [sub_apply, one_apply_eq_self]; rw [weakDeriv_mulV1Op m heta]
  rw [hsub1, hsub2] at hD
  calc weakDeriv (eta m M hM) heta - mulV1Op m (weakDeriv (eta m M hM) heta)
      = (v1DerivL2 m - fejerOp M hM (v1DerivL2 m) +
          (mulV1DerivOp m (eta m M hM) + mulV1Op m (weakDeriv (eta m M hM) heta) -
            fejerOp M hM (weakDeriv (mulV1Op m (eta m M hM)) (heta.apply_mulV1Op m)))) -
          mulV1Op m (weakDeriv (eta m M hM) heta) := by rw [← hD]
    _ = _ := by abel

/-- Core a.e. pointwise upper bound on `(1 - m.v_max) * ‖(D η)(t)‖` in terms of `‖η‖_∞` and `‖D η‖_{L²}`. -/
lemma ae_one_sub_vmax_mul_norm_weakDeriv_eta_le (m : UncorrelatedBlockPhaseModel) {M : ℝ} (hM : 1 ≤ M) :
    ∀ᵐ t ∂haar2, (1 - m.v_max) * ‖(weakDeriv (eta m M (by linarith)) (eta_inH1 m (by linarith)) :
        AddCircle (2 : ℝ) → ℂ) t‖ ≤
      (Real.pi ^ 2 / 2) * m.v1 * (5 * m.v1 / ((1 - m.v_max) ^ 2 * M ^ ((3 : ℝ) / 4))) +
      Real.pi ^ 2 * m.v1 + Real.pi * m.v1 / M +
      Real.sqrt (2 * M) * ((Real.pi ^ 2 / 2) * m.v1 * ‖eta m M (by linarith)‖ +
        m.v_max * ‖weakDeriv (eta m M (by linarith)) (eta_inH1 m (by linarith))‖) := by
  have hM_pos : 0 < M := by linarith
  have heta := eta_inH1 m hM_pos
  set D_eta := weakDeriv (eta m M hM_pos) heta
  set D_v1eta := weakDeriv (mulV1Op m (eta m M hM_pos)) (heta.apply_mulV1Op m)
  set N : ℕ := Nat.floor (2 * M)
  have hN_pos : 0 < N := by
    have : (2 : ℕ) ≤ N := Nat.le_floor (by norm_num; linarith)
    omega
  have hN_half_pos : 0 < (N : ℝ) / 2 := by positivity
  -- Summability of finite-support Fejér outputs
  have hs_fejer : ∀ g : Circle2L2, Summable (fun k : ℤ => ‖fourierEquiv2 (fejerOp M hM_pos g) k‖) := by
    intro g
    refine summable_of_ne_finset_zero (s := Finset.Icc (-(N : ℤ)) (N : ℤ)) fun k hk => ?_
    rw [fourierEquiv2_fejerOp]
    simp only [Finset.mem_Icc, not_and_or, not_le] at hk
    have hfl : 2 * M < (N : ℝ) + 1 := Nat.lt_floor_add_one (2 * M)
    have hge : 2 * M ≤ |(k : ℝ)| := by
      rcases hk with h | h
      · have h1 : (N : ℝ) + 1 ≤ -(k : ℝ) := by exact_mod_cast (show (N : ℤ) + 1 ≤ -k by omega)
        rw [abs_of_neg (by linarith)]; linarith
      · have h1 : (N : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (show (N : ℤ) + 1 ≤ k by omega)
        rw [abs_of_pos (by linarith)]; linarith
    rw [fejerWeight_eq_zero_of_ge hM_pos hge]; simp
  have hident := weakDeriv_eta_sub_mulV1 m hM_pos
  have hae_eq : (fun t => (D_eta : AddCircle (2 : ℝ) → ℂ) t -
        (mulV1Op m D_eta : AddCircle (2 : ℝ) → ℂ) t) =ᵐ[haar2]
      fun t => (mulV1DerivOp m (eta m M hM_pos) : AddCircle (2 : ℝ) → ℂ) t +
        (v1DerivL2 m : AddCircle (2 : ℝ) → ℂ) t -
        (fejerOp M hM_pos (v1DerivL2 m) : AddCircle (2 : ℝ) → ℂ) t -
        (fejerOp M hM_pos D_v1eta : AddCircle (2 : ℝ) → ℂ) t := by
    have hL := Lp.coeFn_sub D_eta (mulV1Op m D_eta)
    have hR1 := Lp.coeFn_sub (mulV1DerivOp m (eta m M hM_pos) + v1DerivL2 m - fejerOp M hM_pos (v1DerivL2 m))
      (fejerOp M hM_pos D_v1eta)
    have hR2 := Lp.coeFn_sub (mulV1DerivOp m (eta m M hM_pos) + v1DerivL2 m) (fejerOp M hM_pos (v1DerivL2 m))
    have hR3 := Lp.coeFn_add (mulV1DerivOp m (eta m M hM_pos)) (v1DerivL2 m)
    filter_upwards [hL, hR1, hR2, hR3] with t htL htR1 htR2 htR3
    calc (D_eta : AddCircle (2 : ℝ) → ℂ) t - (mulV1Op m D_eta : AddCircle (2 : ℝ) → ℂ) t
        = ((D_eta - mulV1Op m D_eta : Circle2L2) : AddCircle (2 : ℝ) → ℂ) t := htL.symm
      _ = ((mulV1DerivOp m (eta m M hM_pos) + v1DerivL2 m - fejerOp M hM_pos (v1DerivL2 m) -
            fejerOp M hM_pos D_v1eta : Circle2L2) : AddCircle (2 : ℝ) → ℂ) t := by rw [hident]
      _ = _ := by rw [htR1]; simp only [Pi.sub_apply]; rw [htR2]; simp only [Pi.sub_apply]; rw [htR3]; simp only [Pi.add_apply]
  have hmul_D : (mulV1Op m D_eta : AddCircle (2 : ℝ) → ℂ) =ᵐ[haar2]
      fun t => (v1Circle m t : ℂ) * (D_eta : AddCircle (2 : ℝ) → ℂ) t :=
    mulOpCircle2_coeFn (fun t => (v1Circle m t : ℂ)) m.v1 m.v1_pos.le
      (Complex.continuous_ofReal.comp (continuous_v1Circle m)).aestronglyMeasurable
      (fun t => by rw [Complex.norm_real, Real.norm_of_nonneg (v1Circle_nonneg m t)]; exact v1Circle_le_v1 m t) D_eta
  have hmul_v1' : (mulV1DerivOp m (eta m M hM_pos) : AddCircle (2 : ℝ) → ℂ) =ᵐ[haar2]
      fun t => (v1DerivCircle m t : ℂ) * (eta m M hM_pos : AddCircle (2 : ℝ) → ℂ) t :=
    mulOpCircle2_coeFn (fun t => (v1DerivCircle m t : ℂ)) ((Real.pi ^ 2 / 2) * m.v1)
      (by positivity [m.v1_pos])
      (Complex.continuous_ofReal.measurable.comp (measurable_v1DerivCircle m)).aestronglyMeasurable
      (fun t => by rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_v1DerivCircle_le m t) (eta m M hM_pos)
  have hDv1_bdd : ∀ᵐ t ∂haar2, ‖(v1DerivL2 m : AddCircle (2 : ℝ) → ℂ) t‖ ≤ (Real.pi ^ 2 / 2) * m.v1 := by
    filter_upwards [v1DerivL2_coeFn m] with t ht
    rw [ht, Complex.norm_real, Real.norm_eq_abs]; exact abs_v1DerivCircle_le m t
  have hDv1eta_0 : fourierEquiv2 D_v1eta 0 = 0 := by
    rw [fourierEquiv2_weakDeriv]; simp
  have hDv1eta_norm : ‖D_v1eta‖ ≤
      (Real.pi ^ 2 / 2) * m.v1 * ‖eta m M hM_pos‖ + m.v_max * ‖D_eta‖ := by
    have hEq : D_v1eta = mulV1DerivOp m (eta m M hM_pos) + mulV1Op m D_eta :=
      weakDeriv_mulV1Op m heta
    rw [hEq]
    have h1 := norm_add_le (mulV1DerivOp m (eta m M hM_pos)) (mulV1Op m D_eta)
    have h2 : ‖mulV1DerivOp m (eta m M hM_pos)‖ ≤ (Real.pi ^ 2 / 2) * m.v1 * ‖eta m M hM_pos‖ :=
      le_trans (le_opNorm _ _) (mul_le_mul_of_nonneg_right (norm_mulV1DerivOp_le m) (norm_nonneg _))
    have h3 : ‖mulV1Op m D_eta‖ ≤ m.v_max * ‖D_eta‖ :=
      le_trans (le_opNorm _ _) (mul_le_mul_of_nonneg_right (norm_mulV1Op_le_vmax m) (norm_nonneg _))
    linarith
  filter_upwards [hae_eq, hmul_D, hmul_v1', v1DerivL2_coeFn m, etaFun_ae_eq m hM_pos,
    fourierEval_ae_eq (hs_fejer (v1DerivL2 m)), fourierEval_ae_eq (hs_fejer D_v1eta)]
    with t ht_eq ht_mulD ht_mulv1' ht_v1' ht_eta ht_Kv1' ht_KD
  have hLHS : (1 - m.v_max) * ‖(D_eta : AddCircle (2 : ℝ) → ℂ) t‖ ≤
      ‖(D_eta : AddCircle (2 : ℝ) → ℂ) t - (mulV1Op m D_eta : AddCircle (2 : ℝ) → ℂ) t‖ := by
    rw [ht_mulD, show (D_eta : AddCircle (2 : ℝ) → ℂ) t - (v1Circle m t : ℂ) * (D_eta : AddCircle (2 : ℝ) → ℂ) t =
      (((1 - v1Circle m t : ℝ) : ℂ)) * (D_eta : AddCircle (2 : ℝ) → ℂ) t by push_cast; ring,
      norm_mul, Complex.norm_real]
    have hv_le : v1Circle m t ≤ m.v_max := le_trans (v1Circle_le_v1 m t) m.v1_le_vmax
    rw [Real.norm_of_nonneg (by linarith [m.hv_max_lt_one])]
    exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  have hT1 : ‖(mulV1DerivOp m (eta m M hM_pos) : AddCircle (2 : ℝ) → ℂ) t‖ ≤
      (Real.pi ^ 2 / 2) * m.v1 * (5 * m.v1 / ((1 - m.v_max) ^ 2 * M ^ ((3 : ℝ) / 4))) := by
    rw [ht_mulv1', ← ht_eta, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (abs_v1DerivCircle_le m t) (abs_etaFun_le m hM t) (abs_nonneg _)
      (by positivity [m.v1_pos])
  have hT2 : ‖(v1DerivL2 m : AddCircle (2 : ℝ) → ℂ) t‖ ≤ (Real.pi ^ 2 / 2) * m.v1 := by
    rw [ht_v1', Complex.norm_real, Real.norm_eq_abs]; exact abs_v1DerivCircle_le m t
  have hT3 : ‖(fejerOp M hM_pos (v1DerivL2 m) : AddCircle (2 : ℝ) → ℂ) t‖ ≤
      (Real.pi ^ 2 / 2) * m.v1 + Real.pi * m.v1 / M := by
    rw [← ht_Kv1']
    have hsplit : fourierEval (fejerOp M hM_pos (v1DerivL2 m)) t =
        (fourierEval (fejerOp M hM_pos (v1DerivL2 m)) t -
          fourierEval (fejerOp ((N : ℝ) / 2) hN_half_pos (v1DerivL2 m)) t) +
        fourierEval (fejerOp ((N : ℝ) / 2) hN_half_pos (v1DerivL2 m)) t := by ring
    rw [hsplit]
    have htri := norm_add_le
      (fourierEval (fejerOp M hM_pos (v1DerivL2 m)) t -
        fourierEval (fejerOp ((N : ℝ) / 2) hN_half_pos (v1DerivL2 m)) t)
      (fourierEval (fejerOp ((N : ℝ) / 2) hN_half_pos (v1DerivL2 m)) t)
    have hA := norm_fourierEval_fejerOp_sub_floor_v1Deriv_le m hM t
    have hB := norm_fourierEval_fejerOp_le hN_pos hDv1_bdd t
    linarith
  have hT4 : ‖(fejerOp M hM_pos D_v1eta : AddCircle (2 : ℝ) → ℂ) t‖ ≤
      Real.sqrt (2 * M) * ((Real.pi ^ 2 / 2) * m.v1 * ‖eta m M hM_pos‖ + m.v_max * ‖D_eta‖) := by
    rw [← ht_KD]
    exact le_trans (norm_fourierEval_fejerOp_le_sqrt_two_M hM hDv1eta_0 t)
      (mul_le_mul_of_nonneg_left hDv1eta_norm (Real.sqrt_nonneg _))
  have htri_all : ‖(D_eta : AddCircle (2 : ℝ) → ℂ) t - (mulV1Op m D_eta : AddCircle (2 : ℝ) → ℂ) t‖ ≤
      ‖(mulV1DerivOp m (eta m M hM_pos) : AddCircle (2 : ℝ) → ℂ) t‖ +
      ‖(v1DerivL2 m : AddCircle (2 : ℝ) → ℂ) t‖ +
      ‖(fejerOp M hM_pos (v1DerivL2 m) : AddCircle (2 : ℝ) → ℂ) t‖ +
      ‖(fejerOp M hM_pos D_v1eta : AddCircle (2 : ℝ) → ℂ) t‖ := by
    rw [ht_eq]
    linarith [norm_sub_le ((mulV1DerivOp m (eta m M hM_pos) : AddCircle (2 : ℝ) → ℂ) t +
        (v1DerivL2 m : AddCircle (2 : ℝ) → ℂ) t - (fejerOp M hM_pos (v1DerivL2 m) : AddCircle (2 : ℝ) → ℂ) t)
        ((fejerOp M hM_pos D_v1eta : AddCircle (2 : ℝ) → ℂ) t),
      norm_sub_le ((mulV1DerivOp m (eta m M hM_pos) : AddCircle (2 : ℝ) → ℂ) t +
        (v1DerivL2 m : AddCircle (2 : ℝ) → ℂ) t) ((fejerOp M hM_pos (v1DerivL2 m) : AddCircle (2 : ℝ) → ℂ) t),
      norm_add_le ((mulV1DerivOp m (eta m M hM_pos) : AddCircle (2 : ℝ) → ℂ) t)
        ((v1DerivL2 m : AddCircle (2 : ℝ) → ℂ) t)]
  linarith

/-- **Uniform `L^∞` Derivative Bound (Sharp Regime `M ≥ (1 - m.v_max)⁻²`):**
`‖(D η)(t)‖ ≤ 63 m.v1 / (1 - m.v_max)²` a.e. (independent of `M`!). -/
theorem ae_norm_weakDeriv_eta_le_largeM (m : UncorrelatedBlockPhaseModel) {M : ℝ} (hM : 1 ≤ M)
    (hM_lg : (1 - m.v_max)⁻¹ ^ 2 ≤ M) :
    ∀ᵐ t ∂haar2, ‖(weakDeriv (eta m M (by linarith)) (eta_inH1 m (by linarith)) :
        AddCircle (2 : ℝ) → ℂ) t‖ ≤ 63 * m.v1 / (1 - m.v_max) ^ 2 := by
  have hM_pos : 0 < M := by linarith
  have h1mv : 0 < 1 - m.v_max := sub_pos.mpr m.hv_max_lt_one
  have h1mv_le : 1 - m.v_max ≤ 1 := by linarith [v_max_nonneg m]
  have hv1_lt1 : m.v1 < 1 := lt_of_le_of_lt m.v1_le_vmax m.hv_max_lt_one
  have hpi2 : Real.pi ^ 2 < 10 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  have hsqrt2 : Real.sqrt 2 < 3 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hsqrtM_pos : 0 < Real.sqrt M := Real.sqrt_pos.mpr hM_pos
  have h1_le_prod : 1 ≤ (1 - m.v_max) * Real.sqrt M := by
    have hsq : (1 - m.v_max)⁻¹ ≤ Real.sqrt M := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ (1 - m.v_max)⁻¹)]; exact Real.sqrt_le_sqrt hM_lg
    simpa [mul_inv_cancel₀ h1mv.ne'] using mul_le_mul_of_nonneg_left hsq h1mv.le
  have hM34_ge : (1 - m.v_max)⁻¹ ≤ M ^ ((3 : ℝ) / 4) := by
    have h1 : (1 - m.v_max)⁻¹ ≤ Real.sqrt M := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ (1 - m.v_max)⁻¹)]; exact Real.sqrt_le_sqrt hM_lg
    have h2 : Real.sqrt M ≤ M ^ ((3 : ℝ) / 4) := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le hM (by norm_num)
    exact le_trans h1 h2
  have hB1 : (Real.pi ^ 2 / 2) * m.v1 * (5 * m.v1 / ((1 - m.v_max) ^ 2 * M ^ ((3 : ℝ) / 4))) ≤
      25 * m.v1 / (1 - m.v_max) := by
    have hden : 1 - m.v_max ≤ (1 - m.v_max) ^ 2 * M ^ ((3 : ℝ) / 4) := by
      have := mul_le_mul_of_nonneg_left hM34_ge (sq_nonneg (1 - m.v_max))
      rwa [show (1 - m.v_max) ^ 2 * (1 - m.v_max)⁻¹ = 1 - m.v_max by field_simp [h1mv.ne']] at this
    have h1 : 5 * m.v1 / ((1 - m.v_max) ^ 2 * M ^ ((3 : ℝ) / 4)) ≤ 5 * m.v1 / (1 - m.v_max) :=
      div_le_div_of_nonneg_left (by positivity [m.v1_pos]) h1mv hden
    have h2 : (Real.pi ^ 2 / 2) * m.v1 ≤ 5 := by nlinarith [m.v1_pos]
    calc _ ≤ 5 * (5 * m.v1 / (1 - m.v_max)) := mul_le_mul h2 h1 (by positivity [m.v1_pos]) (by norm_num)
      _ = _ := by ring
  have hB23 : Real.pi ^ 2 * m.v1 + Real.pi * m.v1 / M ≤ 14 * m.v1 / (1 - m.v_max) := by
    have hpiM : Real.pi * m.v1 / M ≤ 4 * m.v1 := by
      have h1 : Real.pi * m.v1 / M ≤ Real.pi * m.v1 / 1 :=
        div_le_div_of_nonneg_left (by positivity [Real.pi_pos, m.v1_pos]) zero_lt_one hM
      nlinarith [Real.pi_lt_d2, m.v1_pos]
    have h14 : 14 * m.v1 ≤ 14 * m.v1 / (1 - m.v_max) := by
      rw [le_div_iff₀ h1mv]; nlinarith [m.v1_pos]
    nlinarith [m.v1_pos]
  have hB4 : Real.sqrt (2 * M) * ((Real.pi ^ 2 / 2) * m.v1 * ‖eta m M hM_pos‖ +
        m.v_max * ‖weakDeriv (eta m M hM_pos) (eta_inH1 m hM_pos)‖) ≤
      24 * m.v1 / (1 - m.v_max) := by
    rw [Real.sqrt_mul (by norm_num)]
    have hE1 : Real.sqrt M * ((Real.pi ^ 2 / 2) * m.v1 * ‖eta m M hM_pos‖) ≤ 5 * m.v1 := by
      have h1 := norm_eta_le m hM
      have hden : Real.sqrt M ≤ (1 - m.v_max) * M := by
        have := mul_le_mul_of_nonneg_right h1_le_prod hsqrtM_pos.le
        rwa [one_mul, mul_assoc, Real.mul_self_sqrt hM_pos.le] at this
      have h2 : m.v1 / ((1 - m.v_max) * M) ≤ m.v1 / Real.sqrt M :=
        div_le_div_of_nonneg_left m.v1_pos.le hsqrtM_pos hden
      have h3 : (Real.pi ^ 2 / 2) * m.v1 ≤ 5 := by nlinarith [m.v1_pos]
      have h4 : (Real.pi ^ 2 / 2) * m.v1 * ‖eta m M hM_pos‖ ≤ 5 * (m.v1 / Real.sqrt M) :=
        mul_le_mul h3 (le_trans h1 h2) (norm_nonneg _) (by norm_num)
      have h5 := mul_le_mul_of_nonneg_left h4 hsqrtM_pos.le
      have h6 : Real.sqrt M * (5 * (m.v1 / Real.sqrt M)) = 5 * m.v1 := by field_simp [hsqrtM_pos.ne']
      linarith
    have hE2 : Real.sqrt M * (m.v_max * ‖weakDeriv (eta m M hM_pos) (eta_inH1 m hM_pos)‖) ≤
        11 * m.v1 / (1 - m.v_max) := by
      have h1 := norm_weakDeriv_eta_le_largeM m hM hM_lg
      have h2 : m.v_max * ‖weakDeriv (eta m M hM_pos) (eta_inH1 m hM_pos)‖ ≤
          1 * (11 * m.v1 / ((1 - m.v_max) * Real.sqrt M)) :=
        mul_le_mul m.hv_max_lt_one.le h1 (norm_nonneg _) zero_le_one
      have h3 := mul_le_mul_of_nonneg_left h2 hsqrtM_pos.le
      have h4 : Real.sqrt M * (1 * (11 * m.v1 / ((1 - m.v_max) * Real.sqrt M))) =
          11 * m.v1 / (1 - m.v_max) := by field_simp [h1mv.ne', hsqrtM_pos.ne']
      linarith
    have h5le : 5 * m.v1 ≤ 5 * m.v1 / (1 - m.v_max) := by
      rw [le_div_iff₀ h1mv]; nlinarith [m.v1_pos]
    have hsum : Real.sqrt M * ((Real.pi ^ 2 / 2) * m.v1 * ‖eta m M hM_pos‖ +
        m.v_max * ‖weakDeriv (eta m M hM_pos) (eta_inH1 m hM_pos)‖) ≤ 16 * m.v1 / (1 - m.v_max) := by
      rw [mul_add]; linarith [show 5 * m.v1 / (1 - m.v_max) + 11 * m.v1 / (1 - m.v_max) =
        16 * m.v1 / (1 - m.v_max) by ring]
    rw [mul_assoc]
    have hsum_nn : 0 ≤ Real.sqrt M * ((Real.pi ^ 2 / 2) * m.v1 * ‖eta m M hM_pos‖ +
        m.v_max * ‖weakDeriv (eta m M hM_pos) (eta_inH1 m hM_pos)‖) :=
      mul_nonneg (Real.sqrt_nonneg _) (add_nonneg (by positivity [m.v1_pos])
        (mul_nonneg (v_max_nonneg m) (norm_nonneg _)))
    have hmul := mul_le_mul hsqrt2.le hsum hsum_nn (by norm_num)
    linarith [show (3 / 2 : ℝ) * (16 * m.v1 / (1 - m.v_max)) = 24 * m.v1 / (1 - m.v_max) by ring]
  filter_upwards [ae_one_sub_vmax_mul_norm_weakDeriv_eta_le m hM] with t ht
  have h63 : (1 - m.v_max) * ‖(weakDeriv (eta m M hM_pos) (eta_inH1 m hM_pos) :
      AddCircle (2 : ℝ) → ℂ) t‖ ≤ 63 * m.v1 / (1 - m.v_max) := by
    linarith [show 25 * m.v1 / (1 - m.v_max) + 14 * m.v1 / (1 - m.v_max) + 24 * m.v1 / (1 - m.v_max) =
      63 * m.v1 / (1 - m.v_max) by ring]
  rw [le_div_iff₀ (sq_pos_of_pos h1mv)]
  have hmul := mul_le_mul_of_nonneg_right h63 h1mv.le
  rw [div_mul_cancel₀ _ h1mv.ne'] at hmul
  nlinarith

/-- Uniform `L^∞` derivative bound for `ψ*` in the sharp regime `M ≥ (1 - m.v_max)⁻²`:
`‖(D ψ*)(t)‖ ≤ 63 m.v1 / (1 - m.v_max)²` a.e. -/
theorem ae_norm_weakDeriv_psiStar_le_largeM (m : UncorrelatedBlockPhaseModel) {M : ℝ} (hM : 1 ≤ M)
    (hM_lg : (1 - m.v_max)⁻¹ ^ 2 ≤ M) :
    ∀ᵐ t ∂haar2, ‖(weakDeriv (psiStarL2 m M (by linarith))
        ((psiEx_inH1 m (by linarith)).smul _) : AddCircle (2 : ℝ) → ℂ) t‖ ≤
      63 * m.v1 / (1 - m.v_max) ^ 2 := by
  have hM_pos : 0 < M := by linarith
  have hD : weakDeriv (psiStarL2 m M hM_pos) ((psiEx_inH1 m hM_pos).smul _) =
      (c0Val m M hM_pos : ℂ) • weakDeriv (eta m M hM_pos) (eta_inH1 m hM_pos) := by
    unfold psiStarL2
    rw [weakDeriv_smul _ (psiEx_inH1 m hM_pos), weakDeriv_psiEx_eq_weakDeriv_eta]
  filter_upwards [Lp.coeFn_smul (c0Val m M hM_pos : ℂ)
      (weakDeriv (eta m M hM_pos) (eta_inH1 m hM_pos)),
    ae_norm_weakDeriv_eta_le_largeM m hM hM_lg] with t ht_smul ht_bd
  rw [hD, ht_smul, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (c0Val_pos m hM_pos).le]
  calc
    c0Val m M hM_pos * ‖(weakDeriv (eta m M hM_pos) (eta_inH1 m hM_pos) : AddCircle (2 : ℝ) → ℂ) t‖
        ≤ 1 * (63 * m.v1 / (1 - m.v_max) ^ 2) :=
          mul_le_mul (c0Val_le_one m hM_pos) ht_bd (norm_nonneg _) zero_le_one
    _ = 63 * m.v1 / (1 - m.v_max) ^ 2 := one_mul _

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: for any `UncorrelatedBlockPhaseModel` at `M = M0_pos m.v_max`,
`1/3 ≤ ψ*(0) ≤ 1` and `|ψ*(0) - c₀| ≤ 5 m.v1 / ((1 - m.v_max)² M^{3/4})`. -/
example (m : UncorrelatedBlockPhaseModel) :
    (1 : ℝ) / 3 ≤ psiStarFun m (M0_pos m.v_max) (by linarith [one_le_M0_pos m.hv_max_lt_one]) 0 ∧
    |psiStarFun m (M0_pos m.v_max) (by linarith [one_le_M0_pos m.hv_max_lt_one]) 0| ≤ 1 :=
  ⟨psiStarFun_ge_one_third m le_rfl 0, abs_psiStarFun_le_one m _ 0⟩

end HardGapBarrier1.AdjointConservation
