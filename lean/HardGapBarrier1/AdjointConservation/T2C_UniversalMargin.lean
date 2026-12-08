/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import HardGapBarrier1.AdjointConservation.T2C_UniversalErr
import HardGapBarrier1.AdjointConservation.T2C_AdjointDefs

/-!
# Barrier 1 Section — Universal Positive Adjoint Margin `c₀ - ⟨ψ*, F_CUE⟩` (`T2C_UniversalMargin`)

100% Mathlib-only proof of the universal positive adjoint-conservation margin (`standalone formalization`):
- `1 - ⟨ψ_ex, F_CUE⟩ ≥ (cUnivACUE - 20 m.v1 / ((1 - m.v_max)² √M)) * m.v1 / M` for ALL `M ≥ 1`,
- `c₀ - ⟨ψ*, F_CUE⟩ ≥ (1 / 750) * m.v1 / M` for ALL `M ≥ M0_margin m.v_max`,
- `c₀ - ⟨ψ*, F_CUE⟩ ≥ (1 / 750) * m.v1 / M` for ALL `M ≥ 1` whenever `20 m.v_max / (1 - m.v_max)² ≤ 1 / 500`.
-/

set_option autoImplicit false

open scoped BigOperators ENNReal
open Complex MeasureTheory Set AddCircle ContinuousLinearMap Filter Topology intervalIntegral
open Foundations.LibOp

namespace HardGapBarrier1.AdjointConservation

noncomputable section

/-! ## 3. Universal Positive Margin Theorems (`M ≥ M0_margin` & Small-`v_max` All `M ≥ 1`) -/

/-- Exact decomposition `1 - ⟨ψ_ex, F_CUE⟩ ≥ (cUnivACUE - 20 m.v1 / ((1 - m.v_max)² √M)) m.v1 / M`
for ALL `M ≥ 1`. -/
theorem one_sub_cuePairing_psiExFun_ge (m : UncorrelatedBlockPhaseModel) {M : ℝ} (hM : 1 ≤ M) :
    (cUnivACUE - 20 * m.v1 / ((1 - m.v_max) ^ 2 * Real.sqrt M)) * m.v1 / M ≤
      1 - cuePairing (psiExFun m M (by linarith)) := by
  have hM_pos : 0 < M := by linarith
  set f1 := ((1 : Circle2L2 →L[ℂ] Circle2L2) - fejerOp M hM_pos) (v1L2 m)
  set f2 := ((1 : Circle2L2 →L[ℂ] Circle2L2) - fejerOp M hM_pos) (mulV1Op m (eta m M hM_pos))
  have hf1_sum : Summable (fun k : ℤ => ‖fourierEquiv2 f1 k‖) :=
    (gagliardo_nirenberg_l1 ((v1L2_inH1 m).apply_one_sub_fejerOp hM_pos) (by
      rw [fourierEquiv2_one_sub_fejerOp]; simp [fejerWeight])).1
  have hf2_sum : Summable (fun k : ℤ => ‖fourierEquiv2 f2 k‖) :=
    (gagliardo_nirenberg_l1 (((eta_inH1 m hM_pos).apply_mulV1Op m).apply_one_sub_fejerOp hM_pos) (by
      rw [fourierEquiv2_one_sub_fejerOp]; simp [fejerWeight])).1
  have heta_eq : etaFun m M hM_pos =
      fun t => (fourierEval f1 t).re + (fourierEval f2 t).re := by
    ext t
    unfold etaFun
    have hadd : fourierEval (eta m M hM_pos) t = fourierEval f1 t + fourierEval f2 t := by
      unfold fourierEval
      have hterm : ∀ k : ℤ, fourierEquiv2 (eta m M hM_pos) k * fourier (T := (2 : ℝ)) k t =
          fourierEquiv2 f1 k * fourier (T := (2 : ℝ)) k t +
          fourierEquiv2 f2 k * fourier (T := (2 : ℝ)) k t := fun k => by
        have heq_eta : eta m M hM_pos = f1 + f2 := eta_eq_T_add m hM_pos
        rw [heq_eta, map_add, lp.coeFn_add, Pi.add_apply, add_mul]
      simp_rw [hterm]
      have hs1_n : Summable (fun k : ℤ => ‖fourierEquiv2 f1 k * fourier (T := (2 : ℝ)) k t‖) :=
        hf1_sum.congr fun k => by simp
      have hs2_n : Summable (fun k : ℤ => ‖fourierEquiv2 f2 k * fourier (T := (2 : ℝ)) k t‖) :=
        hf2_sum.congr fun k => by simp
      exact hs1_n.of_norm.tsum_add hs2_n.of_norm
    rw [hadd, Complex.add_re]
  have hpsi_cp : 1 - cuePairing (psiExFun m M hM_pos) =
      -cuePairing (fun t => (fourierEval f1 t).re) - cuePairing (fun t => (fourierEval f2 t).re) := by
    unfold psiExFun
    rw [cuePairing_add (f := fun _ => (1 : ℝ)) (g := etaFun m M hM_pos) continuous_const (continuous_etaFun m hM_pos),
      cuePairing_const_one, heta_eq,
      cuePairing_add (f := fun t => (fourierEval f1 t).re) (g := fun t => (fourierEval f2 t).re)
        (Complex.continuous_re.comp (continuous_fourierEval hf1_sum))
        (Complex.continuous_re.comp (continuous_fourierEval hf2_sum))]
    ring
  rw [hpsi_cp]
  have hmain := neg_cuePairing_one_sub_fejerOp_v1L2_ge m hM
  have herr := (abs_le.mp (abs_cuePairing_one_sub_fejerOp_mulV1_eta_le m hM)).2
  have hrew : (cUnivACUE - 20 * m.v1 / ((1 - m.v_max) ^ 2 * Real.sqrt M)) * m.v1 / M =
      (cUnivACUE / M) * m.v1 - 20 * m.v1 ^ 2 / ((1 - m.v_max) ^ 2 * M * Real.sqrt M) := by ring
  linarith

lemma one_le_M0_margin {v_max : ℝ} (hv : v_max < 1) : 1 ≤ M0_margin v_max :=
  le_trans (one_le_M0_pos hv) (le_max_left _ _)

/-- **Universal Positive Adjoint Margin (`M ≥ M0_margin m.v_max`):**
`c₀ - ⟨ψ*, F_CUE⟩ ≥ (1 / 750) * m.v1 / M > 0` for EVERY `UncorrelatedBlockPhaseModel`. -/
theorem c0Val_sub_cuePairing_psiStarFun_ge (m : UncorrelatedBlockPhaseModel) {M : ℝ}
    (hM : M0_margin m.v_max ≤ M) :
    (1 / 750 : ℝ) * m.v1 / M ≤
      c0Val m M (by linarith [one_le_M0_margin m.hv_max_lt_one]) -
      cuePairing (psiStarFun m M (by linarith [one_le_M0_margin m.hv_max_lt_one])) := by
  have hM_pos_th : M0_pos m.v_max ≤ M := le_trans (le_max_left _ _) hM
  have hM_lg : (10000 / (1 - m.v_max) ^ 2) ^ 2 ≤ M := le_trans (le_max_right _ _) hM
  have hM1 : 1 ≤ M := le_trans (one_le_M0_pos m.hv_max_lt_one) hM_pos_th
  have hM_pos : 0 < M := by linarith
  have h1mv : 0 < 1 - m.v_max := sub_pos.mpr m.hv_max_lt_one
  have hv1_lt1 : m.v1 < 1 := lt_of_le_of_lt m.v1_le_vmax m.hv_max_lt_one
  have hsqrt_ge : 10000 / (1 - m.v_max) ^ 2 ≤ Real.sqrt M := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 10000 / (1 - m.v_max) ^ 2)]
    exact Real.sqrt_le_sqrt hM_lg
  have herr_small : 20 * m.v1 / ((1 - m.v_max) ^ 2 * Real.sqrt M) ≤ 1 / 500 := by
    rw [div_le_iff₀ (by positivity)]
    have h1 := mul_le_mul_of_nonneg_left hsqrt_ge (sq_nonneg (1 - m.v_max))
    rw [mul_div_cancel₀ _ (sq_pos_of_pos h1mv).ne'] at h1
    nlinarith [m.v1_pos]
  have h1 := one_sub_cuePairing_psiExFun_ge m hM1
  have hcU := cUnivACUE_gt
  have hpsi_ge : (1 / 500 : ℝ) * m.v1 / M ≤ 1 - cuePairing (psiExFun m M hM_pos) := by
    have hcoeff : (1 / 500 : ℝ) ≤ cUnivACUE - 20 * m.v1 / ((1 - m.v_max) ^ 2 * Real.sqrt M) := by linarith
    have hmul := mul_le_mul_of_nonneg_right hcoeff (show (0 : ℝ) ≤ m.v1 / M by positivity [m.v1_pos])
    linarith [show (cUnivACUE - 20 * m.v1 / ((1 - m.v_max) ^ 2 * Real.sqrt M)) * (m.v1 / M) =
      (cUnivACUE - 20 * m.v1 / ((1 - m.v_max) ^ 2 * Real.sqrt M)) * m.v1 / M by ring,
      show (1 / 500 : ℝ) * (m.v1 / M) = (1 / 500 : ℝ) * m.v1 / M by ring]
  have hc0_ge : (2 / 3 : ℝ) ≤ c0Val m M hM_pos := by
    have hA_pos : 0 < 10 / (1 - m.v_max) ^ 2 := by positivity
    have hM_ge : (10 / (1 - m.v_max) ^ 2) ^ ((4 : ℝ) / 3) ≤ M := by unfold M0_pos at hM_pos_th; linarith
    have hpow : 10 / (1 - m.v_max) ^ 2 ≤ M ^ ((3 : ℝ) / 4) := by
      have h1' := Real.rpow_le_rpow (by positivity) hM_ge (show (0 : ℝ) ≤ 3 / 4 by norm_num)
      rwa [← Real.rpow_mul hA_pos.le, show ((4 : ℝ) / 3) * ((3 : ℝ) / 4) = 1 by norm_num, Real.rpow_one] at h1'
    have heta_half : 5 * m.v1 / ((1 - m.v_max) ^ 2 * M ^ ((3 : ℝ) / 4)) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      have hmul := mul_le_mul_of_nonneg_left hpow (sq_nonneg (1 - m.v_max))
      rw [mul_div_cancel₀ _ (sq_pos_of_pos h1mv).ne'] at hmul; nlinarith [m.v1_pos]
    unfold c0Val
    have hmax_hi : psiExMax m M hM_pos ≤ 3 / 2 := by linarith [psiExMax_le m hM1]
    have hinv := inv_anti₀ (lt_of_lt_of_le zero_lt_one (one_le_psiExMax m hM_pos)) hmax_hi
    linarith [show ((3 : ℝ) / 2)⁻¹ = 2 / 3 by norm_num]
  have hscale : c0Val m M hM_pos - cuePairing (psiStarFun m M hM_pos) =
      c0Val m M hM_pos * (1 - cuePairing (psiExFun m M hM_pos)) := by
    unfold psiStarFun; rw [cuePairing_smul]; ring
  rw [hscale]
  have hmul := mul_le_mul hc0_ge hpsi_ge (by positivity [m.v1_pos]) (c0Val_pos m hM_pos).le
  linarith [show (2 / 3 : ℝ) * ((1 / 500 : ℝ) * m.v1 / M) = (1 / 750 : ℝ) * m.v1 / M by ring]

/-- **Unconditional All-`M ≥ 1` Adjoint Margin for Small-`v_max` Models:**
whenever `20 * m.v_max / (1 - m.v_max)² ≤ 1 / 500`, `c₀ - ⟨ψ*, F_CUE⟩ ≥ (1 / 750) * m.v1 / M`
for EVERY `M ≥ 1`! -/
theorem c0Val_sub_cuePairing_psiStarFun_ge_allM_of_small_vmax (m : UncorrelatedBlockPhaseModel)
    (hsmall : 20 * m.v_max / (1 - m.v_max) ^ 2 ≤ 1 / 500) {M : ℝ} (hM : 1 ≤ M) :
    (1 / 750 : ℝ) * m.v1 / M ≤
      c0Val m M (by linarith) - cuePairing (psiStarFun m M (by linarith)) := by
  have hM_pos : 0 < M := by linarith
  have h1mv : 0 < 1 - m.v_max := sub_pos.mpr m.hv_max_lt_one
  have hsqrt1 : 1 ≤ Real.sqrt M := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hM
  have herr_small : 20 * m.v1 / ((1 - m.v_max) ^ 2 * Real.sqrt M) ≤ 1 / 500 := by
    calc 20 * m.v1 / ((1 - m.v_max) ^ 2 * Real.sqrt M)
        ≤ 20 * m.v1 / ((1 - m.v_max) ^ 2 * 1) :=
          div_le_div_of_nonneg_left (by positivity [m.v1_pos]) (by positivity)
            (mul_le_mul_of_nonneg_left hsqrt1 (sq_nonneg _))
      _ = 20 * m.v1 / (1 - m.v_max) ^ 2 := by ring
      _ ≤ 20 * m.v_max / (1 - m.v_max) ^ 2 :=
          div_le_div_of_nonneg_right (by linarith [m.v1_le_vmax]) (sq_nonneg _)
      _ ≤ 1 / 500 := hsmall
  have h1 := one_sub_cuePairing_psiExFun_ge m hM
  have hcU := cUnivACUE_gt
  have hpsi_ge : (1 / 500 : ℝ) * m.v1 / M ≤ 1 - cuePairing (psiExFun m M hM_pos) := by
    have hcoeff : (1 / 500 : ℝ) ≤ cUnivACUE - 20 * m.v1 / ((1 - m.v_max) ^ 2 * Real.sqrt M) := by linarith
    have hmul := mul_le_mul_of_nonneg_right hcoeff (show (0 : ℝ) ≤ m.v1 / M by positivity [m.v1_pos])
    linarith [show (cUnivACUE - 20 * m.v1 / ((1 - m.v_max) ^ 2 * Real.sqrt M)) * (m.v1 / M) =
      (cUnivACUE - 20 * m.v1 / ((1 - m.v_max) ^ 2 * Real.sqrt M)) * m.v1 / M by ring,
      show (1 / 500 : ℝ) * (m.v1 / M) = (1 / 500 : ℝ) * m.v1 / M by ring]
  have hc0_ge : (2 / 3 : ℝ) ≤ c0Val m M hM_pos := by
    have hM34 : 1 ≤ M ^ ((3 : ℝ) / 4) := Real.one_le_rpow hM (by norm_num)
    have heta_half : 5 * m.v1 / ((1 - m.v_max) ^ 2 * M ^ ((3 : ℝ) / 4)) ≤ 1 / 2 := by
      have hA : 5 * m.v1 / ((1 - m.v_max) ^ 2 * M ^ ((3 : ℝ) / 4)) ≤
          5 * m.v_max / (1 - m.v_max) ^ 2 := by
        calc _ ≤ 5 * m.v1 / ((1 - m.v_max) ^ 2 * 1) :=
              div_le_div_of_nonneg_left (by positivity [m.v1_pos]) (by positivity)
                (mul_le_mul_of_nonneg_left hM34 (sq_nonneg _))
          _ = 5 * m.v1 / (1 - m.v_max) ^ 2 := by ring
          _ ≤ 5 * m.v_max / (1 - m.v_max) ^ 2 :=
              div_le_div_of_nonneg_right (by linarith [m.v1_le_vmax]) (sq_nonneg _)
      linarith [show 5 * m.v_max / (1 - m.v_max) ^ 2 =
        (1 / 4 : ℝ) * (20 * m.v_max / (1 - m.v_max) ^ 2) by ring]
    unfold c0Val
    have hmax_hi : psiExMax m M hM_pos ≤ 3 / 2 := by linarith [psiExMax_le m hM]
    have hinv := inv_anti₀ (lt_of_lt_of_le zero_lt_one (one_le_psiExMax m hM_pos)) hmax_hi
    linarith [show ((3 : ℝ) / 2)⁻¹ = 2 / 3 by norm_num]
  have hscale : c0Val m M hM_pos - cuePairing (psiStarFun m M hM_pos) =
      c0Val m M hM_pos * (1 - cuePairing (psiExFun m M hM_pos)) := by
    unfold psiStarFun; rw [cuePairing_smul]; ring
  rw [hscale]
  have hmul := mul_le_mul hc0_ge hpsi_ge (by positivity [m.v1_pos]) (c0Val_pos m hM_pos).le
  linarith [show (2 / 3 : ℝ) * ((1 / 500 : ℝ) * m.v1 / M) = (1 / 750 : ℝ) * m.v1 / M by ring]

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: for any `UncorrelatedBlockPhaseModel` at `M = M0_margin m.v_max`,
`c₀ - ⟨ψ*, F_CUE⟩ ≥ (1 / 750) * m.v1 / M`. -/
example (m : UncorrelatedBlockPhaseModel) :
    (1 / 750 : ℝ) * m.v1 / M0_margin m.v_max ≤
      c0Val m (M0_margin m.v_max) (by linarith [one_le_M0_margin m.hv_max_lt_one]) -
      cuePairing (psiStarFun m (M0_margin m.v_max) (by linarith [one_le_M0_margin m.hv_max_lt_one])) :=
  c0Val_sub_cuePairing_psiStarFun_ge m le_rfl

end HardGapBarrier1.AdjointConservation
