/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import HardGapBarrier1.AdjointConservation.T2C_AdjointDischarge
import HardGapBarrier1.AdjointConservation.T2C_S09Sym4Bonus
import HardGapBarrier1.T1_CertsAndSeam
import Mathlib.Tactic

/-!
# Verified Solution — Shard 2: Adjoint-Conservation `L¹` Lower Bound (`SolutionAdjoint`)
-/

set_option autoImplicit false

open scoped BigOperators Classical Real
open Complex MeasureTheory Real Set AddCircle
open Foundations.LibOp
open HardGapBarrier1.AdjointConservation

namespace HardGapBarrier1.Paper

theorem thm2_adjoint_l1_lower_above_M0 :
    ∀ (m : UncorrelatedBlockPhaseModel) (F_Y : ℝ → ℝ → ℝ → ℝ),
      BlockPhaseFormFactor m F_Y →
      ∀ M T₀ : ℝ, M0_margin m.v_max ≤ M →
        (1 / 750 : ℝ) * m.v1 / M ≤ ∫ α in (0 : ℝ)..1, |F_Y M T₀ α - α| :=
  fun _ _ hF _ T₀ hM => adjoint_l1_lower_above_M0 hF hM T₀

theorem thm2_adjoint_l1_lower_allM_small_vmax :
    ∀ (m : UncorrelatedBlockPhaseModel) (F_Y : ℝ → ℝ → ℝ → ℝ),
      20 * m.v_max / (1 - m.v_max) ^ 2 ≤ 1 / 500 →
      BlockPhaseFormFactor m F_Y →
      ∀ M T₀ : ℝ, 1 ≤ M →
        (1 / 750 : ℝ) * m.v1 / M ≤ ∫ α in (0 : ℝ)..1, |F_Y M T₀ α - α| :=
  fun _ _ hsm hF _ T₀ hM => adjoint_l1_lower_allM_small_vmax hsm hF hM T₀

theorem thm2_weak_deriv_psiStar_largeM :
    ∀ (m : UncorrelatedBlockPhaseModel) (M : ℝ) (hM : 1 ≤ M),
      (1 - m.v_max)⁻¹ ^ 2 ≤ M →
      ∀ᵐ t ∂haar2, ‖(weakDeriv (psiStarL2 m M (by linarith))
        ((psiEx_inH1 m (by linarith)).smul _) : AddCircle (2 : ℝ) → ℂ) t‖ ≤
        63 * m.v1 / (1 - m.v_max) ^ 2 :=
  fun m _ hM hM_lg => ae_norm_weakDeriv_psiStar_le_largeM m hM hM_lg

theorem thm2_sym4_three_line_identity :
    ∀ (M_v : Circle2L2 →L[ℂ] Circle2L2) {M : ℝ} (hM : 0 < M) (m_M : ℝ),
      let h_M := ((1 : Circle2L2 →L[ℂ] Circle2L2) - fejerOp M hM) (M_v constOneL2)
      let u_M := (m_M : ℂ) • constOneL2 - h_M
      let ψ_M := constOneL2 - u_M
      ((1 : Circle2L2 →L[ℂ] Circle2L2) - ((1 : Circle2L2 →L[ℂ] Circle2L2) - fejerOp M hM).comp M_v) ψ_M =
        ((1 - m_M : ℝ) : ℂ) • constOneL2 + ((1 : Circle2L2 →L[ℂ] Circle2L2) - fejerOp M hM) (M_v u_M) :=
  fun M_v _ hM m_M => s09_three_line_identity M_v hM m_M

theorem thm2_sym4_margin_allM :
    ∀ M : ℝ, 1 ≤ M →
      (∀ t : AddCircle (2 : ℝ), (1 / 2 : ℝ) ≤ sym4_psiM M t ∧ sym4_psiM M t ≤ 1) ∧
      (1 / 100 : ℝ) / M ≤ (1 - 1 / (4 * M) - 1 / (16 * M ^ 2)) - cuePairing (sym4_psiM M) :=
  fun _ hM => ⟨fun t => sym4_psiM_mem_Icc hM t, sym4_margin_allM hM⟩

theorem thm2_bh025_rational_lp_bound :
    ∀ {p : Fin 9 → ℚ} {e : Fin 8 → ℚ},
      DiscreteL1LPFeasible bh025Profile p e →
      (22 / 1000 : ℚ) < (277491 / 12500000 : ℚ) ∧
      (277491 / 12500000 : ℚ) ≤ 4 * ∑ m : Fin 8, wtInt m * e m :=
  fun hfeas => bh_025_rational_lp_lower_bound hfeas

theorem thm2_sym3050_rational_lp_bound :
    ∀ {p : Fin 9 → ℚ} {e : Fin 8 → ℚ},
      DiscreteL1LPFeasible sym3050Profile p e →
      (26 / 1000 : ℚ) < (16669 / 625000 : ℚ) ∧
      (16669 / 625000 : ℚ) ≤ (8 / 3 : ℚ) * ∑ m : Fin 8, wtInt m * e m :=
  fun hfeas => sym3_050_rational_lp_lower_bound hfeas

theorem thm2_jump_variance_le_eight_v1 :
    ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν],
      ∫ p : ℝ × ℝ,
        ‖Complex.exp ((4 * Real.pi * p.2 : ℝ) * Complex.I) -
          Complex.exp ((4 * Real.pi * p.1 : ℝ) * Complex.I)‖ ^ 2 ∂(ν.prod ν) ≤
        8 * blockPhaseVar ν 1 :=
  fun ν _ => integral_jump_variance_le_eight_v1 ν

end HardGapBarrier1.Paper
