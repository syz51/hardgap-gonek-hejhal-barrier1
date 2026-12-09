/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import HardGapBarrier1.AdjointConservation.T2C_AdjointDischarge
import Mathlib.Tactic

/-!
# Verified Solution — Shard 2: Adjoint-Conservation `L¹` Lower Bound & `H¹` Ceiling (`SolutionAdjoint`)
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

theorem thm2_weak_deriv_psiStar_largeM :
    ∀ (m : UncorrelatedBlockPhaseModel) (M : ℝ) (hM : 1 ≤ M),
      (1 - m.v_max)⁻¹ ^ 2 ≤ M →
      ∀ᵐ t ∂haar2, ‖(weakDeriv (psiStarL2 m M (by linarith))
        ((psiEx_inH1 m (by linarith)).smul _) : AddCircle (2 : ℝ) → ℂ) t‖ ≤
        63 * m.v1 / (1 - m.v_max) ^ 2 :=
  fun m _ hM hM_lg => ae_norm_weakDeriv_psiStar_le_largeM m hM hM_lg

end HardGapBarrier1.Paper
