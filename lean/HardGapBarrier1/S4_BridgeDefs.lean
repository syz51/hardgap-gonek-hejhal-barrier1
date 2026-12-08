/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import HardGapBarrier1.SubHorizonRS2.T2B_RS2Defs
import HardGapBarrier1.AdjointConservation.T2C_AdjointDefs
import HardGapBarrier1.HarperComb.T3B_CutDef
import HardGapBarrier1.ShellLowerBound.T3D_ShellDefs

/-!
# Observable Bridge Predicates (`S4_BridgeDefs`)

Defines the genuine mathematical realization predicates `PairCorrelationRealization`,
`ShellBoundaryJumpDecomposition`, `UncorrelatedBlockPhaseRealizationWith`,
`UncorrelatedBlockPhaseRealization`, and the explicit effective seam constant `c_eff_of_model`.
-/

set_option autoImplicit false

open scoped BigOperators Classical Real
open Complex MeasureTheory Real Set AddCircle
open Foundations.LibOp
open HardGapBarrier1.SubHorizonRS2
open HardGapBarrier1.AdjointConservation
open HardGapBarrier1.HarperComb
open HardGapBarrier1.ShellLowerBound

namespace HardGapBarrier1

noncomputable section

/-- Pair-correlation realization predicate for an `UncorrelatedBlockPhaseModel` on `[T₀, 2 T₀]`. -/
def PairCorrelationRealization (m : UncorrelatedBlockPhaseModel) (M T₀ : ℝ) : Prop :=
  ∃ (hM : 0 < M) (f_u : AddCircle (2 : ℝ) → ℝ) (f_uL2 : Circle2L2),
    Continuous f_u ∧
    (∀ t, f_u (-t) = f_u t) ∧
    f_uL2 ∈ EvenSubspace ∧
    IsRealL2 f_uL2 ∧
    ((fun t => (f_u t : ℂ)) =ᵐ[haar2] (f_uL2 : AddCircle (2 : ℝ) → ℂ)) ∧
    1 ≤ (1 / 2 : ℝ) + ∫ α in (0 : ℝ)..1, f_u (α : AddCircle (2 : ℝ)) ∧
    ∀ L_lip : ℝ,
      (∀ᵐ t ∂haar2, ‖(weakDeriv (psiStarL2 m M hM) ((psiEx_inH1 m hM).smul _) :
        AddCircle (2 : ℝ) → ℂ) t‖ ≤ L_lip) →
      (∫ α in (0 : ℝ)..1,
        |blockPhaseDensity m M hM f_u f_uL2 (α : AddCircle (2 : ℝ)) - F_Y_dyad M T₀ α|) ≤
        (1 - ((unfoldBeta T₀ T₀) ^ 2)⁻¹) +
          (3 / 4 + Real.log 2) * L_lip / Real.log T₀

/-- Boundary-jump decomposition predicate with parametric bridge constants `C_br, C_err`. -/
def ShellBoundaryJumpDecomposition (m : UncorrelatedBlockPhaseModel)
    (δ_gap β c₀ C_br C_err M T₀ : ℝ) : Prop :=
  shellEnergyUnweighted c₀ T₀ ≤
    C_br * E_cut m δ_gap β M T₀ + C_err / Real.log (Real.log T₀)

/-- Parametric uncorrelated block-phase spectral realization predicate. -/
def UncorrelatedBlockPhaseRealizationWith (m : UncorrelatedBlockPhaseModel)
    (δ_gap β c₀ C_br C_err M T₀ : ℝ) : Prop :=
  PairCorrelationRealization m M T₀ ∧
  ShellBoundaryJumpDecomposition m δ_gap β c₀ C_br C_err M T₀

/-- Canonical uncorrelated block-phase realization predicate (`C_br = 1`, `C_err = 1`). -/
def UncorrelatedBlockPhaseRealization (m : UncorrelatedBlockPhaseModel)
    (δ_gap β c₀ : ℝ) (M T₀ : ℝ) : Prop :=
  UncorrelatedBlockPhaseRealizationWith m δ_gap β c₀ 1 1 M T₀

/-- Explicit positive effective seam constant `c_eff(m) > 0` (independent of `M` and `T₀`). -/
def c_eff_of_model (m : UncorrelatedBlockPhaseModel) : ℝ :=
  (1 / 750 : ℝ) / (19 + 95 / (1 - m.v_max) ^ 2)

end

end HardGapBarrier1
