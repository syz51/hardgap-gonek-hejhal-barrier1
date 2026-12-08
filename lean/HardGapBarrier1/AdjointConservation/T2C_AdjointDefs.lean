/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import HardGapBarrier1.AdjointConservation.T2C_UniformH1
import HardGapBarrier1.AdjointConservation.T2C_CuePairing

/-!
# Adjoint-Conservation Core Definitions (`T2C_AdjointDefs`)

Shared definitions for the uncorrelated block-phase operator `blockPhaseOp`, Fejér kernel
`fejerKernelReal`, smooth pair-correlation density `blockPhaseDensity`, `BlockPhaseFormFactor`,
universal margin threshold `M0_margin`, and regularized dual witness `sym4_psiM`.
-/

set_option autoImplicit false

open scoped BigOperators ENNReal
open Complex MeasureTheory Set AddCircle ContinuousLinearMap
open Foundations.LibOp

namespace HardGapBarrier1.AdjointConservation

noncomputable section

/-- Explicit universal margin threshold `M0_margin v_max ≥ M0_pos v_max`. -/
def M0_margin (v_max : ℝ) : ℝ :=
  max (M0_pos v_max) ((10000 / (1 - v_max) ^ 2) ^ 2)

/-- Regularized dual witness `ψ_M(t) = 1 - (1 + cos(π t)) / (4 M)` for the `Sym4` (`v_max = 1`) model. -/
def sym4_psiM (M : ℝ) (t : AddCircle (2 : ℝ)) : ℝ :=
  1 - (1 + (fourier (T := (2 : ℝ)) 1 t).re) / (4 * M)

/-- Literal uncorrelated block-phase operator `L_M = I - M_{v₁} (I - K_{2M})` on `L²(ℝ/2ℤ, ℂ)`. -/
def blockPhaseOp (m : UncorrelatedBlockPhaseModel) (M : ℝ) (hM : 0 < M) :
    Circle2L2 →L[ℂ] Circle2L2 :=
  (1 : Circle2L2 →L[ℂ] Circle2L2) - (mulV1Op m).comp ((1 : Circle2L2 →L[ℂ] Circle2L2) - fejerOp M hM)

/-- Real Fejér kernel for arbitrary real `M > 0`: `K_{2M}^{ker}(t) = ∑_{|k|≤⌊2M⌋} (1 - |k|/(2M)) cos(π k t)`. -/
def fejerKernelReal (M : ℝ) (t : AddCircle (2 : ℝ)) : ℝ :=
  ∑ k ∈ Finset.Icc (-((Nat.floor (2 * M) : ℕ) : ℤ)) ((Nat.floor (2 * M) : ℕ) : ℤ),
    fejerWeight M k * (fourier (T := (2 : ℝ)) k t).re

/-- Literal smooth uncorrelated block-phase pair-correlation density on `AddCircle (2 : ℝ)`:
`F_y(t) = (1 - v₁(t)) f_u(t) + v₁(t) * ((K_{2M} f_u)(t) + (1 / 2) K_{2M}^{ker}(t))`. -/
def blockPhaseDensity (m : UncorrelatedBlockPhaseModel) (M : ℝ) (hM : 0 < M)
    (f_u : AddCircle (2 : ℝ) → ℝ) (f_uL2 : Circle2L2) (t : AddCircle (2 : ℝ)) : ℝ :=
  (1 - v1Circle m t) * f_u t +
    v1Circle m t * ((fourierEval (fejerOp M hM f_uL2) t).re + (1 / 2 : ℝ) * fejerKernelReal M t)

/-- Literal uncorrelated block-phase pair-correlation family `F_Y(M, T₀, α) = L_M(δ₀/2 + f_u(M, T₀))`. -/
structure BlockPhaseFormFactor (m : UncorrelatedBlockPhaseModel) (F_Y : ℝ → ℝ → ℝ → ℝ) where
  /-- Input smooth pair-correlation density `f_u(M, T₀)` on `AddCircle (2 : ℝ)`. -/
  f_u : ℝ → ℝ → AddCircle (2 : ℝ) → ℝ
  /-- `L²` representative of `f_u(M, T₀)`. -/
  f_uL2 : ℝ → ℝ → Circle2L2
  /-- Continuity of `f_u`. -/
  hcont : ∀ M T₀, 1 ≤ M → Continuous (f_u M T₀)
  /-- Evenness of `f_u`. -/
  heven : ∀ M T₀, 1 ≤ M → ∀ t, f_u M T₀ (-t) = f_u M T₀ t
  /-- Evenness in `L²`. -/
  hevenL2 : ∀ M T₀, 1 ≤ M → f_uL2 M T₀ ∈ EvenSubspace
  /-- Reality in `L²`. -/
  hrealL2 : ∀ M T₀, 1 ≤ M → IsRealL2 (f_uL2 M T₀)
  /-- `L²` representative agreement. -/
  hae : ∀ M T₀, 1 ≤ M → (fun t => (f_u M T₀ t : ℂ)) =ᵐ[haar2] (f_uL2 M T₀ : AddCircle (2 : ℝ) → ℂ)
  /-- Total mass normalization `p₀ := 1/2 + ∫_0^1 f_u ≥ 1`. -/
  hmass : ∀ M T₀, 1 ≤ M → 1 ≤ (1 / 2 : ℝ) + ∫ α in (0 : ℝ)..1, f_u M T₀ (α : AddCircle (2 : ℝ))
  /-- Exact uncorrelated block-phase output formula on `[0, 1]`. -/
  hFY_eq : ∀ M T₀ (hM : 1 ≤ M) (α : ℝ), α ∈ Set.Icc (0 : ℝ) 1 →
    F_Y M T₀ α = blockPhaseDensity m M (by linarith) (f_u M T₀) (f_uL2 M T₀) (α : AddCircle (2 : ℝ))

end

end HardGapBarrier1.AdjointConservation
