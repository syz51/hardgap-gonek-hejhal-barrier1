/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import FormalMath.Zeta23.Statement.SeamClosed
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Sub-Horizon Dyadic Pair-Correlation Core Definitions (`T2B_RS2Defs`)

Proof-free definitions of the Montgomery Lorentzian weight `montgomeryW`, the dyadic
pair-correlation densities `F_dyad` and `F_Y_dyad`, and the local unfolding ratio `unfoldBeta`.
-/

set_option autoImplicit false

namespace HardGapBarrier1.SubHorizonRS2

open Complex Set
open scoped BigOperators Real

noncomputable section

/-- Montgomery pair-correlation weight `w(u) = 4 / (4 + u²)`. -/
def montgomeryW (u : ℝ) : ℝ := 4 / (4 + u ^ 2)

/-- Finite set of nontrivial zeros of `ζ` with ordinate in `(T, 2T]`. -/
def dyadicZeros (T : ℝ) : Finset ℂ := (Zeta23.zerosIn_finite T (2 * T)).toFinset

/-- Raw dyadic pair-correlation double sum `∑_{T < γ₁, γ₂ ≤ 2T} m₁ m₂ cos((γ₁ - γ₂) log x) w(γ₁ - γ₂)`. -/
def F_raw (x T : ℝ) : ℝ :=
  ∑ ρ₁ ∈ dyadicZeros T, ∑ ρ₂ ∈ dyadicZeros T,
    ((Zeta23.zeroMult ρ₁ * Zeta23.zeroMult ρ₂ : ℕ) : ℝ) *
      (Real.cos ((ρ₁.im - ρ₂.im) * Real.log x) * montgomeryW (ρ₁.im - ρ₂.im))

/-- Normalized dyadic pair-correlation function `F_dyad(α; X, T) = (2π / (T log X)) F_raw(X^α, T)`. -/
def F_dyad (α X T : ℝ) : ℝ := (2 * Real.pi / (T * Real.log X)) * F_raw (X ^ α) T

/-- Literal dyadic pair-correlation density minus the archimedean spike, at `X = T₀ / π`.
Uniform in block length `M ≥ 1` (decoupled from any block-phase model). -/
def F_Y_dyad (_M T₀ α : ℝ) : ℝ :=
  F_dyad α (T₀ / Real.pi) T₀ - (T₀ / Real.pi) ^ (-(2 * α)) * Real.log (T₀ / Real.pi)

/-- Local unfolding ratio `β(t) = log(T₀ / π) / log(t / (2π))` on the dyadic window `[T₀, 2T₀]`. -/
def unfoldBeta (T₀ t : ℝ) : ℝ :=
  Real.log (T₀ / Real.pi) / Real.log (t / (2 * Real.pi))

end

end HardGapBarrier1.SubHorizonRS2
