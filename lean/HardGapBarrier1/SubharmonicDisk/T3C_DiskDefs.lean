/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import HardGapBarrier1.T1_Defs

/-!
# Subharmonic-Disk Boundary Energy Core Definitions (`T3C_DiskDefs`)

Proof-free definitions of the integrated adversarial-boundary energy `loss2BoundaryEnergy`
and the bounded-`p` decay exponent `diskDecayExp`.
-/

set_option autoImplicit false

open scoped BigOperators Classical Real
open Complex MeasureTheory Real Set

namespace HardGapBarrier1.SubharmonicDisk

noncomputable section

/-- Integrated adversarial boundary energy over `α ∈ [1 / log T₀, 1 / 2]`:
`∫_{1 / log T₀}^{1/2} ((1 / T₀) ∑_{t ∈ B} |ζ(1/2 + α + i t)|⁻²)^{1/2} dα`. -/
def bdyEnergy (B : Finset ℝ) (T₀ : ℝ) : ℝ :=
  ∫ α in (1 / Real.log T₀)..(1 / 2),
    Real.sqrt ((1 / T₀) * ∑ t ∈ B,
      ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-2 : ℝ))

/-- Alias retaining compatibility with internal subharmonic-disk proof modules. -/
abbrev loss2BoundaryEnergy : Finset ℝ → ℝ → ℝ := bdyEnergy

/-- Bounded-`p` Subharmonic Disk decay exponent `e(λ) > 0`:
`(1/2)(√(1 + λ) - 1)²` for `0 < λ ≤ 3`, and `(λ - 1) / 4` for `λ > 3`. -/
def diskDecayExp (lam : ℝ) : ℝ :=
  if lam ≤ 3 then (1 / 2 : ℝ) * (Real.sqrt (1 + lam) - 1) ^ 2 else (lam - 1) / 4

end

end HardGapBarrier1.SubharmonicDisk
