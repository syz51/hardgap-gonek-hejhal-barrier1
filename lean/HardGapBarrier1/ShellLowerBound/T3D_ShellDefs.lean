/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-!
# Möbius Shell Energy & Logarithmic Two-Point Chowla Definitions (`T3D_ShellDefs`)

Proof-free definitions of the Fejér window `fejerWindow`, the dyadic Möbius shell Dirichlet
polynomial `shellPoly`, the smooth and unweighted shell energies `shellEnergySmooth` and
`shellEnergyUnweighted`, the Haar-averaged energy `haarAvgShellEnergy`, and the logarithmic
two-point Chowla sum `logChowlaSum`.
-/

set_option autoImplicit false

open scoped BigOperators
open Complex MeasureTheory Set Finset

namespace HardGapBarrier1.ShellLowerBound

noncomputable section

/-- Elementary nonnegative Fejér / triangle window on `[0, 1]` with unit integral and maximum `2`. -/
def fejerWindow (y : ℝ) : ℝ :=
  max 0 (2 - 4 * |y - 1 / 2|)

/-- The dyadic shell Möbius Dirichlet polynomial
`Σ_shell(X₁, X₂, t) = ∑_{X₁ < n ≤ X₂} μ(n) n^{-1/2 - i t}`. -/
def shellPoly (X₁ X₂ t : ℝ) : ℂ :=
  ∑ n ∈ Finset.Ioc ⌊X₁⌋₊ ⌊X₂⌋₊,
    (ArithmeticFunction.moebius n : ℂ) * (((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
      (n : ℂ) ^ (-(Complex.I * (t : ℂ)))

/-- Fejér-windowed shell energy at scale `T₀` with shell parameter `c₀`. -/
def shellEnergySmooth (c₀ T₀ : ℝ) : ℝ :=
  ∫ t in T₀..(2 * T₀),
    (1 / T₀) * fejerWindow ((t - T₀) / T₀) *
      ‖shellPoly (c₀ * T₀ / (2 * Real.pi)) (2 * (c₀ * T₀ / (2 * Real.pi))) t‖ ^ 2

/-- Unweighted dyadic shell energy `(1 / T₀) ∫_{T₀}^{2 T₀} ‖Σ_shell‖² dt`. -/
def shellEnergyUnweighted (c₀ T₀ : ℝ) : ℝ :=
  (1 / T₀) * ∫ t in T₀..(2 * T₀),
    ‖shellPoly (c₀ * T₀ / (2 * Real.pi)) (2 * (c₀ * T₀ / (2 * Real.pi))) t‖ ^ 2

/-- Haar-averaged smooth shell energy over `T₀ ∈ [X / ω, X]`. -/
def haarAvgShellEnergy (c₀ X ω : ℝ) : ℝ :=
  (1 / Real.log ω) * ∫ T₀ in (X / ω)..X, shellEnergySmooth c₀ T₀ / T₀

/-- Logarithmic two-point Chowla sum `∑_{N₁ < n ≤ N₂} μ(n) μ(n + r) / n`. -/
def logChowlaSum (N₁ N₂ : ℝ) (r : ℕ) : ℝ :=
  ∑ n ∈ Finset.Ioc ⌊N₁⌋₊ ⌊N₂⌋₊,
    ((ArithmeticFunction.moebius n : ℝ) * (ArithmeticFunction.moebius (n + r) : ℝ)) / (n : ℝ)

end

end HardGapBarrier1.ShellLowerBound
