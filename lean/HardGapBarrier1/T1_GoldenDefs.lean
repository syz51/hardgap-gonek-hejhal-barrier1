/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import HardGapBarrier1.T1_Defs
import Mathlib.NumberTheory.Real.GoldenRatio

/-!
# Golden-Ratio Weight-Unitarity Core Definitions (`T1_GoldenDefs`)

Proof-free definitions of the unconstrained Carneiro–Chandee minimizer `lambda_star`,
the golden-ratio unitarity threshold `lambda_unit = 2 log φ`, and the critical gap
density `δ_crit = 1 / √5`.
-/

set_option autoImplicit false

namespace HardGapBarrier1

noncomputable section

/-- Unconstrained minimizer `λ_*(δ_gap) = log((1 + δ_gap) / (1 - δ_gap))` of `C2 · δ_gap`. -/
def lambda_star (δ_gap : ℝ) : ℝ :=
  Real.log ((1 + δ_gap) / (1 - δ_gap))

/-- Exact golden-ratio weight-unitarity threshold `lambda_unit = 2 log φ`. -/
def lambda_unit : ℝ :=
  2 * Real.log Real.goldenRatio

/-- Exact critical gap density `δ_crit = 1 / √5` where `λ_*(δ_crit) = 2 log φ`. -/
def δ_crit : ℝ :=
  1 / Real.sqrt 5

end

end HardGapBarrier1
