/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
Ported from `anthropics/formal-math`@6bb031d7ecd6f25331359cd20e5d4333f389da9b (`lattices/proof/QL/Tactic/Num/Real.lean`).
Local modifications: relocated under `FormalMath`; converted Lean `v4.34.1` `module`/`public`/`meta` syntax to non-module Lean `v4.36.0`; added concrete non-vacuity `example` witness.
-/
import Mathlib.Basic.Real.Basic

/-! # Properties of the numbers for which the tactics ask at every call

They are instances in their own right, so that each is found in one step. For products of real numbers `gcongr` tries
the rules with a sign condition first: those without one never apply. -/


namespace QL.Numbers

instance : CharZero ℝ := inferInstance
instance : NeZero (1 : ℝ) := inferInstance
instance : ZeroLEOneClass ℝ := inferInstance
instance : ExistsAddOfLE ℝ := inferInstance
instance : AddLeftMono ℝ := inferInstance
instance : AddRightMono ℝ := inferInstance
instance : AddLeftStrictMono ℝ := inferInstance
instance : AddRightStrictMono ℝ := inferInstance
instance : AddRightReflectLE ℝ := inferInstance
instance : PosMulMono ℝ := inferInstance
instance : MulPosMono ℝ := inferInstance
instance : PosMulStrictMono ℝ := inferInstance
instance : PosMulReflectLT ℝ := inferInstance
instance : MulPosReflectLT ℝ := inferInstance
instance : IsOrderedRing ℝ := inferInstance
instance : IsOrderedRing ℚ := inferInstance
instance : IsOrderedRing ℤ := inferInstance
instance : IsOrderedRing ℕ := inferInstance

variable {a b c d : ℝ}

@[gcongr high + 1] theorem mul_le_mul_left (h : b ≤ c) (ha : 0 ≤ a) : a * b ≤ a * c := mul_le_mul_of_nonneg_left h ha

@[gcongr high + 1] theorem mul_le_mul_right (h : b ≤ c) (ha : 0 ≤ a) : b * a ≤ c * a := mul_le_mul_of_nonneg_right h ha

@[gcongr high] theorem mul_le_mul_both (h₁ : a ≤ b) (h₂ : c ≤ d) (hc : 0 ≤ c) (hb : 0 ≤ b) : a * c ≤ b * d :=
  mul_le_mul h₁ h₂ hc hb

end QL.Numbers

example : (0 : ℝ) ≤ 1 := by norm_num
