/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
Ported from `anthropics/formal-math`@6bb031d7ecd6f25331359cd20e5d4333f389da9b (`lattices/proof/QL/Tactic/Kernel/Strict.lean`).
Local modifications: relocated under `FormalMath`; converted Lean `v4.34.1` `module`/`public`/`meta` syntax to non-module Lean `v4.36.0`; added concrete non-vacuity `example` witness.
-/
import Mathlib.Data.Int.Notation
import Mathlib.Data.Nat.Notation

/-! # The order in which the kernel evaluates -/


namespace QL

/-- `f n`, where the kernel evaluates `n` first. -/
abbrev strict {β : Type} (n : ℕ) (f : ℕ → β) : β := n.rec (f 0) fun k _ => f k.succ

@[simp] theorem strict_eq {β : Type} (n : ℕ) (f : ℕ → β) : strict n f = f n := by cases n <;> rfl

/-- `strict` for integers. -/
abbrev strictInt {β : Type} (c : ℤ) (f : ℤ → β) : β :=
  c.casesOn (strict · fun n => f (.ofNat n)) (strict · fun n => f (.negSucc n))

@[simp] theorem strictInt_eq {β : Type} (c : ℤ) (f : ℤ → β) : strictInt c f = f c := by
  cases c <;> simp only [strictInt, strict_eq]

end QL

example : QL.strict 3 (· + 1) = 4 := rfl
