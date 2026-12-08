/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
Ported from `anthropics/formal-math`@6bb031d7ecd6f25331359cd20e5d4333f389da9b (`lattices/CryptoDefs/Blocks.lean`, `lattices/proof/Crypto/Util/NatBits.lean`, `lattices/PaperDetails/Common/Logarithm.lean`).
Local modifications: distilled pure `Nat` bit-length (`bitLen`, `nextPow2`, `log2_eq_size_sub_one`) and `ceilLog` definitions without cryptographic machine codecs; converted to non-module Lean `v4.36.0`; added concrete non-vacuity `example` witness.
-/
import Mathlib.Data.Nat.Size
import Mathlib.Data.Nat.Log
import Mathlib.Data.Int.Log

namespace Crypto

/-- Bits to write `a` in binary, at least one: `⌊log₂ a⌋ + 1` (`Nat.size a` for `a > 0`; 1 at 0). -/
def bitLen (a : ℕ) : ℕ := Nat.log2 a + 1

/-- The least power of two above `a`: `2 ^ bitLen a` (2 at 0). -/
abbrev nextPow2 (a : ℕ) : ℕ := 2 ^ bitLen a

theorem log2_eq_size_sub_one (n : ℕ) : n.log2 = n.size - 1 := by
  by_cases h : n = 0
  · subst h; rfl
  · have hpos : 0 < n := Nat.pos_of_ne_zero h
    have h1 : 2 ^ n.log2 ≤ n := Nat.log2_self_le h
    have h2 : n < 2 ^ (n.log2 + 1) := Nat.lt_log2_self
    have hsz : n.size = n.log2 + 1 := by
      apply le_antisymm
      · exact Nat.size_le.2 h2
      · by_contra hlt
        have hle : n.size ≤ n.log2 := Nat.le_of_lt_succ (Nat.lt_of_not_ge hlt)
        have hlt2 : n < 2 ^ n.size := Nat.lt_size_self n
        have hpow : 2 ^ n.size ≤ 2 ^ n.log2 := Nat.pow_le_pow_right (by omega) hle
        omega
    omega

end Crypto

namespace QL

/-- `⌈log₂ t⌉` for `t ≥ 1`, real or rational. -/
def ceilLog {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [FloorRing 𝕜] (t : 𝕜) : ℕ := (Int.clog 2 t).toNat

end QL

example : Crypto.bitLen 5 = 3 := by decide
