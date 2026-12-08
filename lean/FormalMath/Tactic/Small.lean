/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
Ported from `anthropics/formal-math`@6bb031d7ecd6f25331359cd20e5d4333f389da9b (`lattices/proof/QL/Tactic/Small.lean`).
Local modifications: relocated under `FormalMath`; converted Lean `v4.34.1` `module`/`public`/`meta` syntax to non-module Lean `v4.36.0`; added concrete non-vacuity `example` witness.
-/
import FormalMath.Meta.Omega
import FormalMath.Meta.Share
import FormalMath.Tactic.Empty
import FormalMath.Tactic.Kernel.ReflectTactic

/-! # Small proof terms

Every file from `Comb` on sees three replacements of standard elaborators. They change how large a proof term is,
which decides the time and the memory of an independent checker, and not what is proved. Each falls back on the standard
behavior. The extra work of the first and the third does not count toward the heartbeats of the proof.

* `omega` runs as usual; the proof of its auxiliary lemma is replaced by an evaluation (`QLMeta/Omega`).
* `ring1`, hence `ring` and `linarith`, first tries an evaluation (`Kernel/Reflect`).
* The outermost `by` of a proof names the repeated subterms of its term (`QLMeta/Share`); `extract` undoes this.

These files also see the simproc of `Empty`, which spares `simp` a search. -/

example (x y : ℤ) : (x + y) ^ 2 = x ^ 2 + 2 * x * y + y ^ 2 := by ring1
