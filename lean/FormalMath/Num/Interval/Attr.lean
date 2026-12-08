/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
Ported from `anthropics/formal-math`@6bb031d7ecd6f25331359cd20e5d4333f389da9b (`lattices/proof/QL/Num/Interval/Attr.lean`).
Local modifications: relocated under `FormalMath`; converted Lean `v4.34.1` `module`/`public`/`meta` syntax to non-module Lean `v4.36.0`; added concrete non-vacuity `example` witness.
-/
import FormalMath.Meta.Registry
import FormalMath.Meta.Terms

/-! # The attribute `@[enclosure]`, for the rules of the tactic `interval` -/


namespace QL.Interval

open Lean Meta Terms

/-- The rules, by the function whose values they enclose. -/
initialize enclosureExt : SimpleScopedEnvExtension (Name × Name) (NameMap (Array Name)) ← registerFacts

initialize registerBuiltinAttribute {
  name := `enclosure
  descr := "a rule x ∈ a → f x ∈ g a for balls a"
  add := fun decl _ kind => do enclosureExt.add (headName (← getConstInfo decl).type.getForallBody.appArg!, decl) kind }

end QL.Interval

example : QL.Interval.enclosureExt = QL.Interval.enclosureExt := rfl
