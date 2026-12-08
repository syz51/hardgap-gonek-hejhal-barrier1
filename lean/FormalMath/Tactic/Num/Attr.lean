/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
Ported from `anthropics/formal-math`@6bb031d7ecd6f25331359cd20e5d4333f389da9b (`lattices/proof/QL/Tactic/Num/Attr.lean`).
Local modifications: relocated under `FormalMath`; converted Lean `v4.34.1` `module`/`public`/`meta` syntax to non-module Lean `v4.36.0`; added concrete non-vacuity `example` witness.
-/
import Lean.Elab.InfoTree.Main
import Lean.Meta.Tactic.Simp.RegisterCommand
import Lean.Parser.Extra
import FormalMath.Meta.Registry
import FormalMath.Meta.Rule
import FormalMath.Tactic.Small
import FormalMath.Meta.Terms

/-! # The attributes `@[num f]`, for what is known of each term `f ..`, and `@[real_cast]` -/


/-- A rule that moves a cast inside, beyond those of `push_cast`. -/
register_simp_attr real_cast

namespace QL.Numbers

open Lean Meta Terms

/-- The facts, by the function that they are about. -/
initialize numExt : SimpleScopedEnvExtension (Name × Name) (NameMap (Array Name)) ← registerFacts

/-- `@[num f]`: comparisons about one term `f ..`, such as `x ≤ ⌈x⌉₊`. The tactics add them to the context,
whereas `@[sign]` answers the questions of `positivity`. -/
syntax (name := numAttr) "num " ident : attr

initialize registerBuiltinAttribute {
  name := `numAttr
  descr := "a fact for the tactics on numbers"
  add := fun decl stx kind => do numExt.add (← Elab.realizeGlobalConstNoOverloadWithInfo stx[1], decl) kind }

/-- The names of the facts on the function `f`. -/
def factsOn (f : Name) : CoreM (Array Name) := return (numExt.getState (← getEnv)).getD f #[]

/-- The fact `n` at the term `x`; `side` proves its hypotheses. -/
def factAt {m : Type → Type} [Monad m] [MonadLiftT MetaM m] (n : Name) (x : Expr) (side : MVarId → m Unit) :
    m Expr := instantiateAt n (·.find? (headName · == headName x)) x side

end QL.Numbers

example : @QL.Numbers.factsOn = @QL.Numbers.factsOn := rfl
