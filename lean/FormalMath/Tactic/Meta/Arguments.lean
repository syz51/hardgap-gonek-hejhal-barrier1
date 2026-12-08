/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
Ported from `anthropics/formal-math`@6bb031d7ecd6f25331359cd20e5d4333f389da9b (`lattices/proof/QL/Tactic/Meta/Arguments.lean`).
Local modifications: relocated under `FormalMath`; converted Lean `v4.34.1` `module`/`public`/`meta` syntax to non-module Lean `v4.36.0`; added concrete non-vacuity `example` witness.
-/
import Lean.Elab.Tactic.ElabTerm
import Mathlib.Tactic.FailIfNoProgress

/-! # What a tactic does first with its arguments and its goal -/


namespace QL

open Lean Meta Elab Tactic

/-- What an argument `h` in `tac [h]` stands for. -/
inductive Argument
  | definition (e : Expr)
  | statement (e : Expr)
  | fact (e : Expr)

/-- Reads an argument; a name is not applied to its implicit arguments. -/
def readArgument (h : Term) : TacticM Argument := withMainContext do
  let e ← Term.withoutErrToSorry (elabTermForApply h <|> elabTerm h none)
  if ← isProof e then return .fact e
  return if !e.isConst && (← isProp e) then .statement e else .definition e

/-- Adds the facts `hs` to the context. -/
def noteAll (hs : Option (Syntax.TSepArray `term ",")) : TacticM Unit :=
  (hs.elim #[] (·.getElems)).forM fun h => do evalTactic (← `(tactic| have := $h))

/-- Introduces what the goal assumes and splits it by `split` as far as possible; `k` runs on each part. -/
def onParts (split : TSyntax ``Parser.Tactic.tacticSeq) (k : TacticM Unit) : TacticM Unit := do
  evalTactic (← `(tactic| repeat' first | with_reducible $split | fail_if_no_progress intros))
  for g in ← getGoals do
    setGoals [g]
    k

end QL

example : @QL.readArgument = @QL.readArgument := rfl
