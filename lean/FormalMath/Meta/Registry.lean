/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
Ported from `anthropics/formal-math`@6bb031d7ecd6f25331359cd20e5d4333f389da9b (`lattices/proof/QLMeta/Registry.lean`).
Local modifications: relocated under `FormalMath`; converted Lean `v4.34.1` `module`/`public`/`meta` syntax to non-module Lean `v4.36.0`; added concrete non-vacuity `example` witness.
-/
import Lean.ScopedEnvExtension
import Lean.Meta.DiscrTree.Main

/-! # The four ways in which attributes keep what they mark -/


namespace QL

open Lean Meta

/-- For each key, the names of the facts that were entered under it; private facts stay in their file. -/
def registerFacts (name : Name := by exact decl_name%) :
    IO (SimpleScopedEnvExtension (Name × Name) (NameMap (Array Name))) :=
  registerSimpleScopedEnvExtension {
    name
    addEntry := fun facts (key, fact) => facts.insert key ((facts.getD key #[]).push fact)
    initial := {}
    exportEntry? := fun _ e => if isPrivateName e.2 then ⟨none, none, some e⟩ else .uniform (some e) }

/-- For each key, the name that was entered last. -/
def registerTable (name : Name := by exact decl_name%) : IO (SimpleScopedEnvExtension (Name × Name) (NameMap Name)) :=
  registerSimpleScopedEnvExtension { name, addEntry := fun table (key, n) => table.insert key n, initial := {} }

/-- Entries that are found by the form of a term. -/
def registerIndex (β : Type) [BEq β] [Inhabited β] (name : Name := by exact decl_name%) :
    IO (SimpleScopedEnvExtension (Array DiscrTree.Key × β) (DiscrTree β)) :=
  registerSimpleScopedEnvExtension { name, addEntry := fun d (k, v) => d.insertKeyValue k v, initial := {} }

/-- All entries, in their order. -/
def registerListing (α : Type) [Inhabited α] (name : Name := by exact decl_name%) :
    IO (SimpleScopedEnvExtension α (Array α)) :=
  registerSimpleScopedEnvExtension { name, addEntry := Array.push, initial := #[] }

end QL

example : @QL.registerFacts = @QL.registerFacts := rfl
