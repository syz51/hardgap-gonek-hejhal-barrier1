/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import HardGapBarrier1.ShellLowerBound.T3D_ShellDischarge
import Mathlib.Tactic

/-!
# Verified Solution — Shard 4: RH-Only Logarithmic Chowla & Möbius Shell Floor (`SolutionShell`)
-/

set_option autoImplicit false

open scoped BigOperators Classical Real
open Complex MeasureTheory Real Set
open HardGapBarrier1.ShellLowerBound

namespace HardGapBarrier1.Paper

theorem thm4_tao15_log_chowla_mu_rh :
    RiemannHypothesis → ∀ {r : ℕ}, 1 ≤ r → ∀ {ε : ℝ}, 0 < ε →
      ∃ ω₀ : ℝ, 4 ≤ ω₀ ∧
        ∀ ω : ℝ, ω₀ ≤ ω →
          ∃ X₀ : ℝ, 16 * ω ≤ X₀ ∧
            ∀ X : ℝ, X₀ ≤ X →
              |logChowlaSum (X / ω) X r / Real.log ω| ≤ ε :=
  fun hRH {_} hr {_} hε => tao15_log_chowla_mu_rh hRH hr hε

theorem thm4_haar_shell_energy_lower_bound_rh :
    RiemannHypothesis → ∀ {c₀ : ℝ}, 1 ≤ c₀ →
      ∃ ω₀ : ℝ, 4 ≤ ω₀ ∧
        ∀ ω : ℝ, ω₀ ≤ ω →
          ∃ X₀ : ℝ, 16 ≤ X₀ ∧
            ∀ X : ℝ, X₀ ≤ X →
              (1 / 9 : ℝ) ≤ haarAvgShellEnergy c₀ X ω :=
  fun hRH {_} hc₀ => haar_shell_energy_lower_bound_rh hRH hc₀

theorem thm4_exists_shell_energy_ge_of_rh :
    RiemannHypothesis → ∀ {c₀ : ℝ}, 1 ≤ c₀ →
      ∃ ω₀ : ℝ, 4 ≤ ω₀ ∧
        ∀ ω : ℝ, ω₀ ≤ ω →
          ∃ X₀ : ℝ, 16 ≤ X₀ ∧
            ∀ X : ℝ, X₀ ≤ X →
              ∃ T₀ ∈ Set.Icc (X / ω) X,
                (1 / 10 : ℝ) ≤ shellEnergySmooth c₀ T₀ ∧
                (1 / 20 : ℝ) ≤ shellEnergyUnweighted c₀ T₀ :=
  fun hRH {_} hc₀ => exists_shell_energy_ge_of_rh hRH hc₀

end HardGapBarrier1.Paper
