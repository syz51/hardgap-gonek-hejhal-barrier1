/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import HardGapBarrier1.ShellLowerBound.T3D_ShellDischarge
import Mathlib.Tactic

/-!
# Verified Solution — Shard 4: Haar-Averaged Möbius Shell Energy Floor (`SolutionShell`)
-/

set_option autoImplicit false

open scoped BigOperators Classical Real
open Complex MeasureTheory Real Set
open HardGapBarrier1.ShellLowerBound

namespace HardGapBarrier1.Paper

theorem thm4_haar_shell_energy_lower_bound_rh :
    RiemannHypothesis → ∀ {c₀ : ℝ}, 1 ≤ c₀ →
      ∃ ω₀ : ℝ, 4 ≤ ω₀ ∧
        ∀ ω : ℝ, ω₀ ≤ ω →
          ∃ X₀ : ℝ, 16 ≤ X₀ ∧
            ∀ X : ℝ, X₀ ≤ X →
              (1 / 9 : ℝ) ≤ haarAvgShellEnergy c₀ X ω ∧
              ∃ T₀ ∈ Set.Icc (X / ω) X,
                (1 / 10 : ℝ) ≤ shellEnergySmooth c₀ T₀ ∧
                (1 / 20 : ℝ) ≤ shellEnergyUnweighted c₀ T₀ := by
  intro hRH _ hc₀
  obtain ⟨ω₁, hω₁, h₁⟩ := haar_shell_energy_lower_bound_rh hRH hc₀
  obtain ⟨ω₂, _, h₂⟩ := exists_shell_energy_ge_of_rh hRH hc₀
  refine ⟨max ω₁ ω₂, le_trans hω₁ (le_max_left _ _), fun ω hω => ?_⟩
  obtain ⟨X₁, hX₁, hX₁_ok⟩ := h₁ ω ((le_max_left _ _).trans hω)
  obtain ⟨X₂, _, hX₂_ok⟩ := h₂ ω ((le_max_right _ _).trans hω)
  exact ⟨max X₁ X₂, le_trans hX₁ (le_max_left _ _), fun X hX =>
    ⟨hX₁_ok X ((le_max_left _ _).trans hX), hX₂_ok X ((le_max_right _ _).trans hX)⟩⟩

end HardGapBarrier1.Paper
