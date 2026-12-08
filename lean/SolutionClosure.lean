/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import HardGapBarrier1.S4_ObservableBridge
import Mathlib.Tactic

/-!
# Verified Solution — Shard 5: Unified Gap-Free Barrier-1 Closure (`SolutionClosure`)
-/

set_option autoImplicit false

open scoped BigOperators Classical Real
open Complex MeasureTheory Real Set
open HardGapBarrier1.AdjointConservation

namespace HardGapBarrier1.Paper

theorem thm4_rh_forces_min_block_length_M (m : UncorrelatedBlockPhaseModel) :
    ∃ T_min : ℝ, Real.exp (Real.exp 1) < T_min ∧
      (RiemannHypothesis → ∀ M T₀ : ℝ, M0_margin m.v_max ≤ M → T_min ≤ T₀ →
        PairCorrelationRealization m M T₀ →
        c_eff_of_model m * m.v1 * Real.log T₀ ≤ M) :=
  rh_forces_min_block_length_M m

theorem thm4_barrier1_hardgap_contradiction_all_M_with
    (hRH : RiemannHypothesis)
    (m : UncorrelatedBlockPhaseModel)
    {δ_gap β c₀ C_br C_err : ℝ}
    (hδ0 : 0 < δ_gap) (hδ_half : δ_gap ≤ 1 / 2)
    (hβ0 : 0 < β) (hc₀ : 1 ≤ c₀) (hCbr : 0 < C_br) :
    ∃ ω₀ : ℝ, 4 ≤ ω₀ ∧
      ∀ ω : ℝ, ω₀ ≤ ω →
        ∃ X_eff : ℝ, 16 ≤ X_eff ∧
          ∀ X : ℝ, X_eff ≤ X →
            ∀ M : ℝ, M0_margin m.v_max ≤ M →
              (∀ T₀ ∈ Set.Icc (X / ω) X, HardGap δ_gap T₀) →
              (∀ T₀ ∈ Set.Icc (X / ω) X,
                UncorrelatedBlockPhaseRealizationWith m δ_gap β c₀ C_br C_err M T₀) →
              False :=
  barrier1_hardgap_contradiction_all_M_with hRH m hδ0 hδ_half hβ0 hc₀ hCbr

theorem thm4_barrier1_hardgap_contradiction_all_M
    (hRH : RiemannHypothesis)
    (m : UncorrelatedBlockPhaseModel)
    {δ_gap β c₀ : ℝ}
    (hδ0 : 0 < δ_gap) (hδ_half : δ_gap ≤ 1 / 2)
    (hβ0 : 0 < β) (hc₀ : 1 ≤ c₀) :
    ∃ ω₀ : ℝ, 4 ≤ ω₀ ∧
      ∃ X_eff : ℝ, 16 ≤ X_eff ∧
        ∀ X : ℝ, X_eff ≤ X →
          ∀ M : ℝ, M0_margin m.v_max ≤ M →
            (∀ T₀ ∈ Set.Icc (X / ω₀) X, HardGap δ_gap T₀) →
            (∀ T₀ ∈ Set.Icc (X / ω₀) X,
              UncorrelatedBlockPhaseRealization m δ_gap β c₀ M T₀) →
            False :=
  barrier1_hardgap_contradiction_all_M hRH m hδ0 hδ_half hβ0 hc₀

end HardGapBarrier1.Paper
