/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import Solution

/-!
# Headline Five-Minute Referee Showcase (`Headline.lean`)

Self-contained showcase of the paper's core original theorems stated directly in standard
Mathlib primitives (`RiemannHypothesis`, `riemannZeta`, `deriv riemannZeta`,
`Real.goldenRatio`, `MeasureTheory.integral`), so an external referee can audit the main
analytic and spectral claims quickly without navigating auxiliary files.

Known prerequisites formalized for completeness (such as Tao's 2016 logarithmic two-point
Chowla cancellation under RH and the ported Montgomery–Vaughan diagonal constant `MVDiag 13`)
and the companion Section 5 Subharmonic-Disk proposition are intentionally excluded from
`Headline.lean` and indexed separately in `lean/INDEX.md`.
-/

set_option autoImplicit false

open scoped BigOperators Classical Real Topology
open Complex MeasureTheory Real Set Filter
open HardGapBarrier1
open HardGapBarrier1.SubHorizonRS2
open HardGapBarrier1.AdjointConservation
open HardGapBarrier1.ShellLowerBound

namespace HardGapBarrier1.Headline

/-- **Headline Corollary 1 (Golden-Ratio Weight-Unitarity Threshold & Global Bound):**
The right derivative `w'_λ(0⁺)` of the Carneiro–Chandee prime-sum weight equals
`log(e^{-λ} / (1 - e^{-λ})²)` for every `λ > 0`, vanishes at `λ_unit = 2 log φ`, and obeys
the global weight-unitarity inequality `exp(A u) w_{A + 2 log φ}(u) ≤ 1` for all `A ≥ 0`
and `u ∈ (0, 1]`. -/
theorem headline_golden_ratio_unitarity :
    (∀ {lam : ℝ}, 0 < lam →
      Tendsto (fun u : ℝ => (w_lambda lam u - 1) / u) (𝓝[>] (0 : ℝ))
        (𝓝 (Real.log (Real.exp (-lam) / (1 - Real.exp (-lam)) ^ 2)))) ∧
    Tendsto (fun u : ℝ => (w_lambda (2 * Real.log Real.goldenRatio) u - 1) / u)
      (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
    (∀ A u : ℝ, 0 ≤ A → 0 < u → u ≤ 1 →
      Real.exp (A * u) * w_lambda (A + 2 * Real.log Real.goldenRatio) u ≤ 1) :=
  HardGapBarrier1.Paper.thm3_golden_ratio_weight_unitarity

/-- **Headline Corollary 2 (Hard-Gap Continuous & Discrete Gonek–Hejhal Negative-Moment Upper Bounds):**
Under `RiemannHypothesis` and fixed `δ_gap ∈ (0, 1/2]` simple-zero Hard-Gap, for all `k > 0`:
`(1 / T₀) ∫_{T₀}^{2 T₀} ‖ζ(1/2 + α + i t)‖^{-2k} dt ≪ min(log T₀, 1/α)^{k²}` and
`∑_{T₀ < γ ≤ 2 T₀} ‖ζ'(ρ)‖^{-2k} ≪ T₀ (log T₀)^{(k - 1)²}` (the `[1, 2]`-uniform clause of
Theorem 1.8(2) is additionally comparator-checked in `StatementGonekDisk.lean`). -/
theorem headline_hardgap_gonek_hejhal :
    (∀ δ_gap : ℝ, 0 < δ_gap → δ_gap ≤ 1 / 2 →
      ∀ k c : ℝ, 0 < k → 0 < c →
        ∃ C_k : ℝ, 0 < C_k ∧
          ∀ T₀ α : ℝ, Real.exp (Real.exp 2) + 1 ≤ T₀ →
            RiemannHypothesis → HardGap δ_gap T₀ →
            c / Real.log T₀ ≤ α → α ≤ 1 / 2 →
            (1 / T₀) * ∫ t in T₀..(2 * T₀),
              ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-(2 * k)) ≤
              C_k * (min (Real.log T₀) (1 / α)) ^ (k ^ 2)) ∧
    (∃ T_J : ℝ, Real.exp (Real.exp 2) < T_J ∧
      ∀ δ_gap : ℝ, 0 < δ_gap → δ_gap ≤ 1 / 2 →
        ∀ k : ℝ, 0 < k →
          ∃ C_k : ℝ, 0 < C_k ∧
            ∀ T₀ : ℝ, T_J ≤ T₀ →
              RiemannHypothesis → HardGap δ_gap T₀ →
              ∑ᶠ ρ ∈ Zeta23.zerosIn T₀ (2 * T₀), ‖deriv riemannZeta ρ‖ ^ (-(2 * k)) ≤
                C_k * T₀ * (Real.log T₀) ^ ((k - 1) ^ 2)) :=
  ⟨HardGapBarrier1.Paper.thm3_hardgap_I_neg_bound.1,
   HardGapBarrier1.Paper.thm3_hardgap_J_neg_bound⟩

/-- **Headline Corollary 3 (Universal Adjoint `L¹` Lower Bound & Haar Möbius Shell Floor):**
Bundles the universal adjoint-conservation `L¹([0, 1])` lower bound for every uncorrelated
block-phase model (`M ≥ M0_margin m.v_max`) and the zero-exceptional-set Haar-averaged
and pointwise Möbius shell energy floor (Theorem 1.9) under `RiemannHypothesis`. -/
theorem headline_adjoint_and_haar_shell_floor (hRH : RiemannHypothesis) :
    (∀ (m : UncorrelatedBlockPhaseModel) (F_Y : ℝ → ℝ → ℝ → ℝ),
      BlockPhaseFormFactor m F_Y →
      ∀ M T₀ : ℝ, M0_margin m.v_max ≤ M →
        (1 / 750 : ℝ) * m.v1 / M ≤ ∫ α in (0 : ℝ)..1, |F_Y M T₀ α - α|) ∧
    (∀ {c₀ : ℝ}, 1 ≤ c₀ →
      ∃ ω₀ : ℝ, 4 ≤ ω₀ ∧
        ∀ ω : ℝ, ω₀ ≤ ω →
          ∃ X₀ : ℝ, 16 ≤ X₀ ∧
            ∀ X : ℝ, X₀ ≤ X →
              (1 / 9 : ℝ) ≤ haarAvgShellEnergy c₀ X ω ∧
              ∃ T₀ ∈ Set.Icc (X / ω) X,
                (1 / 10 : ℝ) ≤ shellEnergySmooth c₀ T₀ ∧
                (1 / 20 : ℝ) ≤ shellEnergyUnweighted c₀ T₀) :=
  ⟨HardGapBarrier1.Paper.thm2_adjoint_l1_lower_above_M0,
   fun {_} hc₀ => HardGapBarrier1.Paper.thm4_haar_shell_energy_lower_bound_rh hRH hc₀⟩

/-- **Headline Corollary 4 (Quantitative Sub-Horizon `L¹` Ceiling & Conditional Spectral-Realization Obstruction):**
Bundles the quantitative RH-only sub-horizon `L¹([0, 1])` pair-correlation bound (`C = 16.5`)
and the conditional spectral-realization obstruction (Theorem 1.10) ruling out realizations
obeying Definition 1.4 (`UncorrelatedBlockPhaseRealizationWith`) for arbitrary bridge constants
`C_br > 0` and `C_err : ℝ` across all `M ≥ M0_margin m.v_max`. -/
theorem headline_barrier1_hardgap_closure
    (hRH : RiemannHypothesis)
    (m : UncorrelatedBlockPhaseModel)
    {δ_gap β c₀ C_br C_err : ℝ}
    (hδ0 : 0 < δ_gap) (hδ_half : δ_gap ≤ 1 / 2)
    (hβ0 : 0 < β) (hc₀ : 1 ≤ c₀) (hCbr : 0 < C_br) :
    (∃ T_RS2 : ℝ, Real.exp (Real.exp 1) < T_RS2 ∧
      (RiemannHypothesis → ∀ M T₀ : ℝ, 1 ≤ M → T_RS2 ≤ T₀ →
        (∫ α in (0 : ℝ)..1, |F_Y_dyad M T₀ α - α|) ≤ (16.5 : ℝ) / Real.log T₀)) ∧
    (∃ ω₀ : ℝ, 4 ≤ ω₀ ∧
      ∀ ω : ℝ, ω₀ ≤ ω →
        ∃ X_eff : ℝ, 16 ≤ X_eff ∧
          ∀ X : ℝ, X_eff ≤ X →
            ∀ M : ℝ, M0_margin m.v_max ≤ M →
              (∀ T₀ ∈ Set.Icc (X / ω) X, HardGap δ_gap T₀) →
              (∀ T₀ ∈ Set.Icc (X / ω) X,
                UncorrelatedBlockPhaseRealizationWith m δ_gap β c₀ C_br C_err M T₀) →
              False) :=
  ⟨HardGapBarrier1.Paper.thm1_rh_subhorizon_rs2_l1,
   HardGapBarrier1.Paper.thm4_barrier1_hardgap_contradiction_all_M_with
     hRH m hδ0 hδ_half hβ0 hc₀ hCbr⟩

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete instantiation of the headline showcase at `A = 0, u = 1/2`, `δ_gap = 1/2`,
`β = 1/50`, `c₀ = 1`, `C_br = 16`, `C_err = 1` (retaining every conclusion without discarding). -/
example (hRH : RiemannHypothesis) (m : UncorrelatedBlockPhaseModel) :
    (Real.exp (0 * (1 / 2)) * w_lambda (0 + 2 * Real.log Real.goldenRatio) (1 / 2) ≤ 1) ∧
    (∃ ω₀ : ℝ, 4 ≤ ω₀ ∧
      ∀ ω : ℝ, ω₀ ≤ ω →
        ∃ X₀ : ℝ, 16 ≤ X₀ ∧
          ∀ X : ℝ, X₀ ≤ X →
            (1 / 9 : ℝ) ≤ haarAvgShellEnergy 1 X ω ∧
            ∃ T₀ ∈ Set.Icc (X / ω) X,
              (1 / 10 : ℝ) ≤ shellEnergySmooth 1 T₀ ∧
              (1 / 20 : ℝ) ≤ shellEnergyUnweighted 1 T₀) ∧
    (∃ ω₀ : ℝ, 4 ≤ ω₀ ∧
      ∀ ω : ℝ, ω₀ ≤ ω →
        ∃ X_eff : ℝ, 16 ≤ X_eff ∧
          ∀ X : ℝ, X_eff ≤ X →
            ∀ M : ℝ, M0_margin m.v_max ≤ M →
              (∀ T₀ ∈ Set.Icc (X / ω) X, HardGap (1 / 2) T₀) →
              (∀ T₀ ∈ Set.Icc (X / ω) X,
                UncorrelatedBlockPhaseRealizationWith m (1 / 2) (1 / 50) 1 16 1 M T₀) →
              False) :=
  ⟨headline_golden_ratio_unitarity.2.2 0 (1 / 2) le_rfl (by norm_num) (by norm_num),
   (headline_adjoint_and_haar_shell_floor hRH).2 le_rfl,
   (headline_barrier1_hardgap_closure hRH m (by norm_num) le_rfl (by norm_num) le_rfl
     (by norm_num)).2⟩

end HardGapBarrier1.Headline
