/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import HardGapBarrier1.HadamardBFH.T2A_GoldenCompact
import HardGapBarrier1.HarperComb.T3B_HarperDecomp
import HardGapBarrier1.S4_UniformHarperDisk
import Mathlib.Tactic

/-!
# Verified Solution — Shard 3: Golden-Ratio Unitarity, Gonek–Hejhal Moments & Subharmonic Disk (`SolutionGonekDisk`)
-/

set_option autoImplicit false

open scoped BigOperators Classical Real Topology
open Complex MeasureTheory Real Set Filter
open HardGapBarrier1.HadamardBFH
open HardGapBarrier1.HarperComb
open HardGapBarrier1.SubharmonicDisk

namespace HardGapBarrier1.Paper

theorem thm3_golden_ratio_weight_unitarity :
    (∀ {lam : ℝ}, 0 < lam →
      Tendsto (fun u : ℝ => (w_lambda lam u - 1) / u) (𝓝[>] (0 : ℝ))
        (𝓝 (Real.log (Real.exp (-lam) / (1 - Real.exp (-lam)) ^ 2)))) ∧
    Tendsto (fun u : ℝ => (w_lambda lambda_unit u - 1) / u) (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
    (∀ A u : ℝ, 0 ≤ A → 0 < u → u ≤ 1 →
      Real.exp (A * u) * w_lambda (A + lambda_unit) u ≤ 1) :=
  ⟨fun {_} hlam => tendsto_w_lambda_slope_zero hlam,
   tendsto_w_lambda_slope_zero_golden,
   global_weight_unitarity_golden_all_A⟩

theorem thm3_hardgap_I_neg_bound :
    (∀ δ_gap : ℝ, 0 < δ_gap → δ_gap ≤ 1 / 2 →
      ∀ k c : ℝ, 0 < k → 0 < c →
        ∃ C_k : ℝ, 0 < C_k ∧
          ∀ T₀ α : ℝ, Real.exp (Real.exp 2) + 1 ≤ T₀ →
            RiemannHypothesis → HardGap δ_gap T₀ →
            c / Real.log T₀ ≤ α → α ≤ 1 / 2 →
            I_neg k α T₀ ≤ C_k * (min (Real.log T₀) (1 / α)) ^ (k ^ 2)) ∧
    (∀ δ_gap c : ℝ, 0 < δ_gap → δ_gap ≤ 1 / 2 → 0 < c →
      ∃ C_unif : ℝ, 0 < C_unif ∧
        ∀ k ∈ Set.Icc (1 : ℝ) 2, ∀ T₀ α : ℝ, Real.exp (Real.exp 2) + 1 ≤ T₀ →
          RiemannHypothesis → HardGap δ_gap T₀ →
          c / Real.log T₀ ≤ α → α ≤ 1 / 2 →
          I_neg k α T₀ ≤ C_unif * (min (Real.log T₀) (1 / α)) ^ (k ^ 2)) :=
  ⟨fun _ hδ0 hδ_half k c hk hc => hardgap_harper_I_neg_bound hδ0 hδ_half k c hk hc,
   fun _ _ hδ0 hδ_half hc => hardgap_harper_I_neg_bound_uniform_Icc_one_two hδ0 hδ_half hc⟩

theorem thm3_hardgap_J_neg_bound :
    ∃ T_J : ℝ, Real.exp (Real.exp 2) < T_J ∧
      ∀ δ_gap : ℝ, 0 < δ_gap → δ_gap ≤ 1 / 2 →
        ∀ k : ℝ, 0 < k →
          ∃ C_k : ℝ, 0 < C_k ∧
            ∀ T₀ : ℝ, T_J ≤ T₀ →
              RiemannHypothesis → HardGap δ_gap T₀ →
              J_neg k T₀ ≤ C_k * T₀ * (Real.log T₀) ^ ((k - 1) ^ 2) :=
  ⟨harperT0Min, harperT0Min_gt_ee2, fun _ hδ0 hδ_half k hk => hardgap_harper_J_neg_bound hδ0 hδ_half k hk⟩

theorem prop_subharmonic_disk_adversarial_cap :
    (∀ {δ_gap : ℝ}, 0 < δ_gap → δ_gap ≤ 1 / 2 →
      ∃ C_disk T_disk : ℝ, 0 < C_disk ∧ Real.exp (Real.exp 1) < T_disk ∧
        ∀ T₀ Δ_M α : ℝ, T_disk ≤ T₀ → RiemannHypothesis → HardGap δ_gap T₀ →
          0 < Δ_M → 1 / Real.log T₀ ≤ α → α ≤ 1 / 2 →
          ∀ B : Finset ℝ,
            (∀ t ∈ B, t ∈ E_gap δ_gap T₀) →
            (∀ t₁ ∈ B, ∀ t₂ ∈ B, t₁ ≠ t₂ → Δ_M ≤ |t₁ - t₂|) →
            (1 / T₀) * (∑ t ∈ B,
              ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-2 : ℝ)) ≤
              C_disk * max (1 / α ^ 2) (2 / (α * Δ_M))) ∧
    (∀ {δ_gap ε : ℝ}, 0 < δ_gap → δ_gap ≤ 1 / 2 → 0 < ε →
      ∃ T_ε : ℝ, Real.exp (Real.exp (Real.exp 1)) < T_ε ∧
        ∀ {T₀ M : ℝ}, T_ε ≤ T₀ → RiemannHypothesis → HardGap δ_gap T₀ →
          Real.log T₀ * Real.exp (4 * Real.sqrt (Real.log (Real.log T₀) * Real.log (Real.log (Real.log T₀)))) ≤ M →
          ∀ B : Finset ℝ,
            (∀ t ∈ B, t ∈ E_gap δ_gap T₀) →
            (∀ t₁ ∈ B, ∀ t₂ ∈ B, t₁ ≠ t₂ → M / Real.log T₀ ≤ |t₁ - t₂|) →
            bdyEnergy B T₀ < ε) :=
  ⟨fun hδ0 hδ_half => subharmonic_disk_adversarial_bound_uncond hδ0 hδ_half,
   fun hδ0 hδ_half hε => subharmonic_disk_loss2_cap_uniform hδ0 hδ_half hε⟩

end HardGapBarrier1.Paper
