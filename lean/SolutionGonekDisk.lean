/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import HardGapBarrier1.T1_GoldenUnitarity
import HardGapBarrier1.T1_CertsAndSeam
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

theorem thm3_w_deriv_zero_golden :
    (∀ {lam : ℝ}, 0 < lam →
      Tendsto (fun u : ℝ => (w_lambda lam u - 1) / u) (𝓝[>] (0 : ℝ))
        (𝓝 (Real.log (Real.exp (-lam) / (1 - Real.exp (-lam)) ^ 2)))) ∧
    Tendsto (fun u : ℝ => (w_lambda lambda_unit u - 1) / u) (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
    Real.log (Real.exp (-lambda_unit) / (1 - Real.exp (-lambda_unit)) ^ 2) = 0 :=
  ⟨fun {_} hlam => tendsto_w_lambda_slope_zero hlam,
   tendsto_w_lambda_slope_zero_golden,
   w_deriv_zero_at_lambda_unit⟩

theorem thm3_lambda_star_eq_golden_iff :
    ∀ {δ_gap : ℝ}, 0 < δ_gap → δ_gap < 1 →
      (lambda_star δ_gap = lambda_unit ↔ δ_gap = δ_crit) :=
  fun h0 h1 => lambda_star_eq_lambda_unit_iff_delta_crit h0 h1

theorem thm3_C2_golden_closed_form :
    ∀ {δ_gap : ℝ}, 0 < δ_gap →
      C2 lambda_unit δ_gap = Real.log Real.goldenRatio / δ_gap :=
  fun hδ => C2_at_lambda_unit hδ

theorem thm3_C2_log3_half_lt_one :
    C2 (Real.log 3) (1 / 2) < 1 :=
  C2_log3_half_lt_one

theorem thm3_global_weight_unitarity_golden :
    ∀ A u : ℝ, 0 ≤ A → 0 < u → u ≤ 1 →
      Real.exp (A * u) * w_lambda (A + lambda_unit) u ≤ 1 :=
  global_weight_unitarity_golden_all_A

theorem thm3_global_weight_unitarity_log3 :
    ∀ {A u : ℝ}, 0 ≤ A → 0 < u → u ≤ 1 →
      Real.exp (A * u) * w_lambda (A + Real.log 3) u ≤ 1 :=
  fun hA hu0 hu1 => global_weight_unitarity_log3 hA hu0 hu1

theorem thm3_hardgap_I_neg_bound :
    ∀ δ_gap : ℝ, 0 < δ_gap → δ_gap ≤ 1 / 2 →
      ∀ k c : ℝ, 0 < k → 0 < c →
        ∃ C_k : ℝ, 0 < C_k ∧
          ∀ T₀ α : ℝ, Real.exp (Real.exp 2) + 1 ≤ T₀ →
            RiemannHypothesis → HardGap δ_gap T₀ →
            c / Real.log T₀ ≤ α → α ≤ 1 / 2 →
            I_neg k α T₀ ≤ C_k * (min (Real.log T₀) (1 / α)) ^ (k ^ 2) :=
  fun _ hδ0 hδ_half k c hk hc => hardgap_harper_I_neg_bound hδ0 hδ_half k c hk hc

theorem thm3_hardgap_I_neg_bound_uniform :
    ∀ δ_gap c : ℝ, 0 < δ_gap → δ_gap ≤ 1 / 2 → 0 < c →
      ∃ C_unif : ℝ, 0 < C_unif ∧
        ∀ k ∈ Set.Icc (1 : ℝ) 2, ∀ T₀ α : ℝ, Real.exp (Real.exp 2) + 1 ≤ T₀ →
          RiemannHypothesis → HardGap δ_gap T₀ →
          c / Real.log T₀ ≤ α → α ≤ 1 / 2 →
          I_neg k α T₀ ≤ C_unif * (min (Real.log T₀) (1 / α)) ^ (k ^ 2) :=
  fun _ _ hδ0 hδ_half hc => hardgap_harper_I_neg_bound_uniform_Icc_one_two hδ0 hδ_half hc

theorem thm3_hardgap_J_neg_bound :
    ∃ T_J : ℝ, Real.exp (Real.exp 2) < T_J ∧
      ∀ δ_gap : ℝ, 0 < δ_gap → δ_gap ≤ 1 / 2 →
        ∀ k : ℝ, 0 < k →
          ∃ C_k : ℝ, 0 < C_k ∧
            ∀ T₀ : ℝ, T_J ≤ T₀ →
              RiemannHypothesis → HardGap δ_gap T₀ →
              J_neg k T₀ ≤ C_k * T₀ * (Real.log T₀) ^ ((k - 1) ^ 2) :=
  ⟨harperT0Min, harperT0Min_gt_ee2, fun _ hδ0 hδ_half k hk => hardgap_harper_J_neg_bound hδ0 hδ_half k hk⟩

theorem thm4_subharmonic_disk_adversarial_bound :
    ∀ {δ_gap : ℝ}, 0 < δ_gap → δ_gap ≤ 1 / 2 →
      ∃ C_disk T_disk : ℝ, 0 < C_disk ∧ Real.exp (Real.exp 1) < T_disk ∧
        ∀ T₀ Δ_M α : ℝ, T_disk ≤ T₀ → RiemannHypothesis → HardGap δ_gap T₀ →
          0 < Δ_M → 1 / Real.log T₀ ≤ α → α ≤ 1 / 2 →
          ∀ B : Finset ℝ,
            (∀ t ∈ B, t ∈ E_gap δ_gap T₀) →
            (∀ t₁ ∈ B, ∀ t₂ ∈ B, t₁ ≠ t₂ → Δ_M ≤ |t₁ - t₂|) →
            (1 / T₀) * (∑ t ∈ B,
              ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-2 : ℝ)) ≤
              C_disk * max (1 / α ^ 2) (2 / (α * Δ_M)) :=
  fun hδ0 hδ_half => subharmonic_disk_adversarial_bound_uncond hδ0 hδ_half

theorem thm4_subharmonic_disk_bdy_cap_fixed_lambda :
    ∀ {δ_gap lam ε : ℝ}, 0 < δ_gap → δ_gap ≤ 1 / 2 → 0 < lam → 0 < ε →
      ∃ T_ε : ℝ, Real.exp (Real.exp 1) < T_ε ∧
        ∀ {T₀ : ℝ}, T_ε ≤ T₀ → RiemannHypothesis → HardGap δ_gap T₀ →
          ∀ B : Finset ℝ,
            (∀ t ∈ B, t ∈ E_gap δ_gap T₀) →
            (∀ t₁ ∈ B, ∀ t₂ ∈ B, t₁ ≠ t₂ → (Real.log T₀) ^ lam ≤ |t₁ - t₂|) →
            bdyEnergy B T₀ < ε :=
  fun hδ0 hδ_half hlam hε => subharmonic_disk_loss2_cap_fixed_lambda hδ0 hδ_half hlam hε

theorem thm4_subharmonic_disk_bdy_cap_uniform :
    ∀ {δ_gap ε : ℝ}, 0 < δ_gap → δ_gap ≤ 1 / 2 → 0 < ε →
      ∃ T_ε : ℝ, Real.exp (Real.exp (Real.exp 1)) < T_ε ∧
        ∀ {T₀ M : ℝ}, T_ε ≤ T₀ → RiemannHypothesis → HardGap δ_gap T₀ →
          Real.log T₀ * Real.exp (4 * Real.sqrt (Real.log (Real.log T₀) * Real.log (Real.log (Real.log T₀)))) ≤ M →
          ∀ B : Finset ℝ,
            (∀ t ∈ B, t ∈ E_gap δ_gap T₀) →
            (∀ t₁ ∈ B, ∀ t₂ ∈ B, t₁ ≠ t₂ → M / Real.log T₀ ≤ |t₁ - t₂|) →
            bdyEnergy B T₀ < ε :=
  fun hδ0 hδ_half hε => subharmonic_disk_loss2_cap_uniform hδ0 hδ_half hε

theorem thm4_subharmonic_disk_lam1_lp :
    (∀ {z th : ℚ}, SubharmonicDiskLam1Feasible z th → z ≤ -(35 / 408 : ℚ) ∧ z < 0) ∧
    SubharmonicDiskLam1Feasible (-(35 / 408 : ℚ)) 1 :=
  ⟨fun h => subharmonic_disk_lam1_lp_upper h, subharmonic_disk_lam1_lp_attained⟩

theorem thm4_subharmonic_disk_holder_exponents :
    (∀ {lam θ : ℝ}, 0 < lam → lam ≤ 3 → θ ≤ 1 →
      -(lam / 2) * (1 - 1 / diskHolderP lam) +
        θ * ((diskHolderP lam - 1) ^ 2 / (2 * diskHolderP lam)) ≤
        -(1 / 2 : ℝ) * (Real.sqrt (1 + lam) - 1) ^ 2 ∧
      -(1 / 2 : ℝ) * (Real.sqrt (1 + lam) - 1) ^ 2 < 0) ∧
    (∀ {lam θ : ℝ}, 3 < lam → θ ≤ 1 →
      -(lam / 2) * (1 - 1 / diskHolderP lam) +
        θ * ((diskHolderP lam - 1) ^ 2 / (2 * diskHolderP lam)) ≤ -((lam - 1) / 4) ∧
      -((lam - 1) / 4) < 0) :=
  ⟨fun h0 h3 hθ => subharmonic_disk_holder_le_three h0 h3 hθ,
   fun h3 hθ => subharmonic_disk_holder_gt_three h3 hθ⟩

end HardGapBarrier1.Paper
