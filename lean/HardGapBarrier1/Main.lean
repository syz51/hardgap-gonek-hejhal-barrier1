/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import HardGapBarrier1.T1_Defs
import HardGapBarrier1.T1_GoldenUnitarity
import HardGapBarrier1.T1_EulerLattice
import HardGapBarrier1.T1_CertsAndSeam
import HardGapBarrier1.HadamardBFH.T2A_GoldenCompact
import HardGapBarrier1.HadamardBFH.T2A_BFHLemma21
import HardGapBarrier1.SubHorizonRS2.T2B_RS2L1
import HardGapBarrier1.AdjointConservation.T2C_AdjointDischarge
import HardGapBarrier1.LandauGonek.T3A_GonekFormula
import HardGapBarrier1.LandauGonek.T3A_BFMShiftedMoment
import HardGapBarrier1.HarperComb.T3B_HarperCombDischarge
import HardGapBarrier1.SubharmonicDisk.T3C_Loss2Cap
import HardGapBarrier1.ShellLowerBound.T3D_ShellDischarge
import HardGapBarrier1.S4_UniformHarperDisk
import HardGapBarrier1.S4_ObservableBridge

/-!
# Barrier 1 Hard-Gap Closure — 100%-Mathlib-Only Master Assembly (`Main`)

Zero-Bucket-B (`open gap = 0`) end-to-end barrel uniting all foundational, master (`2A`/`2B`/`2C`),
master (`3A`/`3B`/`3C`/`3D`), and master (`S4_UniformHarperDisk`, `S4_ObservableBridge`) tracks
with:
- ZERO temporary or unproven external external-hypothesis `structure`s anywhere in `HardGapBarrier1/`,
- ZERO `sorry`, ZERO custom axioms (`#print axioms ⊆ {propext, Classical.choice, Quot.sound}`),
- ONLY genuine mathematical hypotheses of the theorem statements themselves (`RiemannHypothesis`,
  `HardGap`, and `UncorrelatedBlockPhaseRealization`).

Exports the four Flagship Theorems of analytic closure (`this paper` / `Section 2`):
1. `flagship_thm1_rh_subhorizon_rs2_l1`
2. `flagship_thm2_adjoint_conservation_l1`
3. `flagship_thm3_hardgap_gonek_hejhal`
4. `flagship_thm4_barrier1_closure_and_subharmonic_disk`
-/

set_option autoImplicit false

open scoped BigOperators Classical Real
open Complex MeasureTheory Real Set AddCircle
open Foundations.LibOp
open HardGapBarrier1.HadamardBFH
open HardGapBarrier1.SubHorizonRS2
open HardGapBarrier1.AdjointConservation
open HardGapBarrier1.LandauGonek
open HardGapBarrier1.HarperComb
open HardGapBarrier1.SubharmonicDisk
open HardGapBarrier1.ShellLowerBound

namespace HardGapBarrier1

noncomputable section

/-! ## Flagship Theorem 1 — RH-Only Sub-Horizon `L¹([0, 1])` `RS_2` Bound -/

/-- **Flagship Theorem 1 (`flagship_thm1_rh_subhorizon_rs2_l1`):**
Unconditional 100%-Mathlib-only proof of the sub-horizon `L¹([0, 1])` `RS_2` discrepancy ceiling
under `RiemannHypothesis` (`C_RS2 = 16.5 ≤ 18` via `Zeta23.MV.mvDiag_thirteen`), paired with the
exact dyadic unfolding ratio bound `1 ≤ β(t)` and `1 - β(t)⁻² ≤ 2 log 2 / log(T₀ / π)`. -/
theorem flagship_thm1_rh_subhorizon_rs2_l1 :
    (∃ T_RS2 : ℝ, Real.exp (Real.exp 1) < T_RS2 ∧
      (RiemannHypothesis → ∀ M T₀ : ℝ, 1 ≤ M → T_RS2 ≤ T₀ →
        (∫ α in (0 : ℝ)..1, |F_Y_dyad M T₀ α - α|) ≤ (16.5 : ℝ) / Real.log T₀)) ∧
    (∀ {T₀ t : ℝ}, 4 * Real.pi ≤ T₀ → T₀ ≤ t → t ≤ 2 * T₀ →
      1 ≤ unfoldBeta T₀ t ∧
      1 - ((unfoldBeta T₀ t) ^ 2)⁻¹ ≤ 2 * Real.log 2 / Real.log (T₀ / Real.pi)) ∧
    Zeta23.MVDiag 13 ∧
    104 / (3 * Real.pi) + (Real.log 2 + 1.506) + 2.758 + 2 * Real.log 2 < 18 :=
  ⟨rs2_l1_bound_from_RH,
   fun hT₀ ht1 ht2 => unfolding_beta_bound hT₀ ht1 ht2,
   mvDiag_thirteen_closes_C_RS2_budget.1,
   mvDiag_thirteen_closes_C_RS2_budget.2⟩

/-! ## Flagship Theorem 2 — Universal Adjoint-Conservation `L¹` Lower Bound & `regularized-dual` `Sym4` Bonus -/

/-- **Flagship Theorem 2 (`flagship_thm2_adjoint_conservation_l1`):**
For every `UncorrelatedBlockPhaseModel` `m` (`v_max < 1`, `supp(ν) ⊆ [-1/4, 1/4]`) and every
`BlockPhaseFormFactor m F_Y`:
1. Universal large-`M` `L¹([0, 1])` lower bound `(1/750) * m.v1 / M ≤ ∫_0^1 |F_Y M T₀ α - α| dα`
   for all `M ≥ M0_margin m.v_max`;
2. All-`M ≥ 1` `L¹([0, 1])` lower bound in the small-`v_max` regime `20 m.v_max / (1 - m.v_max)² ≤ 1/500`;
3. Uniform `L^∞` weak-derivative bound `‖(D ψ*)(t)‖ ≤ 63 m.v1 / (1 - m.v_max)²` a.e. for
   `M ≥ max 1 (1 - m.v_max)⁻²`;
4. `regularized-dual` `Sym4` (`v_max = 1`) explicit positive margin `(1/100) / M` for ALL `M ≥ 1`. -/
theorem flagship_thm2_adjoint_conservation_l1 :
    (∀ (m : UncorrelatedBlockPhaseModel) (F_Y : ℝ → ℝ → ℝ → ℝ),
      BlockPhaseFormFactor m F_Y →
      ∀ M T₀ : ℝ, M0_margin m.v_max ≤ M →
        (1 / 750 : ℝ) * m.v1 / M ≤ ∫ α in (0 : ℝ)..1, |F_Y M T₀ α - α|) ∧
    (∀ (m : UncorrelatedBlockPhaseModel) (F_Y : ℝ → ℝ → ℝ → ℝ),
      20 * m.v_max / (1 - m.v_max) ^ 2 ≤ 1 / 500 →
      BlockPhaseFormFactor m F_Y →
      ∀ M T₀ : ℝ, 1 ≤ M →
        (1 / 750 : ℝ) * m.v1 / M ≤ ∫ α in (0 : ℝ)..1, |F_Y M T₀ α - α|) ∧
    (∀ (m : UncorrelatedBlockPhaseModel) (M : ℝ) (hM : 1 ≤ M),
      (1 - m.v_max)⁻¹ ^ 2 ≤ M →
      ∀ᵐ t ∂haar2, ‖(weakDeriv (psiStarL2 m M (by linarith))
        ((psiEx_inH1 m (by linarith)).smul _) : AddCircle (2 : ℝ) → ℂ) t‖ ≤
        63 * m.v1 / (1 - m.v_max) ^ 2) ∧
    (∀ M : ℝ, 1 ≤ M →
      (1 / 100 : ℝ) / M ≤ (1 - 1 / (4 * M) - 1 / (16 * M ^ 2)) - cuePairing (sym4_psiM M)) :=
  ⟨fun _ _ hF _ T₀ hM => adjoint_l1_lower_above_M0 hF hM T₀,
   fun _ _ hsm hF _ T₀ hM => adjoint_l1_lower_allM_small_vmax hsm hF hM T₀,
   fun m _ hM hM_lg => ae_norm_weakDeriv_psiStar_le_largeM m hM hM_lg,
   fun _ hM => sym4_margin_allM hM⟩

/-! ## Flagship Theorem 3 — Golden-Ratio Weight-Unitarity, Sharp `I_{-k}`, & Gonek–Hejhal `J_{-k}` -/

/-- **Flagship Theorem 3 (`flagship_thm3_hardgap_gonek_hejhal`):**
Unconditionally bundles (with `RiemannHypothesis` and `HardGap δ_gap T₀` strictly as premises):
1. Global Golden-Ratio Weight-Unitarity `exp(A u) w_{A + 2 log φ}(u) ≤ 1` for ALL `A ≥ 0`, `u ∈ (0, 1]`;
2. Sharp Hard-Gap Harper continuous negative moment `I_{-k}(α, T₀) ≪ min(log T₀, 1/α)^{k²}`
   for ALL `δ_gap ∈ (0, 1/2]`, `k > 0`, `c > 0`, `c / log T₀ ≤ α ≤ 1/2`;
3. `[1, 2]`-uniform Hard-Gap Harper continuous negative moment `I_{-k}(α, T₀) ≤ C_unif min(log T₀, 1/α)^{k²}`
   uniformly over all `k ∈ [1, 2]`;
4. Sharp Hard-Gap Gonek–Hejhal discrete negative moment `J_{-k}(T₀) ≪ T₀ (log T₀)^{(k - 1)²}`
   for ALL `δ_gap ∈ (0, 1/2]` and ALL `k > 0`. -/
theorem flagship_thm3_hardgap_gonek_hejhal :
    (∀ A u : ℝ, 0 ≤ A → 0 < u → u ≤ 1 →
      Real.exp (A * u) * w_lambda (A + lambda_unit) u ≤ 1) ∧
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
          I_neg k α T₀ ≤ C_unif * (min (Real.log T₀) (1 / α)) ^ (k ^ 2)) ∧
    (∀ δ_gap : ℝ, 0 < δ_gap → δ_gap ≤ 1 / 2 →
      ∀ k : ℝ, 0 < k →
        ∃ C_k : ℝ, 0 < C_k ∧
          ∀ T₀ : ℝ, harperT0Min ≤ T₀ →
            RiemannHypothesis → HardGap δ_gap T₀ →
            J_neg k T₀ ≤ C_k * T₀ * (Real.log T₀) ^ ((k - 1) ^ 2)) :=
  ⟨global_weight_unitarity_golden_all_A,
   fun _ hδ0 hδ_half k c hk hc => hardgap_harper_I_neg_bound hδ0 hδ_half k c hk hc,
   fun _ _ hδ0 hδ_half hc => hardgap_harper_I_neg_bound_uniform_Icc_one_two hδ0 hδ_half hc,
   fun _ hδ0 hδ_half k hk => hardgap_harper_J_neg_bound hδ0 hδ_half k hk⟩

/-! ## Flagship Theorem 4 — Subharmonic Disk Cap, Tao (2016) Shell Floor, & Gap-Free Barrier-1 Closure -/

/-- **Flagship Theorem 4 (`flagship_thm4_barrier1_closure_and_subharmonic_disk`):**
100%-Mathlib-only Zero-Bucket-B closure uniting all four master/master pillars under ONLY
`RiemannHypothesis` (for every `m : UncorrelatedBlockPhaseModel`, `δ_gap ∈ (0, 1/2]`, `β > 0`,
`c₀ ≥ 1`):
1. Unconditional Subharmonic Disk adversarial-boundary inequality on any `Δ_M`-separated
   `B ⊆ E_gap δ_gap T₀`;
2. Unconditional uniform Subharmonic Disk adversarial-boundary` cap (`loss2BoundaryEnergy B T₀ < ε`) across ALL
   `M ≥ (log T₀) exp(4 √(log₂ T₀ log₃ T₀))`;
3. Tao (2016) zero-exceptional-set `Mobius-shell` shell energy lower bound (`1/10 ≤ shellEnergySmooth c₀ T₀` and
   `1/20 ≤ shellEnergyUnweighted c₀ T₀` in every `[X / ω, X]`);
4. Gap-free `∀ M ≥ M0_margin m.v_max` Barrier-1 contradiction for ARBITRARY bridge constants
   `C_br > 0` and `C_err : ℝ` (`barrier1_hardgap_contradiction_all_M_with`): `RiemannHypothesis`,
   window `HardGap δ_gap`, and `UncorrelatedBlockPhaseRealizationWith m δ_gap β c₀ C_br C_err M`
   on `[X / ω, X]` are mutually inconsistent (`→ False`) uniformly across all
   `M ≥ M0_margin m.v_max`! -/
theorem flagship_thm4_barrier1_closure_and_subharmonic_disk
    (hRH : RiemannHypothesis)
    (m : UncorrelatedBlockPhaseModel)
    {δ_gap β c₀ : ℝ}
    (hδ0 : 0 < δ_gap) (hδ_half : δ_gap ≤ 1 / 2)
    (hβ0 : 0 < β) (hc₀ : 1 ≤ c₀) :
    (∃ C_disk T_disk : ℝ, 0 < C_disk ∧ Real.exp (Real.exp 1) < T_disk ∧
      ∀ T₀ Δ_M α : ℝ, T_disk ≤ T₀ → RiemannHypothesis → HardGap δ_gap T₀ →
        0 < Δ_M → 1 / Real.log T₀ ≤ α → α ≤ 1 / 2 →
        ∀ B : Finset ℝ,
          (∀ t ∈ B, t ∈ E_gap δ_gap T₀) →
          (∀ t₁ ∈ B, ∀ t₂ ∈ B, t₁ ≠ t₂ → Δ_M ≤ |t₁ - t₂|) →
          (1 / T₀) * (∑ t ∈ B,
            ‖riemannZeta (((1 / 2 + α : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ (-2 : ℝ)) ≤
            C_disk * max (1 / α ^ 2) (2 / (α * Δ_M))) ∧
    (∀ ε : ℝ, 0 < ε →
      ∃ T_ε : ℝ, Real.exp (Real.exp (Real.exp 1)) < T_ε ∧
        ∀ {T₀ M : ℝ}, T_ε ≤ T₀ → RiemannHypothesis → HardGap δ_gap T₀ →
          Real.log T₀ * Real.exp (4 * Real.sqrt (Real.log (Real.log T₀) * Real.log (Real.log (Real.log T₀)))) ≤ M →
          ∀ B : Finset ℝ,
            (∀ t ∈ B, t ∈ E_gap δ_gap T₀) →
            (∀ t₁ ∈ B, ∀ t₂ ∈ B, t₁ ≠ t₂ → M / Real.log T₀ ≤ |t₁ - t₂|) →
            loss2BoundaryEnergy B T₀ < ε) ∧
    (∃ ω₀ : ℝ, 4 ≤ ω₀ ∧
      ∀ ω : ℝ, ω₀ ≤ ω →
        ∃ X₀ : ℝ, 16 ≤ X₀ ∧
          ∀ X : ℝ, X₀ ≤ X →
            ∃ T₀ ∈ Set.Icc (X / ω) X,
              (1 / 10 : ℝ) ≤ shellEnergySmooth c₀ T₀ ∧
              (1 / 20 : ℝ) ≤ shellEnergyUnweighted c₀ T₀) ∧
    (∀ C_br C_err : ℝ, 0 < C_br →
      ∃ ω₀ : ℝ, 4 ≤ ω₀ ∧
        ∀ ω : ℝ, ω₀ ≤ ω →
          ∃ X_eff : ℝ, 16 ≤ X_eff ∧
            ∀ X : ℝ, X_eff ≤ X →
              ∀ M : ℝ, M0_margin m.v_max ≤ M →
                (∀ T₀ ∈ Set.Icc (X / ω) X, HardGap δ_gap T₀) →
                (∀ T₀ ∈ Set.Icc (X / ω) X,
                  UncorrelatedBlockPhaseRealizationWith m δ_gap β c₀ C_br C_err M T₀) →
                False) :=
  ⟨subharmonic_disk_adversarial_bound_uncond hδ0 hδ_half,
   fun _ hε => subharmonic_disk_loss2_cap_uniform hδ0 hδ_half hε,
   exists_shell_energy_ge_of_rh hRH hc₀,
   fun _ _ hCbr => barrier1_hardgap_contradiction_all_M_with hRH m hδ0 hδ_half hβ0 hc₀ hCbr⟩

end

/-! ## Concrete Non-Vacuity Witnesses -/

/-- Concrete end-to-end non-vacuity witness instantiating all four Zero-Bucket-B Flagship
Theorems (`flagship_thm1`..`flagship_thm4`) at `δ_gap = 1 / 2`, `β = 1 / 50`, `c₀ = 1`, paired
with foundational golden-ratio identities. -/
example (hRH : RiemannHypothesis) (m : UncorrelatedBlockPhaseModel) :
    Zeta23.MVDiag 13 ∧
    ((1 / 100 : ℝ) / 1 ≤ (1 - 1 / (4 * 1) - 1 / (16 * 1 ^ 2)) - cuePairing (sym4_psiM 1)) ∧
    (Real.exp (0 * (1 / 2)) * w_lambda (0 + lambda_unit) (1 / 2) ≤ 1) ∧
    (∃ ω₀ : ℝ, 4 ≤ ω₀ ∧
      ∀ ω : ℝ, ω₀ ≤ ω →
        ∃ X_eff : ℝ, 16 ≤ X_eff ∧
          ∀ X : ℝ, X_eff ≤ X →
            ∀ M : ℝ, M0_margin m.v_max ≤ M →
              (∀ T₀ ∈ Set.Icc (X / ω) X, HardGap (1 / 2) T₀) →
              (∀ T₀ ∈ Set.Icc (X / ω) X,
                UncorrelatedBlockPhaseRealizationWith m (1 / 2) (1 / 50) 1 16 1 M T₀) →
              False) ∧
    C2 lambda_unit (1 / 4) = 4 * Real.log Real.goldenRatio :=
  ⟨flagship_thm1_rh_subhorizon_rs2_l1.2.2.1,
   flagship_thm2_adjoint_conservation_l1.2.2.2 1 le_rfl,
   flagship_thm3_hardgap_gonek_hejhal.1 0 (1 / 2) le_rfl (by norm_num) (by norm_num),
   (flagship_thm4_barrier1_closure_and_subharmonic_disk hRH m
     (by norm_num) le_rfl (by norm_num) le_rfl).2.2.2 16 1 (by norm_num),
   by rw [C2_at_lambda_unit (by norm_num)]; ring⟩

end HardGapBarrier1
