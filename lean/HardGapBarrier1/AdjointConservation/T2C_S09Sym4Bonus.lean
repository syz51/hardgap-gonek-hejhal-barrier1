/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import HardGapBarrier1.AdjointConservation.T2C_CuePairing
import HardGapBarrier1.AdjointConservation.T2C_AdjointDefs

/-!
# Barrier 1 Section Bonus — `regularized-dual` Theorem 2.1 Regularized Dual Witness & `Sym4` (`v_max = 1`) Closure (`T2C_S09Sym4Bonus`)

100% Mathlib-only proof of the 3-line `regularized-dual` Theorem 2.1 regularized dual identity (zero Neumann
inversion, valid even when `v_max = 1` and `0 ∈ σ_ess(L*)`) and exact `Sym4` (`p ∈ {0, 1}`)
positive adjoint margin `(1 / 100) / M` for ALL `M ≥ 1` (`standalone formalization`).
-/

set_option autoImplicit false

open scoped BigOperators ENNReal
open Complex MeasureTheory Set AddCircle ContinuousLinearMap Filter Topology intervalIntegral
open Foundations.LibOp

namespace HardGapBarrier1.AdjointConservation

noncomputable section

/-- **3-Line `regularized-dual` Theorem 2.1 Exact Operator Identity (Zero Inversion, Valid at `v_max = 1`!):**
for ANY bounded multiplier `M_v` on `L²(ℝ/2ℤ, ℂ)` and ANY `m_M : ℝ`, with
`h_M := (I - K_{2M})(M_v 1)`, `u_M := m_M • 1 - h_M`, `ψ_M := 1 - u_M`:
`(I - (I - K_{2M}) M_v) ψ_M = (1 - m_M) • 1 + (I - K_{2M})(M_v u_M)`. -/
theorem s09_three_line_identity (M_v : Circle2L2 →L[ℂ] Circle2L2) {M : ℝ} (hM : 0 < M) (m_M : ℝ) :
    let h_M := ((1 : Circle2L2 →L[ℂ] Circle2L2) - fejerOp M hM) (M_v constOneL2)
    let u_M := (m_M : ℂ) • constOneL2 - h_M
    let ψ_M := constOneL2 - u_M
    ((1 : Circle2L2 →L[ℂ] Circle2L2) - ((1 : Circle2L2 →L[ℂ] Circle2L2) - fejerOp M hM).comp M_v) ψ_M =
      ((1 - m_M : ℝ) : ℂ) • constOneL2 + ((1 : Circle2L2 →L[ℂ] Circle2L2) - fejerOp M hM) (M_v u_M) := by
  dsimp only
  simp only [sub_apply, one_apply_eq_self, comp_apply, map_sub]
  rw [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
  abel

/-- Pointwise bounds `1 / 2 ≤ sym4_psiM M t ≤ 1` for ALL `M ≥ 1` and ALL `t`. -/
theorem sym4_psiM_mem_Icc {M : ℝ} (hM : 1 ≤ M) (t : AddCircle (2 : ℝ)) :
    (1 / 2 : ℝ) ≤ sym4_psiM M t ∧ sym4_psiM M t ≤ 1 := by
  unfold sym4_psiM
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective t
  rw [fourier_coe_re]
  have ⟨hlo, hhi⟩ := abs_le.mp (Real.abs_cos_le_one (Real.pi * (1 : ℤ) * x))
  constructor
  · have h1 : (1 + Real.cos (Real.pi * (1 : ℤ) * x)) / (4 * M) ≤ 2 / (4 * M) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    have h2 : 2 / (4 * M) ≤ 1 / 2 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  · have h1 : 0 ≤ (1 + Real.cos (Real.pi * (1 : ℤ) * x)) / (4 * M) := div_nonneg (by linarith) (by positivity)
    linarith

/-- **Exact `Sym4` (`v_max = 1`) Positive Adjoint Margin for ALL `M ≥ 1` (`regularized-dual` Thm. 2.1):**
with `c₀(M) := 1 - 1 / (4 M) - 1 / (16 M²) ≥ 11 / 16 > 0`,
`c₀(M) - ⟨ψ_M, F_CUE⟩ = (1 / 8 - 1 / (2 π²)) / M - 1 / (16 M²) ≥ (1 / 100) / M > 0` for EVERY `M ≥ 1`! -/
theorem sym4_margin_allM {M : ℝ} (hM : 1 ≤ M) :
    (1 / 100 : ℝ) / M ≤ (1 - 1 / (4 * M) - 1 / (16 * M ^ 2)) - cuePairing (sym4_psiM M) := by
  have hM_pos : 0 < M := by linarith
  have hcp : cuePairing (sym4_psiM M) = 1 - 1 / (4 * M) - (1 / (4 * M)) * cueModeWeight 1 := by
    have hfun : sym4_psiM M = fun t => (1 - 1 / (4 * M)) * (1 : ℝ) - (1 / (4 * M)) * (fourier (T := (2 : ℝ)) 1 t).re := by
      ext t; unfold sym4_psiM; ring
    rw [hfun, cuePairing_sub (f := fun _ => (1 - 1 / (4 * M)) * (1 : ℝ))
        (g := fun t => (1 / (4 * M)) * (fourier (T := (2 : ℝ)) 1 t).re)
        continuous_const (continuous_const.mul (Complex.continuous_re.comp (map_continuous (fourier 1)))),
      cuePairing_smul, cuePairing_smul, cuePairing_const_one,
      show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, cuePairing_fourier_nat Nat.one_pos]
    ring
  have hcm1 : cueModeWeight 1 = 1 / 2 - 2 / Real.pi ^ 2 := by unfold cueModeWeight; simp
  rw [hcp, hcm1]
  have hpi2 : (3.14 : ℝ) ^ 2 < Real.pi ^ 2 := by nlinarith [Real.pi_gt_d2]
  have h1 : (1 / 100 : ℝ) / M ≤ (1 / 16 - 1 / (2 * Real.pi ^ 2)) / M := by
    apply div_le_div_of_nonneg_right _ hM_pos.le
    have : 1 / (2 * Real.pi ^ 2) < 1 / 19.7 := one_div_lt_one_div_of_lt (by norm_num) (by linarith)
    linarith
  have hM2 : 1 / (16 * M ^ 2) ≤ 1 / (16 * M) :=
    one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have halg : (1 - 1 / (4 * M) - 1 / (16 * M ^ 2)) - (1 - 1 / (4 * M) - 1 / (4 * M) * (1 / 2 - 2 / Real.pi ^ 2)) =
      (1 / 8 - 1 / (2 * Real.pi ^ 2)) / M - 1 / (16 * M ^ 2) := by ring
  rw [halg]
  linarith [show (1 / 8 - 1 / (2 * Real.pi ^ 2)) / M - 1 / (16 * M) = (1 / 16 - 1 / (2 * Real.pi ^ 2)) / M by ring]

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: `regularized-dual` `Sym4` (`v_max = 1`) dual witness satisfies `1/2 ≤ ψ_1(0) ≤ 1` and
positive margin `≥ 1 / 100` already at `M = 1`. -/
example :
    ((1 / 2 : ℝ) ≤ sym4_psiM 1 0 ∧ sym4_psiM 1 0 ≤ 1) ∧
    (1 / 100 : ℝ) / 1 ≤ (1 - 1 / (4 * 1) - 1 / (16 * 1 ^ 2)) - cuePairing (sym4_psiM 1) :=
  ⟨sym4_psiM_mem_Icc le_rfl 0, sym4_margin_allM le_rfl⟩

end HardGapBarrier1.AdjointConservation
