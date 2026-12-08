/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import HardGapBarrier1.AdjointConservation.T2C_CuePairing

/-!
# Barrier 1 Section — Universal Convex-Decomposition Main Term (`T2C_UniversalMainTerm`)

100% Mathlib-only proof of `-cuePairing ((I - K_{2M}) v₁) ≥ (cUnivACUE / M) * m.v1`
for EVERY `UncorrelatedBlockPhaseModel` `m` and EVERY real `M ≥ 1` (`standalone formalization`).
-/

set_option autoImplicit false

open scoped BigOperators ENNReal
open Complex MeasureTheory Set AddCircle ContinuousLinearMap Filter Topology intervalIntegral
open Foundations.LibOp

namespace HardGapBarrier1.AdjointConservation

noncomputable section

/-! ## 3. Universal Main-Term Lower Bound `-⟨(I - K_{2M}) v₁, F_CUE⟩ ≥ (cUnivACUE / M) * m.v1` -/

/-- Exact cosine mode of `v1L2 m` expressed as a `ν × ν` integral for `k ≥ 1`. -/
lemma fourierEquiv2_v1L2_re_eq_double_integral (m : UncorrelatedBlockPhaseModel) {n : ℕ} (_hn : 0 < n) :
    (fourierEquiv2 (v1L2 m) (n : ℤ)).re =
      2 * ∫ p : ℝ × ℝ, (∫ α in (0 : ℝ)..1,
        Real.sin (Real.pi * (p.1 - p.2) * α) ^ 2 * Real.cos (Real.pi * (n : ℝ) * α)) ∂(m.ν.prod m.ν) := by
  have : IsProbabilityMeasure m.ν := m.hprob
  -- Convert `fourierEquiv2 (v1L2 m) n` to `∫_0^1 blockPhaseVar m.ν α * cos(π n α) dα`
  have h1 : (fourierEquiv2 (v1L2 m) (n : ℤ)).re =
      ∫ α in (0 : ℝ)..1, blockPhaseVar m.ν α * Real.cos (Real.pi * (n : ℝ) * α) := by
    rw [fourierEquiv2_apply, fourierCoeff_congr_ae (v1L2_coeFn m),
      fourierCoeff_eq_intervalIntegral _ (n : ℤ) (-1 : ℝ)]
    have h2 : (-1 : ℝ) + (2 : ℝ) = 1 := by norm_num
    rw [h2]
    have hre : ((1 / (2 : ℝ)) • ∫ α in (-1 : ℝ)..1,
        fourier (T := (2 : ℝ)) (-(n : ℤ)) (α : AddCircle (2 : ℝ)) * (v1Circle m (α : AddCircle (2 : ℝ)) : ℂ)).re =
        (1 / 2 : ℝ) * ∫ α in (-1 : ℝ)..1, blockPhaseVar m.ν α * Real.cos (Real.pi * (n : ℝ) * α) := by
      rw [Complex.real_smul, Complex.re_ofReal_mul, ← Complex.reCLM_apply,
        ← ContinuousLinearMap.intervalIntegral_comp_comm]
      · congr 1
        refine intervalIntegral.integral_congr fun α hα => ?_
        rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hα
        change (fourier (T := (2 : ℝ)) (-(n : ℤ)) (α : AddCircle (2 : ℝ)) * (v1Circle m (α : AddCircle (2 : ℝ)) : ℂ)).re = _
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
          fourier_coe_re, v1Circle_coe_eq m hα]
        have hneg : Real.pi * ((-(n : ℤ) : ℤ) : ℝ) * α = -(Real.pi * (n : ℝ) * α) := by push_cast; ring
        rw [hneg, Real.cos_neg]; ring
      · exact ((map_continuous (fourier (-(n : ℤ)))).comp QuotientAddGroup.continuous_mk |>.mul
          (Complex.continuous_ofReal.comp ((continuous_v1Circle m).comp QuotientAddGroup.continuous_mk))).intervalIntegrable _ _
    simp only [smul_eq_mul]
    rw [hre]
    -- Even integrand on `[-1, 1]` equals `2 * ∫_0^1`
    have hev : ∫ α in (-1 : ℝ)..0, blockPhaseVar m.ν α * Real.cos (Real.pi * (n : ℝ) * α) =
        ∫ α in (0 : ℝ)..1, blockPhaseVar m.ν α * Real.cos (Real.pi * (n : ℝ) * α) := by
      have hcomp := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 1)
        (f := fun α => blockPhaseVar m.ν α * Real.cos (Real.pi * (n : ℝ) * α))
      simp only [neg_zero] at hcomp
      rw [← hcomp]
      refine intervalIntegral.integral_congr fun α _ => ?_
      rw [blockPhaseVar_even m.ν α, show Real.pi * (n : ℝ) * (-α) = -(Real.pi * (n : ℝ) * α) by ring, Real.cos_neg]
    have hcont : Continuous (fun α : ℝ => blockPhaseVar m.ν α * Real.cos (Real.pi * (n : ℝ) * α)) := by
      have hvc : Continuous (fun α : ℝ => blockPhaseVar m.ν α) :=
        continuous_iff_continuousAt.mpr fun α => (hasDerivAt_blockPhaseVar m α).continuousAt
      exact hvc.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
    rw [← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable (-1) 0)
      (hcont.intervalIntegrable 0 1), hev]; ring
  rw [h1]
  have hsub : ∀ α : ℝ, blockPhaseVar m.ν α * Real.cos (Real.pi * (n : ℝ) * α) =
      2 * ∫ p : ℝ × ℝ, Real.sin (Real.pi * (p.1 - p.2) * α) ^ 2 * Real.cos (Real.pi * (n : ℝ) * α) ∂(m.ν.prod m.ν) := by
    intro α
    rw [blockPhaseVar_eq_double_integral m.ν α, ← MeasureTheory.integral_mul_const,
      ← MeasureTheory.integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    dsimp only
    have hsq : Real.sin (Real.pi * α * (p.2 - p.1)) ^ 2 = Real.sin (Real.pi * (p.1 - p.2) * α) ^ 2 := by
      rw [show Real.pi * α * (p.2 - p.1) = -(Real.pi * (p.1 - p.2) * α) by ring, Real.sin_neg, neg_sq]
    rw [hsq]; ring
  simp_rw [hsub]
  rw [intervalIntegral.integral_const_mul]
  congr 1
  -- Fubini on `volume.restrict (Ioc 0 1)` × `(m.ν.prod m.ν)` for a bounded continuous function
  rw [intervalIntegral.integral_of_le zero_le_one]
  have hcont2 : Continuous (fun q : ℝ × (ℝ × ℝ) =>
      Real.sin (Real.pi * (q.2.1 - q.2.2) * q.1) ^ 2 * Real.cos (Real.pi * (n : ℝ) * q.1)) := by fun_prop
  have hint2 : Integrable (fun q : ℝ × (ℝ × ℝ) =>
      Real.sin (Real.pi * (q.2.1 - q.2.2) * q.1) ^ 2 * Real.cos (Real.pi * (n : ℝ) * q.1))
      ((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod (m.ν.prod m.ν)) :=
    Integrable.of_bound hcont2.aestronglyMeasurable 1 (Eventually.of_forall fun q => by
      rw [Real.norm_eq_abs, abs_mul, abs_pow]
      have h1 : |Real.sin (Real.pi * (q.2.1 - q.2.2) * q.1)| ^ 2 ≤ 1 := by
        nlinarith [Real.abs_sin_le_one (Real.pi * (q.2.1 - q.2.2) * q.1),
          abs_nonneg (Real.sin (Real.pi * (q.2.1 - q.2.2) * q.1))]
      exact le_trans (mul_le_mul h1 (Real.abs_cos_le_one _) (abs_nonneg _) zero_le_one) (by norm_num))
  rw [MeasureTheory.integral_integral_swap hint2]
  congr 1; ext p
  exact (intervalIntegral.integral_of_le zero_le_one).symm

/-- **Universal Main-Term Lower Bound (ALL `UncorrelatedBlockPhaseModel`, ALL `M ≥ 1`):**
`(cUnivACUE / M) * m.v1 ≤ -cuePairing ((I - K_{2M}) v₁)`. -/
theorem neg_cuePairing_one_sub_fejerOp_v1L2_ge (m : UncorrelatedBlockPhaseModel)
    {M : ℝ} (hM : 1 ≤ M) :
    (cUnivACUE / M) * m.v1 ≤
      -cuePairing (fun t => (fourierEval (((1 : Circle2L2 →L[ℂ] Circle2L2) - fejerOp M (by linarith))
        (v1L2 m)) t).re) := by
  have : IsProbabilityMeasure m.ν := m.hprob
  have hM_pos : 0 < M := by linarith
  set f := ((1 : Circle2L2 →L[ℂ] Circle2L2) - fejerOp M hM_pos) (v1L2 m)
  have hf_even : f ∈ EvenSubspace := by
    have hv : v1L2 m ∈ EvenSubspace := mulV1Op_mem_evenSubspace m constOneL2_mem_evenSubspace
    exact EvenSubspace.sub_mem hv (fejerOp_mem_evenSubspace hM_pos hv)
  have hf_real : IsRealL2 f := by
    have hv : IsRealL2 (v1L2 m) := mulV1Op_isRealL2 m constOneL2_isRealL2
    intro k
    change starRingEnd ℂ (fourierEquiv2 (((1 : Circle2L2 →L[ℂ] Circle2L2) - fejerOp M hM_pos) (v1L2 m)) k) = _
    rw [fourierEquiv2_one_sub_fejerOp, fourierEquiv2_one_sub_fejerOp, map_mul, Complex.conj_ofReal,
      hv k, fejerWeight_neg]
  have hf_sum : Summable (fun k : ℤ => ‖fourierEquiv2 f k‖) := by
    have h0 : fourierEquiv2 f 0 = 0 := by
      change fourierEquiv2 (((1 : Circle2L2 →L[ℂ] Circle2L2) - fejerOp M hM_pos) (v1L2 m)) 0 = 0
      rw [fourierEquiv2_one_sub_fejerOp]; simp [fejerWeight]
    exact (gagliardo_nirenberg_l1 ((v1L2_inH1 m).apply_one_sub_fejerOp hM_pos) h0).1
  have hcp := cuePairing_fourierEval_eq hf_even hf_real hf_sum
  have hf0 : (fourierEquiv2 f 0).re = 0 := by
    change (fourierEquiv2 (((1 : Circle2L2 →L[ℂ] Circle2L2) - fejerOp M hM_pos) (v1L2 m)) 0).re = 0
    rw [fourierEquiv2_one_sub_fejerOp]; simp [fejerWeight]
  rw [hcp, hf0, zero_add, ← tsum_neg]
  -- Group into consecutive odd/even pairs `a (2*j) + a (2*j + 1)`
  let a : ℕ → ℝ := fun n =>
    -(2 * (fourierEquiv2 f ((n + 1 : ℕ) : ℤ)).re * cueModeWeight (n + 1))
  have ha_sum : Summable a := by
    have hnat : Summable (fun n : ℕ => ‖fourierEquiv2 f ((n + 1 : ℕ) : ℤ)‖) :=
      hf_sum.comp_injective fun x y h => by omega
    refine (hnat.mul_left 2).of_norm_bounded fun n => ?_
    simp only [a, Real.norm_eq_abs, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hcm_le : |cueModeWeight (n + 1)| ≤ 1 := by
      unfold cueModeWeight
      have hpi2 : 9 < Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
      have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
      by_cases he : Even (n + 1)
      · simp only [he, ↓reduceIte]; norm_num
      · simp only [he, ↓reduceIte, abs_le]
        have hpos : 0 < 2 / (Real.pi ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2) := by positivity
        have hle : 2 / (Real.pi ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2) ≤ 2 / 9 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
        constructor <;> linarith
    calc 2 * |(fourierEquiv2 f ((n + 1 : ℕ) : ℤ)).re| * |cueModeWeight (n + 1)|
        ≤ 2 * ‖fourierEquiv2 f ((n + 1 : ℕ) : ℤ)‖ * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by norm_num))
            hcm_le (abs_nonneg _) (by positivity)
      _ = 2 * ‖fourierEquiv2 f ((n + 1 : ℕ) : ℤ)‖ := mul_one _
  have ha_even : Summable (fun j : ℕ => a (2 * j)) := ha_sum.comp_injective fun x y h => by omega
  have ha_odd : Summable (fun j : ℕ => a (2 * j + 1)) := ha_sum.comp_injective fun x y h => by omega
  have hpair_eq : ∑' n : ℕ, a n = ∑' j : ℕ, (a (2 * j) + a (2 * j + 1)) := by
    rw [← tsum_even_add_odd ha_even ha_odd, ha_even.tsum_add ha_odd]
  -- Evaluate each pair as `2 * ∫ p, pairKernel j (p.1 - p.2) ∂(m.ν × m.ν)`
  let pairKernel : ℕ → ℝ → ℝ := fun j d =>
    -(2 * (1 - fejerWeight M ((2 * j + 1 : ℕ) : ℤ)) *
        (∫ α in (0 : ℝ)..1, Real.sin (Real.pi * d * α) ^ 2 * Real.cos (Real.pi * ((2 * j + 1 : ℕ) : ℝ) * α)) *
        cueModeWeight (2 * j + 1) +
      2 * (1 - fejerWeight M ((2 * j + 2 : ℕ) : ℤ)) *
        (∫ α in (0 : ℝ)..1, Real.sin (Real.pi * d * α) ^ 2 * Real.cos (Real.pi * ((2 * j + 2 : ℕ) : ℝ) * α)) *
        cueModeWeight (2 * j + 2))
  have ha_pair_int : ∀ j : ℕ, a (2 * j) + a (2 * j + 1) =
      2 * ∫ p : ℝ × ℝ, pairKernel j (p.1 - p.2) ∂(m.ν.prod m.ν) := by
    intro j
    have hre_k : ∀ k : ℕ, (fourierEquiv2 f ((k + 1 : ℕ) : ℤ)).re =
        (1 - fejerWeight M ((k + 1 : ℕ) : ℤ)) * (fourierEquiv2 (v1L2 m) ((k + 1 : ℕ) : ℤ)).re := fun k => by
      change (fourierEquiv2 (((1 : Circle2L2 →L[ℂ] Circle2L2) - fejerOp M hM_pos) (v1L2 m)) ((k + 1 : ℕ) : ℤ)).re = _
      rw [fourierEquiv2_one_sub_fejerOp, Complex.re_ofReal_mul]
    have h2j : 2 * j + 1 = (2 * j) + 1 := rfl
    have h2j2 : 2 * j + 2 = (2 * j + 1) + 1 := by omega
    have hint_k : ∀ k : ℕ, Integrable (fun p : ℝ × ℝ =>
        ∫ α in (0 : ℝ)..1, Real.sin (Real.pi * (p.1 - p.2) * α) ^ 2 *
          Real.cos (Real.pi * ((k : ℕ) : ℝ) * α)) (m.ν.prod m.ν) := fun k => by
      have hc : Continuous (fun p : ℝ × ℝ => ∫ α in (0 : ℝ)..1,
          Real.sin (Real.pi * (p.1 - p.2) * α) ^ 2 * Real.cos (Real.pi * ((k : ℕ) : ℝ) * α)) :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (by fun_prop : Continuous fun p : (ℝ × ℝ) × ℝ =>
            Real.sin (Real.pi * (p.1.1 - p.1.2) * p.2) ^ 2 * Real.cos (Real.pi * ((k : ℕ) : ℝ) * p.2)) 0 1
      refine Integrable.of_bound hc.aestronglyMeasurable 1 (Eventually.of_forall fun p => ?_)
      rw [Real.norm_eq_abs]
      calc |∫ α in (0 : ℝ)..1, Real.sin (Real.pi * (p.1 - p.2) * α) ^ 2 * Real.cos (Real.pi * ((k : ℕ) : ℝ) * α)|
          ≤ ∫ α in (0 : ℝ)..1, |Real.sin (Real.pi * (p.1 - p.2) * α) ^ 2 * Real.cos (Real.pi * ((k : ℕ) : ℝ) * α)| :=
            intervalIntegral.abs_integral_le_integral_abs zero_le_one
        _ ≤ ∫ _α in (0 : ℝ)..1, (1 : ℝ) := intervalIntegral.integral_mono_on zero_le_one
            ((by fun_prop : Continuous fun α => |Real.sin (Real.pi * (p.1 - p.2) * α) ^ 2 *
              Real.cos (Real.pi * ((k : ℕ) : ℝ) * α)|).intervalIntegrable 0 1)
            intervalIntegrable_const fun α _ => by
              rw [abs_mul, abs_pow]
              have hsin2 : |Real.sin (Real.pi * (p.1 - p.2) * α)| ^ 2 ≤ 1 := by
                nlinarith [Real.abs_sin_le_one (Real.pi * (p.1 - p.2) * α),
                  abs_nonneg (Real.sin (Real.pi * (p.1 - p.2) * α))]
              exact le_trans (mul_le_mul hsin2 (Real.abs_cos_le_one _)
                (abs_nonneg _) zero_le_one) (by norm_num)
        _ = 1 := by simp
    simp only [a, hre_k, fourierEquiv2_v1L2_re_eq_double_integral m (Nat.succ_pos _), pairKernel]
    rw [MeasureTheory.integral_neg, integral_add
      (((hint_k (2 * j + 1)).const_mul _).mul_const _)
      (((hint_k (2 * j + 2)).const_mul _).mul_const _),
      MeasureTheory.integral_mul_const, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_mul_const, MeasureTheory.integral_const_mul]
    simp only [h2j2]; ring
  -- Pointwise bounds on `pairKernel j d` for `|d| ≤ 1/2`
  have hpk_even : ∀ j d, pairKernel j (-d) = pairKernel j d := fun j d => by
    simp only [pairKernel]
    have hsq : ∀ α, Real.sin (Real.pi * (-d) * α) ^ 2 = Real.sin (Real.pi * d * α) ^ 2 := fun α => by
      rw [show Real.pi * (-d) * α = -(Real.pi * d * α) by ring, Real.sin_neg, neg_sq]
    simp_rw [hsq]
  have hpk_nn : ∀ j : ℕ, ∀ d : ℝ, |d| ≤ 1 / 2 → 0 ≤ pairKernel j d := by
    intro j d hd
    have hda : pairKernel j d = pairKernel j |d| := by
      rcases le_total 0 d with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h, hpk_even]
    rw [hda]
    set δ := |d|
    have hδ0 : 0 ≤ δ := abs_nonneg d
    rcases eq_or_lt_of_le hδ0 with h0 | hpos
    · simp [pairKernel, ← h0]
    · rcases eq_or_lt_of_le hd with hhalf | hlt
      · -- `δ = 1/2`
        simp only [pairKernel, hhalf, integral_sin_sq_half_mul_cos_eq (Nat.succ_pos _)]
        have hne2 : 2 * j + 2 ≠ 1 := by omega
        simp only [hne2, ↓reduceIte, mul_zero, zero_mul, add_zero]
        by_cases hj0 : j = 0
        · subst hj0; simp only [mul_zero, zero_add, ↓reduceIte]
          have hcm1 : 0 ≤ cueModeWeight 1 := by
            unfold cueModeWeight; simp
            have : 9 < Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
            rw [div_le_iff₀ (sq_pos_of_pos Real.pi_pos)]; linarith
          have hw1 : 0 ≤ 1 - fejerWeight M 1 := one_sub_fejerWeight_nonneg hM_pos 1
          nlinarith
        · have hne1 : 2 * j + 1 ≠ 1 := by omega
          simp only [hne1, ↓reduceIte]; simp
      · -- `0 < δ < 1/2`
        simp only [pairKernel, integral_sin_sq_mul_cos_eq hpos hlt (Nat.succ_pos _)]
        have hodd_pow : (-1 : ℝ) ^ (2 * j + 1) = -1 := (show Odd (2 * j + 1) from ⟨j, rfl⟩).neg_one_pow
        have heven_pow : (-1 : ℝ) ^ (2 * j + 2) = 1 := (show Even (2 * j + 2) from ⟨j + 1, by omega⟩).neg_one_pow
        rw [hodd_pow, heven_pow]
        have hfac : -(2 * (1 - fejerWeight M ((2 * j + 1 : ℕ) : ℤ)) *
              (-1 * (δ * Real.sin (2 * Real.pi * δ)) / (Real.pi * (((2 * j + 1 : ℕ) : ℝ) ^ 2 - 4 * δ ^ 2))) *
              cueModeWeight (2 * j + 1) +
            2 * (1 - fejerWeight M ((2 * j + 2 : ℕ) : ℤ)) *
              (1 * (δ * Real.sin (2 * Real.pi * δ)) / (Real.pi * (((2 * j + 2 : ℕ) : ℝ) ^ 2 - 4 * δ ^ 2))) *
              cueModeWeight (2 * j + 2)) =
            2 * (δ * Real.sin (2 * Real.pi * δ) / Real.pi) *
              ((1 - fejerWeight M ((2 * j + 1 : ℕ) : ℤ)) / ((2 * (j : ℝ) + 1) ^ 2 - 4 * δ ^ 2) *
                cueModeWeight (2 * j + 1) -
               (1 - fejerWeight M ((2 * j + 2 : ℕ) : ℤ)) / ((2 * (j : ℝ) + 2) ^ 2 - 4 * δ ^ 2) *
                cueModeWeight (2 * j + 2)) := by push_cast; ring
        rw [hfac]
        have hs2 : 0 ≤ Real.sin (2 * Real.pi * δ) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos])
        exact mul_nonneg (by positivity) (fejer_pair_nonneg hM hpos.le hlt j)
  have hpk_zero : ∀ d : ℝ, |d| ≤ 1 / 2 → (cUnivACUE / M) * Real.sin (Real.pi * d) ^ 2 ≤ pairKernel 0 d := by
    intro d hd
    have hda : pairKernel 0 d = pairKernel 0 |d| := by
      rcases le_total 0 d with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h, hpk_even]
    have hsqa : Real.sin (Real.pi * d) ^ 2 = Real.sin (Real.pi * |d|) ^ 2 := by
      rcases le_total 0 d with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h, show Real.pi * (-d) = -(Real.pi * d) by ring, Real.sin_neg, neg_sq]
    rw [hda, hsqa]
    set δ := |d|
    have hδ0 : 0 ≤ δ := abs_nonneg d
    rcases eq_or_lt_of_le hδ0 with h0 | hpos
    · simp [pairKernel, ← h0]
    · rcases eq_or_lt_of_le hd with hhalf | hlt
      · -- `δ = 1/2`: `pairKernel 0 (1/2) = (1/(4M)) * (1/2 - 2/π²) ≥ (cUnivACUE / M) * 1`
        simp only [pairKernel, hhalf, mul_zero, zero_add]
        rw [integral_sin_sq_half_mul_cos_eq (n := 1) (by norm_num),
          integral_sin_sq_half_mul_cos_eq (n := 2) (by norm_num)]
        have hsin1 : Real.sin (Real.pi * (1 / 2 : ℝ)) ^ 2 = 1 := by
          rw [show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]; norm_num
        have hw1 : 1 - fejerWeight M 1 = 1 / (2 * M) := by
          unfold fejerWeight
          have hle1 : 1 / (2 * M) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
          simp only [Int.cast_one, abs_one]
          rw [max_eq_right (by linarith)]
          ring
        have hcm1 : cueModeWeight 1 = 1 / 2 - 2 / Real.pi ^ 2 := by unfold cueModeWeight; simp
        have hne2 : (2 : ℕ) ≠ 1 := by decide
        simp only [hsin1, mul_one, hne2, ↓reduceIte, mul_zero, zero_mul, add_zero,
          show ((1 : ℕ) : ℤ) = 1 from rfl, hw1, hcm1]
        have hpi2 : 9 < Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
        have h4 : 0 < 1 / 4 - 2 / Real.pi ^ 2 := by
          rw [sub_pos, div_lt_div_iff₀ (sq_pos_of_pos Real.pi_pos) (by norm_num)]; linarith
        have hle_c : cUnivACUE ≤ (1 / 4 : ℝ) * (1 / 2 - 2 / Real.pi ^ 2) := by
          unfold cUnivACUE
          have h1 : 1 / Real.pi ^ 2 ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by linarith)
          have h2 : 1 / 4 - 2 / Real.pi ^ 2 ≤ 1 / 2 - 2 / Real.pi ^ 2 := by linarith
          exact mul_le_mul h1 h2 h4.le (by norm_num)
        have hdiv := div_le_div_of_nonneg_right hle_c hM_pos.le
        linarith [show -(2 * (1 / (2 * M)) * -(1 / 4 : ℝ) * (1 / 2 - 2 / Real.pi ^ 2)) =
          (1 / 4) * (1 / 2 - 2 / Real.pi ^ 2) / M by ring]
      · -- `0 < δ < 1/2`: direct from `fejer_pair_zero_lower`
        simp only [pairKernel, mul_zero, zero_add]
        rw [integral_sin_sq_mul_cos_eq hpos hlt (n := 1) (by norm_num),
          integral_sin_sq_mul_cos_eq hpos hlt (n := 2) (by norm_num)]
        have hfac : -(2 * (1 - fejerWeight M 1) *
              ((-1 : ℝ) ^ 1 * (δ * Real.sin (2 * Real.pi * δ)) / (Real.pi * ((1 : ℝ) ^ 2 - 4 * δ ^ 2))) *
              cueModeWeight 1 +
            2 * (1 - fejerWeight M 2) *
              ((-1 : ℝ) ^ 2 * (δ * Real.sin (2 * Real.pi * δ)) / (Real.pi * ((2 : ℝ) ^ 2 - 4 * δ ^ 2))) *
              cueModeWeight 2) =
            2 * (δ * Real.sin (2 * Real.pi * δ) / Real.pi) *
              ((1 - fejerWeight M 1) / (1 - 4 * δ ^ 2) * cueModeWeight 1 -
               (1 - fejerWeight M 2) / (4 - 4 * δ ^ 2) * cueModeWeight 2) := by norm_num; ring
        have h1 : ((1 : ℕ) : ℤ) = 1 := rfl
        have h2 : ((2 : ℕ) : ℤ) = 2 := rfl
        simp only [h1, h2, Nat.cast_one, Nat.cast_ofNat]
        rw [hfac]
        exact fejer_pair_zero_lower hM hpos hlt
  -- Conclude: `∑' j, (a (2j) + a (2j+1)) ≥ a 0 + a 1 ≥ (cUnivACUE / M) * m.v1`
  have hpair_nn : ∀ j : ℕ, 0 ≤ a (2 * j) + a (2 * j + 1) := by
    intro j
    rw [ha_pair_int j]
    apply mul_nonneg (by norm_num)
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_prod_mem_quarter m] with p hp
    exact hpk_nn j (p.1 - p.2) (by
      rw [abs_le]; constructor <;> linarith [hp.1.1, hp.1.2, hp.2.1, hp.2.2])
  have hsum_ge0 : a 0 + a 1 ≤ ∑' j : ℕ, (a (2 * j) + a (2 * j + 1)) := by
    have h0 := (ha_even.add ha_odd).le_tsum (i := 0) (fun j _ => hpair_nn j)
    simpa using h0
  have ha01_ge : (cUnivACUE / M) * m.v1 ≤ a 0 + a 1 := by
    rw [ha_pair_int 0]
    have hv1_eq : (cUnivACUE / M) * m.v1 =
        2 * ∫ p : ℝ × ℝ, (cUnivACUE / M) * Real.sin (Real.pi * (p.1 - p.2)) ^ 2 ∂(m.ν.prod m.ν) := by
      unfold UncorrelatedBlockPhaseModel.v1
      rw [blockPhaseVar_eq_double_integral m.ν 1, ← MeasureTheory.integral_const_mul,
        ← MeasureTheory.integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun p => ?_)
      dsimp only
      have hsq : Real.sin (Real.pi * 1 * (p.2 - p.1)) ^ 2 = Real.sin (Real.pi * (p.1 - p.2)) ^ 2 := by
        rw [show Real.pi * 1 * (p.2 - p.1) = -(Real.pi * (p.1 - p.2)) by ring, Real.sin_neg, neg_sq]
      rw [hsq]; ring
    rw [hv1_eq]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    have hint_L : Integrable (fun p : ℝ × ℝ => (cUnivACUE / M) * Real.sin (Real.pi * (p.1 - p.2)) ^ 2)
        (m.ν.prod m.ν) :=
      Integrable.of_bound (by fun_prop : Continuous fun p : ℝ × ℝ =>
        (cUnivACUE / M) * Real.sin (Real.pi * (p.1 - p.2)) ^ 2).aestronglyMeasurable
        (|cUnivACUE / M|) (Eventually.of_forall fun p => by
          rw [Real.norm_eq_abs, abs_mul, abs_pow]
          have hsin2 : |Real.sin (Real.pi * (p.1 - p.2))| ^ 2 ≤ 1 := by
            nlinarith [Real.abs_sin_le_one (Real.pi * (p.1 - p.2)),
              abs_nonneg (Real.sin (Real.pi * (p.1 - p.2)))]
          exact le_trans (mul_le_mul_of_nonneg_left hsin2 (abs_nonneg _)) (by rw [mul_one]))
    have hint_R : Integrable (fun p : ℝ × ℝ => pairKernel 0 (p.1 - p.2)) (m.ν.prod m.ν) := by
      have hc : Continuous (fun p : ℝ × ℝ => pairKernel 0 (p.1 - p.2)) := by
        dsimp only [pairKernel]
        have hc1 : Continuous (fun p : ℝ × ℝ => ∫ α in (0 : ℝ)..1,
            Real.sin (Real.pi * (p.1 - p.2) * α) ^ 2 * Real.cos (Real.pi * ((1 : ℕ) : ℝ) * α)) :=
          intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
            (by fun_prop : Continuous fun q : (ℝ × ℝ) × ℝ =>
              Real.sin (Real.pi * (q.1.1 - q.1.2) * q.2) ^ 2 * Real.cos (Real.pi * ((1 : ℕ) : ℝ) * q.2)) 0 1
        have hc2 : Continuous (fun p : ℝ × ℝ => ∫ α in (0 : ℝ)..1,
            Real.sin (Real.pi * (p.1 - p.2) * α) ^ 2 * Real.cos (Real.pi * ((2 : ℕ) : ℝ) * α)) :=
          intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
            (by fun_prop : Continuous fun q : (ℝ × ℝ) × ℝ =>
              Real.sin (Real.pi * (q.1.1 - q.1.2) * q.2) ^ 2 * Real.cos (Real.pi * ((2 : ℕ) : ℝ) * q.2)) 0 1
        exact (((continuous_const.mul hc1).mul continuous_const).add
          ((continuous_const.mul hc2).mul continuous_const)).neg
      refine Integrable.of_bound hc.aestronglyMeasurable 8 (Eventually.of_forall fun p => ?_)
      rw [Real.norm_eq_abs]
      dsimp only [pairKernel]
      have hi_le : ∀ k : ℕ, |∫ α in (0 : ℝ)..1,
          Real.sin (Real.pi * (p.1 - p.2) * α) ^ 2 * Real.cos (Real.pi * ((k : ℕ) : ℝ) * α)| ≤ 1 := fun k => by
        calc _ ≤ ∫ α in (0 : ℝ)..1, |Real.sin (Real.pi * (p.1 - p.2) * α) ^ 2 * Real.cos (Real.pi * ((k : ℕ) : ℝ) * α)| :=
              intervalIntegral.abs_integral_le_integral_abs zero_le_one
          _ ≤ ∫ _α in (0 : ℝ)..1, (1 : ℝ) := intervalIntegral.integral_mono_on zero_le_one
              ((by fun_prop : Continuous fun α => |Real.sin (Real.pi * (p.1 - p.2) * α) ^ 2 *
                Real.cos (Real.pi * ((k : ℕ) : ℝ) * α)|).intervalIntegrable 0 1)
              intervalIntegrable_const fun α _ => by
                rw [abs_mul, abs_pow]
                have hsin2 : |Real.sin (Real.pi * (p.1 - p.2) * α)| ^ 2 ≤ 1 := by
                  nlinarith [Real.abs_sin_le_one (Real.pi * (p.1 - p.2) * α),
                    abs_nonneg (Real.sin (Real.pi * (p.1 - p.2) * α))]
                exact le_trans (mul_le_mul hsin2 (Real.abs_cos_le_one _)
                  (abs_nonneg _) zero_le_one) (by norm_num)
          _ = 1 := by simp
      have hw_le : ∀ k : ℤ, |1 - fejerWeight M k| ≤ 1 := fun k => by
        rw [abs_of_nonneg (one_sub_fejerWeight_nonneg hM_pos k)]; exact one_sub_fejerWeight_le_one M k
      have hcm1 : |cueModeWeight 1| ≤ 1 := by
        unfold cueModeWeight; simp; rw [abs_le]
        have : 9 < Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
        have h1 : 2 / Real.pi ^ 2 ≤ 2 / 9 := by rw [div_le_div_iff₀ (sq_pos_of_pos Real.pi_pos) (by norm_num)]; linarith
        constructor <;> linarith [show 0 < 2 / Real.pi ^ 2 by positivity]
      have hcm2 : |cueModeWeight 2| ≤ 1 := by unfold cueModeWeight; simp; norm_num
      rw [abs_neg]
      have htri := abs_add_le
        (2 * (1 - fejerWeight M ((2 * 0 + 1 : ℕ) : ℤ)) *
          (∫ α in (0 : ℝ)..1, Real.sin (Real.pi * (p.1 - p.2) * α) ^ 2 * Real.cos (Real.pi * ((2 * 0 + 1 : ℕ) : ℝ) * α)) *
          cueModeWeight (2 * 0 + 1))
        (2 * (1 - fejerWeight M ((2 * 0 + 2 : ℕ) : ℤ)) *
          (∫ α in (0 : ℝ)..1, Real.sin (Real.pi * (p.1 - p.2) * α) ^ 2 * Real.cos (Real.pi * ((2 * 0 + 2 : ℕ) : ℝ) * α)) *
          cueModeWeight (2 * 0 + 2))
      have hA : |2 * (1 - fejerWeight M 1) * (∫ α in (0 : ℝ)..1, Real.sin (Real.pi * (p.1 - p.2) * α) ^ 2 *
          Real.cos (Real.pi * ((1 : ℕ) : ℝ) * α)) * cueModeWeight 1| ≤ 2 := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have h1 := mul_le_mul (hw_le 1) (hi_le 1) (abs_nonneg _) zero_le_one
        have h2 := mul_le_mul h1 hcm1 (abs_nonneg _) (by norm_num)
        linarith
      have hB : |2 * (1 - fejerWeight M 2) * (∫ α in (0 : ℝ)..1, Real.sin (Real.pi * (p.1 - p.2) * α) ^ 2 *
          Real.cos (Real.pi * ((2 : ℕ) : ℝ) * α)) * cueModeWeight 2| ≤ 2 := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have h1 := mul_le_mul (hw_le 2) (hi_le 2) (abs_nonneg _) zero_le_one
        have h2 := mul_le_mul h1 hcm2 (abs_nonneg _) (by norm_num)
        linarith
      simp only [mul_zero, zero_add, Nat.cast_one, Nat.cast_ofNat] at htri hA hB ⊢
      linarith
    refine integral_mono_ae hint_L hint_R ?_
    filter_upwards [ae_prod_mem_quarter m] with p hp
    exact hpk_zero (p.1 - p.2) (by
      rw [abs_le]; constructor <;> linarith [hp.1.1, hp.1.2, hp.2.1, hp.2.2])
  exact le_trans ha01_ge (le_trans hsum_ge0 hpair_eq.symm.le)

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: for any `UncorrelatedBlockPhaseModel` at `M = 2`,
`-⟨(I - K_4) v₁, F_CUE⟩ ≥ (cUnivACUE / 2) * m.v1`. -/
example (m : UncorrelatedBlockPhaseModel) :
    (cUnivACUE / 2) * m.v1 ≤
      -cuePairing (fun t => (fourierEval (((1 : Circle2L2 →L[ℂ] Circle2L2) - fejerOp 2 (by norm_num))
        (v1L2 m)) t).re) :=
  neg_cuePairing_one_sub_fejerOp_v1L2_ge m (by norm_num)

end HardGapBarrier1.AdjointConservation
