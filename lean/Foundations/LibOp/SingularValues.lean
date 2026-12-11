/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
/-
Foundations of `Lib-Op` (`standalone formalization`, Milestone M1):
Singular Values `s_k(T)`, Schmidt Decomposition, Schauder Adjoint Compactness,
`s_k(T†) = s_k(T)`, and Two-Sided Ideal Monotonicity `s_k(A T B) ≤ ‖A‖ ‖B‖ s_k(T)`.

For any compact operator `T : H₁ →L[ℂ] H₂` between complex Hilbert spaces:
1. Proves `T† ∘L T` is compact, positive, and self-adjoint with `‖T† ∘L T‖ = ‖T‖^2`.
2. Defines `singularValue T k := Real.sqrt (spectralVal (T† ∘L T) k) ≥ 0` and proves
   `singularValue T 0 = ‖T‖`, `Antitone (singularValue T)`, and
   `Tendsto (singularValue T) atTop (𝓝 0)`.
3. Proves the Schmidt decomposition `T = ∑_k s_k(T) ⟨u_k, ·⟩ v_k` converging in operator norm
   with exact rank-`N` remainder norm `‖T - schmidtPartialSum T N‖ = singularValue T N`,
   and connects it to the polar decomposition (`|T| u_k = s_k u_k`, `U u_k = v_k`).
4. Proves Hilbert-space Schauder compactness (`IsCompactOperator T → IsCompactOperator T†`),
   the rank-`k` lower bound `s_k(T) ≤ ‖T - F‖`, exact uniqueness from any Schmidt expansion
   (`singularValue_eq_of_schmidt`), adjoint invariance `s_k(T†) = s_k(T)`, and two-sided
   ideal monotonicity `s_k(A ∘L T ∘L B) ≤ ‖A‖ * ‖B‖ * s_k(T)`.
-/
import Foundations.LibOp.CompactSpectral
import Foundations.LibOp.FiniteRank
import Foundations.LibOp.PolarDecomposition

set_option autoImplicit false

namespace Foundations.LibOp

open ContinuousLinearMap InnerProductSpace Filter Topology
open scoped InnerProduct

section SingularValuesCore

variable {H₀ H₁ H₂ H₃ : Type*}
  [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
  [NormedAddCommGroup H₃] [InnerProductSpace ℂ H₃] [CompleteSpace H₃]

/-- If `T : H₁ →L[ℂ] H₂` is compact, then `T† ∘L T : H₁ →L[ℂ] H₁` is compact. -/
theorem isCompactOperator_adjoint_comp_self {T : H₁ →L[ℂ] H₂} (hK : IsCompactOperator T) :
    IsCompactOperator (T† ∘L T) := by
  rw [ContinuousLinearMap.coe_comp]
  exact hK.clm_comp (T†)

/-- C*-identity for operators between two Hilbert spaces: `‖T† ∘L T‖ = ‖T‖ ^ 2`. -/
theorem norm_adjoint_comp_self (T : H₁ →L[ℂ] H₂) : ‖T† ∘L T‖ = ‖T‖ ^ 2 := by
  apply le_antisymm
  · calc ‖T† ∘L T‖ ≤ ‖T†‖ * ‖T‖ := opNorm_comp_le _ _
      _ = ‖T‖ * ‖T‖ := by rw [LinearIsometryEquiv.norm_map]
      _ = ‖T‖ ^ 2 := (sq ‖T‖).symm
  · have hle : ‖T‖ ≤ Real.sqrt ‖T† ∘L T‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x => ?_
      have hsq : ‖T x‖ ^ 2 ≤ ‖T† ∘L T‖ * ‖x‖ ^ 2 := by
        rw [ContinuousLinearMap.apply_norm_sq_eq_inner_adjoint_left T x]
        calc RCLike.re ⟪(T† ∘L T) x, x⟫_ℂ
            ≤ ‖⟪(T† ∘L T) x, x⟫_ℂ‖ := RCLike.re_le_norm _
          _ ≤ ‖(T† ∘L T) x‖ * ‖x‖ := norm_inner_le_norm _ _
          _ ≤ (‖T† ∘L T‖ * ‖x‖) * ‖x‖ :=
              mul_le_mul_of_nonneg_right ((T† ∘L T).le_opNorm x) (norm_nonneg x)
          _ = ‖T† ∘L T‖ * ‖x‖ ^ 2 := by ring
      have hsq' : ‖T x‖ ^ 2 ≤ (Real.sqrt ‖T† ∘L T‖ * ‖x‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (norm_nonneg _)]
        exact hsq
      nlinarith [norm_nonneg (T x), mul_nonneg (Real.sqrt_nonneg ‖T† ∘L T‖) (norm_nonneg x)]
    calc ‖T‖ ^ 2 ≤ (Real.sqrt ‖T† ∘L T‖) ^ 2 := by
          nlinarith [norm_nonneg T, Real.sqrt_nonneg ‖T† ∘L T‖]
      _ = ‖T† ∘L T‖ := Real.sq_sqrt (norm_nonneg _)

/-- The `k`-th singular value `s_k(T) = √(λ_k(T† ∘L T))` of a compact operator `T : H₁ →L[ℂ] H₂`. -/
noncomputable def singularValue (T : H₁ →L[ℂ] H₂) (k : ℕ) : ℝ :=
  Real.sqrt (spectralVal (T† ∘L T) k)

/-- Singular values are nonnegative. -/
theorem singularValue_nonneg (T : H₁ →L[ℂ] H₂) (k : ℕ) : 0 ≤ singularValue T k :=
  Real.sqrt_nonneg _

/-- `s_k(T)^2 = λ_k(T† ∘L T)`. -/
theorem sq_singularValue {T : H₁ →L[ℂ] H₂} (hK : IsCompactOperator T) (k : ℕ) :
    singularValue T k ^ 2 = spectralVal (T† ∘L T) k :=
  Real.sq_sqrt (spectralVal_nonneg_of_isPositive (isCompactOperator_adjoint_comp_self hK)
    (ContinuousLinearMap.isPositive_adjoint_comp_self T) k)

/-- `s_k(T) = 0 ↔ λ_k(T† ∘L T) = 0`. -/
theorem singularValue_eq_zero_iff {T : H₁ →L[ℂ] H₂} (hK : IsCompactOperator T) (k : ℕ) :
    singularValue T k = 0 ↔ spectralVal (T† ∘L T) k = 0 := by
  constructor
  · intro h
    have := sq_singularValue hK k
    rw [h, zero_pow two_ne_zero] at this
    exact this.symm
  · intro h
    simp [singularValue, h]

/-- `s_0(T) = ‖T‖`. -/
theorem singularValue_zero_eq_norm {T : H₁ →L[ℂ] H₂} (hK : IsCompactOperator T) :
    singularValue T 0 = ‖T‖ := by
  rw [singularValue, spectralVal_zero_eq_norm_of_isPositive
    (isCompactOperator_adjoint_comp_self hK) (ContinuousLinearMap.isPositive_adjoint_comp_self T),
    norm_adjoint_comp_self, Real.sqrt_sq (norm_nonneg T)]

/-- The singular values `s_k(T)` are non-increasing. -/
theorem antitone_singularValue {T : H₁ →L[ℂ] H₂} (hK : IsCompactOperator T) :
    Antitone (singularValue T) := fun _ _ hij =>
  Real.sqrt_le_sqrt (antitone_spectralVal_of_isPositive (isCompactOperator_adjoint_comp_self hK)
    (ContinuousLinearMap.isPositive_adjoint_comp_self T) hij)

/-- The singular values `s_k(T)` converge to `0` as `k → ∞`. -/
theorem tendsto_singularValue_zero {T : H₁ →L[ℂ] H₂} (hK : IsCompactOperator T) :
    Tendsto (singularValue T) atTop (𝓝 0) := by
  have hlim := tendsto_spectralVal_zero (isCompactOperator_adjoint_comp_self hK)
    (ContinuousLinearMap.isPositive_adjoint_comp_self T).isSymmetric
  change Tendsto (Real.sqrt ∘ spectralVal (T† ∘L T)) atTop (𝓝 0)
  simpa using (Real.continuous_sqrt.tendsto 0).comp hlim

/-! ### Schmidt Decomposition -/

/-- Right singular vector `u_k ∈ H₁` (eigenvector of `T† ∘L T`). -/
noncomputable def schmidtRightVec (T : H₁ →L[ℂ] H₂) (k : ℕ) : H₁ :=
  spectralVec (T† ∘L T) k

/-- Left singular vector `v_k ∈ H₂` (`v_k = s_k⁻¹ T u_k` when `s_k ≠ 0`, else `0`). -/
noncomputable def schmidtLeftVec (T : H₁ →L[ℂ] H₂) (k : ℕ) : H₂ :=
  if singularValue T k = 0 then 0 else ((singularValue T k : ℂ)⁻¹) • T (schmidtRightVec T k)

/-- The `N`-th Schmidt partial sum `∑_{k < N} s_k(T) ⟨u_k, ·⟩ v_k`. -/
noncomputable def schmidtPartialSum (T : H₁ →L[ℂ] H₂) (N : ℕ) : H₁ →L[ℂ] H₂ :=
  ∑ k ∈ Finset.range N,
    (singularValue T k : ℂ) • rankOne ℂ (schmidtLeftVec T k) (schmidtRightVec T k)

/-- `u_k = 0 ↔ s_k(T) = 0`. -/
theorem schmidtRightVec_eq_zero_iff {T : H₁ →L[ℂ] H₂} (hK : IsCompactOperator T) (k : ℕ) :
    schmidtRightVec T k = 0 ↔ singularValue T k = 0 := by
  rw [schmidtRightVec, spectralVec_eq_zero_iff (isCompactOperator_adjoint_comp_self hK)
    (ContinuousLinearMap.isPositive_adjoint_comp_self T).isSymmetric,
    singularValue_eq_zero_iff hK]

/-- If `s_k(T) ≠ 0`, then `‖u_k‖ = 1`. -/
theorem norm_schmidtRightVec_of_ne_zero {T : H₁ →L[ℂ] H₂} (hK : IsCompactOperator T)
    {k : ℕ} (hk : singularValue T k ≠ 0) :
    ‖schmidtRightVec T k‖ = 1 :=
  norm_spectralVec_of_ne_zero (isCompactOperator_adjoint_comp_self hK)
    (ContinuousLinearMap.isPositive_adjoint_comp_self T).isSymmetric
    (mt (singularValue_eq_zero_iff hK k).mpr hk)

/-- Distinct right singular vectors are pairwise orthogonal. -/
theorem inner_schmidtRightVec_eq_zero_of_ne {T : H₁ →L[ℂ] H₂} (hK : IsCompactOperator T)
    {j k : ℕ} (hjk : j ≠ k) :
    ⟪schmidtRightVec T j, schmidtRightVec T k⟫_ℂ = 0 :=
  inner_spectralVec_eq_zero_of_ne (isCompactOperator_adjoint_comp_self hK)
    (ContinuousLinearMap.isPositive_adjoint_comp_self T).isSymmetric hjk

/-- `T u_k = s_k(T) v_k` for all `k`. -/
theorem apply_schmidtRightVec {T : H₁ →L[ℂ] H₂} (hK : IsCompactOperator T) (k : ℕ) :
    T (schmidtRightVec T k) = (singularValue T k : ℂ) • schmidtLeftVec T k := by
  by_cases hs : singularValue T k = 0
  · rw [(schmidtRightVec_eq_zero_iff hK k).mpr hs, map_zero, hs]
    simp
  · simp only [schmidtLeftVec, ite_eq_right hs, smul_smul]
    rw [mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hs), one_smul]

/-- `(T†) v_k = s_k(T) u_k` for all `k`. -/
theorem adjoint_apply_schmidtLeftVec {T : H₁ →L[ℂ] H₂} (hK : IsCompactOperator T) (k : ℕ) :
    (T†) (schmidtLeftVec T k) = (singularValue T k : ℂ) • schmidtRightVec T k := by
  by_cases hs : singularValue T k = 0
  · rw [schmidtLeftVec, ite_eq_left hs, map_zero, hs, Complex.ofReal_zero, zero_smul]
  · simp only [schmidtLeftVec, ite_eq_right hs, map_smul]
    change (singularValue T k : ℂ)⁻¹ • (T† ∘L T) (schmidtRightVec T k) = _
    have heig : (T† ∘L T) (schmidtRightVec T k) =
        (spectralVal (T† ∘L T) k : ℂ) • schmidtRightVec T k :=
      apply_spectralVec (isCompactOperator_adjoint_comp_self hK)
        (ContinuousLinearMap.isPositive_adjoint_comp_self T).isSymmetric k
    rw [heig, ← sq_singularValue hK k, smul_smul]
    push_cast
    rw [sq, ← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hs), one_mul]

/-- If `s_k(T) ≠ 0`, then `‖v_k‖ = 1`. -/
theorem norm_schmidtLeftVec_of_ne_zero {T : H₁ →L[ℂ] H₂} (hK : IsCompactOperator T)
    {k : ℕ} (hk : singularValue T k ≠ 0) :
    ‖schmidtLeftVec T k‖ = 1 := by
  have hTu : ‖T (schmidtRightVec T k)‖ = singularValue T k := by
    have heig : (T† ∘L T) (schmidtRightVec T k) =
        (spectralVal (T† ∘L T) k : ℂ) • schmidtRightVec T k :=
      apply_spectralVec (isCompactOperator_adjoint_comp_self hK)
        (ContinuousLinearMap.isPositive_adjoint_comp_self T).isSymmetric k
    have hsq : ‖T (schmidtRightVec T k)‖ ^ 2 = singularValue T k ^ 2 := by
      rw [ContinuousLinearMap.apply_norm_sq_eq_inner_adjoint_left T (schmidtRightVec T k),
        heig, inner_smul_left, Complex.conj_ofReal, inner_self_eq_norm_sq_to_K,
        norm_schmidtRightVec_of_ne_zero hK hk, ← sq_singularValue hK k]
      simp [-Complex.ofReal_pow]
    nlinarith [norm_nonneg (T (schmidtRightVec T k)), singularValue_nonneg T k]
  simp only [schmidtLeftVec, ite_eq_right hk, norm_smul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (singularValue_nonneg T k), hTu]
  exact inv_mul_cancel₀ hk

/-- `v_k = 0 ↔ s_k(T) = 0`. -/
theorem schmidtLeftVec_eq_zero_iff {T : H₁ →L[ℂ] H₂} (hK : IsCompactOperator T) (k : ℕ) :
    schmidtLeftVec T k = 0 ↔ singularValue T k = 0 := by
  constructor
  · intro hv
    by_contra hs
    have h1 := norm_schmidtLeftVec_of_ne_zero hK hs
    simp [hv] at h1
  · intro hs
    simp [schmidtLeftVec, hs]

/-- Distinct left singular vectors are pairwise orthogonal. -/
theorem inner_schmidtLeftVec_eq_zero_of_ne {T : H₁ →L[ℂ] H₂} (hK : IsCompactOperator T)
    {j k : ℕ} (hjk : j ≠ k) :
    ⟪schmidtLeftVec T j, schmidtLeftVec T k⟫_ℂ = 0 := by
  by_cases hj : singularValue T j = 0
  · simp [schmidtLeftVec, hj]
  · by_cases hk : singularValue T k = 0
    · simp [schmidtLeftVec, hk]
    · simp only [schmidtLeftVec, ite_eq_right hj, ite_eq_right hk,
        inner_smul_left, inner_smul_right]
      have heig : (T† ∘L T) (schmidtRightVec T j) =
          (spectralVal (T† ∘L T) j : ℂ) • schmidtRightVec T j :=
        apply_spectralVec (isCompactOperator_adjoint_comp_self hK)
          (ContinuousLinearMap.isPositive_adjoint_comp_self T).isSymmetric j
      have hTT : ⟪T (schmidtRightVec T j), T (schmidtRightVec T k)⟫_ℂ = 0 := by
        rw [← adjoint_inner_left]
        change ⟪(T† ∘L T) (schmidtRightVec T j), schmidtRightVec T k⟫_ℂ = 0
        rw [heig, inner_smul_left, inner_schmidtRightVec_eq_zero_of_ne hK hjk, mul_zero]
      rw [hTT, mul_zero, mul_zero]

/-- On `{k // singularValue T k ≠ 0}`, the right singular vectors `{u_k}` are orthonormal. -/
theorem orthonormal_schmidtRightVec_support {T : H₁ →L[ℂ] H₂} (hK : IsCompactOperator T) :
    Orthonormal ℂ (fun k : {k : ℕ // singularValue T k ≠ 0} => schmidtRightVec T k.1) := by
  rw [orthonormal_iff_ite]
  intro i j
  by_cases hij : i = j
  · subst hij
    simp only [ite_true, inner_self_eq_norm_sq_to_K, norm_schmidtRightVec_of_ne_zero hK i.2]
    simp
  · simp only [ite_eq_right hij]
    exact inner_schmidtRightVec_eq_zero_of_ne hK (fun h => hij (Subtype.ext h))

/-- On `{k // singularValue T k ≠ 0}`, the left singular vectors `{v_k}` are orthonormal. -/
theorem orthonormal_schmidtLeftVec_support {T : H₁ →L[ℂ] H₂} (hK : IsCompactOperator T) :
    Orthonormal ℂ (fun k : {k : ℕ // singularValue T k ≠ 0} => schmidtLeftVec T k.1) := by
  rw [orthonormal_iff_ite]
  intro i j
  by_cases hij : i = j
  · subst hij
    simp only [ite_true, inner_self_eq_norm_sq_to_K, norm_schmidtLeftVec_of_ne_zero hK i.2]
    simp
  · simp only [ite_eq_right hij]
    exact inner_schmidtLeftVec_eq_zero_of_ne hK (fun h => hij (Subtype.ext h))

/-- Polar–Schmidt compatibility: `|T| u_k = s_k(T) u_k`. -/
theorem absOp_apply_schmidtRightVec {T : H₁ →L[ℂ] H₂} (hK : IsCompactOperator T) (k : ℕ) :
    absOp T (schmidtRightVec T k) = (singularValue T k : ℂ) • schmidtRightVec T k := by
  by_cases hs : singularValue T k = 0
  · rw [(schmidtRightVec_eq_zero_iff hK k).mpr hs, map_zero, hs, Complex.ofReal_zero, zero_smul]
  · have hA : (absOp T - (singularValue T k : ℂ) • ContinuousLinearMap.id ℂ H₁)
        (schmidtRightVec T k) = 0 := by
      have hcomp : absOp T (absOp T (schmidtRightVec T k)) =
          (singularValue T k : ℂ) • ((singularValue T k : ℂ) • schmidtRightVec T k) := by
        change (absOp T ∘L absOp T) (schmidtRightVec T k) = _
        have heig : (T† ∘L T) (schmidtRightVec T k) =
            (spectralVal (T† ∘L T) k : ℂ) • schmidtRightVec T k :=
          apply_spectralVec (isCompactOperator_adjoint_comp_self hK)
            (ContinuousLinearMap.isPositive_adjoint_comp_self T).isSymmetric k
        rw [absOp_comp_absOp, heig, ← sq_singularValue hK k, smul_smul]
        push_cast
        rw [sq]
      set w := (absOp T - (singularValue T k : ℂ) • ContinuousLinearMap.id ℂ H₁)
        (schmidtRightVec T k)
      have hmul : (absOp T + (singularValue T k : ℂ) • ContinuousLinearMap.id ℂ H₁) w = 0 := by
        simp only [w, add_apply, sub_apply, smul_apply, id_apply, map_sub, map_smul, hcomp]
        rw [smul_add]
        abel
      have hinner : RCLike.re ⟪absOp T w, w⟫_ℂ + singularValue T k * ‖w‖ ^ 2 = 0 := by
        have h0 : ⟪(absOp T + (singularValue T k : ℂ) • ContinuousLinearMap.id ℂ H₁) w, w⟫_ℂ = 0 := by
          rw [hmul, inner_zero_left]
        have hre := congrArg RCLike.re h0
        simp only [add_apply, smul_apply, id_apply, inner_add_left, inner_smul_left,
          Complex.conj_ofReal, map_add, map_zero, RCLike.re_to_complex,
          Complex.re_ofReal_mul] at hre
        have hww : (⟪w, w⟫_ℂ).re = ‖w‖ ^ 2 := by
          simpa using (inner_self_eq_norm_sq (𝕜 := ℂ) w)
        rw [hww] at hre
        exact hre
      have hpos : 0 < singularValue T k := lt_of_le_of_ne (singularValue_nonneg T k) (Ne.symm hs)
      have hnn := (absOp_isPositive T).re_inner_nonneg_left w
      have hwsq0 : ‖w‖ ^ 2 = 0 := by
        by_contra hne
        have hsq_pos : 0 < ‖w‖ ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hne)
        linarith [mul_pos hpos hsq_pos]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hwsq0)
    simpa [sub_eq_zero] using hA

/-- Polar–Schmidt compatibility: `U u_k = v_k` whenever `s_k(T) ≠ 0`. -/
theorem polarPartialIsometry_apply_schmidtRightVec {T : H₁ →L[ℂ] H₂} (hK : IsCompactOperator T)
    {k : ℕ} (hk : singularValue T k ≠ 0) :
    polarPartialIsometry T (schmidtRightVec T k) = schmidtLeftVec T k := by
  have h1 : (polarPartialIsometry T ∘L absOp T) (schmidtRightVec T k) = T (schmidtRightVec T k) :=
    congrArg (fun A : H₁ →L[ℂ] H₂ => A (schmidtRightVec T k)) (polarPartialIsometry_comp_absOp T)
  rw [comp_apply, absOp_apply_schmidtRightVec hK k, map_smul, apply_schmidtRightVec hK k] at h1
  exact smul_right_injective H₂ (Complex.ofReal_ne_zero.mpr hk) h1

/-- Exact operator-norm error of the `N`-th Schmidt partial sum:
`‖T - ∑_{k < N} s_k(T) rankOne v_k u_k‖ = s_N(T)`. -/
theorem norm_sub_schmidtPartialSum {T : H₁ →L[ℂ] H₂} (hK : IsCompactOperator T) (N : ℕ) :
    ‖T - schmidtPartialSum T N‖ = singularValue T N := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (singularValue_nonneg T N) fun x => ?_
    set p : H₁ := ∑ k ∈ Finset.range N, ⟪schmidtRightVec T k, x⟫_ℂ • schmidtRightVec T k
    set y : H₁ := x - p
    have hsub : (T - schmidtPartialSum T N) x = T y := by
      simp only [sub_apply, schmidtPartialSum, FunLike.coe_sum, Finset.sum_apply, smul_apply,
        rankOne_apply, y, p, map_sub, map_sum, map_smul]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [apply_schmidtRightVec hK k, smul_comm]
    have horth_k : ∀ k ∈ Finset.range N, ⟪schmidtRightVec T k, y⟫_ℂ = 0 := by
      intro k hk
      simp only [y, p, inner_sub_right, inner_sum, inner_smul_right]
      have hterm : ∑ i ∈ Finset.range N,
          ⟪schmidtRightVec T i, x⟫_ℂ * ⟪schmidtRightVec T k, schmidtRightVec T i⟫_ℂ =
          ⟪schmidtRightVec T k, x⟫_ℂ := by
        rw [Finset.sum_eq_single k]
        · by_cases hs : singularValue T k = 0
          · rw [(schmidtRightVec_eq_zero_iff hK k).mpr hs, inner_zero_left, zero_mul]
          · rw [inner_self_eq_norm_sq_to_K, norm_schmidtRightVec_of_ne_zero hK hs]
            simp
        · intro i _ hik
          rw [inner_schmidtRightVec_eq_zero_of_ne hK hik.symm, mul_zero]
        · intro hnot; exact absurd hk hnot
      rw [hterm, sub_self]
    have hy_le : ‖y‖ ≤ ‖x‖ := by
      have horth_yp : ⟪y, p⟫_ℂ = 0 := by
        simp only [p, inner_sum, inner_smul_right]
        refine Finset.sum_eq_zero fun k hk => ?_
        have hyk : ⟪y, schmidtRightVec T k⟫_ℂ = 0 := by
          rw [← inner_conj_symm, horth_k k hk, map_zero]
        rw [hyk, mul_zero]
      have hpy := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero y p horth_yp
      simp only [← sq, y, sub_add_cancel] at hpy
      nlinarith [sq_nonneg ‖p‖, norm_nonneg (x - p), norm_nonneg x]
    have hrem : spectralRemainder (T† ∘L T) N y = (T† ∘L T) y := by
      rw [spectralRemainder_eq_sub_partialSum, sub_apply]
      have hP0 : spectralPartialSum (T† ∘L T) N y = 0 := by
        simp only [spectralPartialSum, FunLike.coe_sum, Finset.sum_apply, smul_apply, rankOne_apply]
        refine Finset.sum_eq_zero fun k hk => ?_
        have h0 := horth_k k hk
        change ⟪spectralVec (T† ∘L T) k, y⟫_ℂ = 0 at h0
        rw [h0, zero_smul, smul_zero]
      rw [hP0, sub_zero]
    rw [hsub]
    have hsq : ‖T y‖ ^ 2 ≤ (singularValue T N * ‖x‖) ^ 2 := by
      rw [ContinuousLinearMap.apply_norm_sq_eq_inner_adjoint_left T y, ← hrem]
      calc RCLike.re ⟪spectralRemainder (T† ∘L T) N y, y⟫_ℂ
          ≤ ‖⟪spectralRemainder (T† ∘L T) N y, y⟫_ℂ‖ := RCLike.re_le_norm _
        _ ≤ ‖spectralRemainder (T† ∘L T) N y‖ * ‖y‖ := norm_inner_le_norm _ _
        _ ≤ (‖spectralRemainder (T† ∘L T) N‖ * ‖y‖) * ‖y‖ :=
            mul_le_mul_of_nonneg_right ((spectralRemainder (T† ∘L T) N).le_opNorm y) (norm_nonneg y)
        _ = singularValue T N ^ 2 * ‖y‖ ^ 2 := by
            rw [← spectralVal_eq_norm_remainder_of_isPositive
              (isCompactOperator_adjoint_comp_self hK)
              (ContinuousLinearMap.isPositive_adjoint_comp_self T) N,
              ← sq_singularValue hK N]
            ring
        _ ≤ singularValue T N ^ 2 * ‖x‖ ^ 2 := by gcongr
        _ = (singularValue T N * ‖x‖) ^ 2 := (mul_pow _ _ 2).symm
    nlinarith [norm_nonneg (T y), mul_nonneg (singularValue_nonneg T N) (norm_nonneg x)]
  · by_cases hs : singularValue T N = 0
    · rw [hs]; exact norm_nonneg _
    · have hS0 : schmidtPartialSum T N (schmidtRightVec T N) = 0 := by
        simp only [schmidtPartialSum, FunLike.coe_sum, Finset.sum_apply, smul_apply, rankOne_apply]
        refine Finset.sum_eq_zero fun k hk => ?_
        rw [inner_schmidtRightVec_eq_zero_of_ne hK (Finset.mem_range.mp hk).ne, zero_smul, smul_zero]
      have h1 := (T - schmidtPartialSum T N).le_opNorm (schmidtRightVec T N)
      rw [sub_apply, hS0, sub_zero, apply_schmidtRightVec hK N, norm_smul,
        Complex.norm_real, Real.norm_of_nonneg (singularValue_nonneg T N),
        norm_schmidtLeftVec_of_ne_zero hK hs, norm_schmidtRightVec_of_ne_zero hK hs,
        mul_one, mul_one] at h1
      exact h1

/-- **Operator-norm convergence of the Schmidt expansion:**
`∑_{k < N} s_k(T) ⟨u_k, ·⟩ v_k → T` in operator norm as `N → ∞`. -/
theorem tendsto_schmidtPartialSum {T : H₁ →L[ℂ] H₂} (hK : IsCompactOperator T) :
    Tendsto (schmidtPartialSum T) atTop (𝓝 T) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hnorm : (fun N => ‖schmidtPartialSum T N - T‖) = singularValue T := by
    ext N
    rw [norm_sub_rev, norm_sub_schmidtPartialSum hK N]
  rw [hnorm]
  exact tendsto_singularValue_zero hK

/-- **Bundled Schmidt Decomposition Theorem** for any compact operator `T : H₁ →L[ℂ] H₂`. -/
theorem schmidt_decomposition {T : H₁ →L[ℂ] H₂} (hK : IsCompactOperator T) :
    ∃ (u : ℕ → H₁) (v : ℕ → H₂),
      Orthonormal ℂ (fun k : {k : ℕ // singularValue T k ≠ 0} => u k.1) ∧
      Orthonormal ℂ (fun k : {k : ℕ // singularValue T k ≠ 0} => v k.1) ∧
      (∀ k, T (u k) = (singularValue T k : ℂ) • v k) ∧
      (∀ k, (T†) (v k) = (singularValue T k : ℂ) • u k) ∧
      (∀ N, ‖T - ∑ k ∈ Finset.range N, (singularValue T k : ℂ) • rankOne ℂ (v k) (u k)‖ =
        singularValue T N) ∧
      Tendsto (fun N => ∑ k ∈ Finset.range N, (singularValue T k : ℂ) • rankOne ℂ (v k) (u k))
        atTop (𝓝 T) :=
  ⟨schmidtRightVec T, schmidtLeftVec T,
    orthonormal_schmidtRightVec_support hK,
    orthonormal_schmidtLeftVec_support hK,
    apply_schmidtRightVec hK,
    adjoint_apply_schmidtLeftVec hK,
    norm_sub_schmidtPartialSum hK,
    tendsto_schmidtPartialSum hK⟩

theorem hasRankLe_schmidtPartialSum (T : H₁ →L[ℂ] H₂) (k : ℕ) :
    HasRankLe (schmidtPartialSum T k) k := by
  simpa [schmidtPartialSum] using
    hasRankLe_finset_sum_rankOne (Finset.range k) (fun i => (singularValue T i : ℂ))
      (schmidtLeftVec T) (schmidtRightVec T)

/-- **Schauder's Theorem (Hilbert space):** the adjoint `T†` of a compact operator `T` is compact. -/
theorem isCompactOperator_adjoint {T : H₁ →L[ℂ] H₂} (hK : IsCompactOperator T) :
    IsCompactOperator (T†) := by
  let adj : (H₁ →L[ℂ] H₂) ≃ₗᵢ⋆[ℂ] (H₂ →L[ℂ] H₁) := ContinuousLinearMap.adjoint
  have hlim : Tendsto (fun N => (schmidtPartialSum T N)†) atTop (𝓝 (T†)) :=
    (adj.continuous.tendsto T).comp (tendsto_schmidtPartialSum hK)
  refine isCompactOperator_of_tendsto hlim (Filter.Eventually.of_forall fun N => ?_)
  exact ((hasRankLe_schmidtPartialSum T N).adjoint).isCompactOperator

/-- Fundamental rank-`k` lower bound: `s_k(T) ≤ ‖T - F‖` for every operator `F` of rank `≤ k`. -/
theorem singularValue_le_norm_sub_of_hasRankLe {T F : H₁ →L[ℂ] H₂}
    (hK : IsCompactOperator T) {k : ℕ} (hF : HasRankLe F k) :
    singularValue T k ≤ ‖T - F‖ := by
  by_cases hs : singularValue T k = 0
  · rw [hs]; exact norm_nonneg _
  · have hpos : ∀ i : Fin (k + 1), singularValue T i.1 ≠ 0 := fun i h => by
      have hle : singularValue T k ≤ singularValue T i.1 :=
        antitone_singularValue hK (Nat.le_of_lt_succ i.2)
      rw [h] at hle
      exact hs (le_antisymm hle (singularValue_nonneg T k))
    have hu : Orthonormal ℂ (fun i : Fin (k + 1) => schmidtRightVec T i.1) := by
      rw [orthonormal_iff_ite]
      intro i j
      by_cases hij : i = j
      · subst hij
        simp only [ite_true, inner_self_eq_norm_sq_to_K, norm_schmidtRightVec_of_ne_zero hK (hpos i)]
        simp
      · simp only [ite_eq_right hij]
        exact inner_schmidtRightVec_eq_zero_of_ne hK (fun h => hij (Fin.ext h))
    have hv : Orthonormal ℂ (fun i : Fin (k + 1) => schmidtLeftVec T i.1) := by
      rw [orthonormal_iff_ite]
      intro i j
      by_cases hij : i = j
      · subst hij
        simp only [ite_true, inner_self_eq_norm_sq_to_K, norm_schmidtLeftVec_of_ne_zero hK (hpos i)]
        simp
      · simp only [ite_eq_right hij]
        exact inner_schmidtLeftVec_eq_zero_of_ne hK (fun h => hij (Fin.ext h))
    exact lower_bound_of_orthonormal_singular hF hu hv
      (fun i => apply_schmidtRightVec hK i.1)
      (fun i => antitone_singularValue hK (Nat.le_of_lt_succ i.2))
      (singularValue_nonneg T k)

/-- **Uniqueness of Singular Values:** any antitone nonnegative sequence `σ` realizing a Schmidt
expansion of `T` (with orthonormal vectors on `{k | σ k ≠ 0}` and rank-`k` error `≤ σ k`) equals
`singularValue T`. -/
theorem singularValue_eq_of_schmidt {T : H₁ →L[ℂ] H₂} (hK : IsCompactOperator T)
    {σ : ℕ → ℝ} {u : ℕ → H₁} {v : ℕ → H₂}
    (hσ_nn : ∀ k, 0 ≤ σ k) (hσ_anti : Antitone σ)
    (hu : Orthonormal ℂ (fun k : {k : ℕ // σ k ≠ 0} => u k.1))
    (hv : Orthonormal ℂ (fun k : {k : ℕ // σ k ≠ 0} => v k.1))
    (hT : ∀ k, T (u k) = (σ k : ℂ) • v k)
    (herr : ∀ k, ‖T - ∑ i ∈ Finset.range k, (σ i : ℂ) • rankOne ℂ (v i) (u i)‖ ≤ σ k) :
    ∀ k, singularValue T k = σ k := by
  intro k
  apply le_antisymm
  · have hrank : HasRankLe (∑ i ∈ Finset.range k, (σ i : ℂ) • rankOne ℂ (v i) (u i)) k := by
      simpa using hasRankLe_finset_sum_rankOne (Finset.range k) (fun i => (σ i : ℂ)) v u
    exact (singularValue_le_norm_sub_of_hasRankLe hK hrank).trans (herr k)
  · by_cases hσk : σ k = 0
    · rw [hσk]; exact singularValue_nonneg T k
    · have hpos : ∀ i : Fin (k + 1), σ i.1 ≠ 0 := fun i h => by
        have hle : σ k ≤ σ i.1 := hσ_anti (Nat.le_of_lt_succ i.2)
        rw [h] at hle
        exact hσk (le_antisymm hle (hσ_nn k))
      have hu' : Orthonormal ℂ (fun i : Fin (k + 1) => u i.1) := by
        have hinj : Function.Injective (fun i : Fin (k + 1) => (⟨i.1, hpos i⟩ : {n : ℕ // σ n ≠ 0})) :=
          fun a b h => Fin.ext (congrArg Subtype.val h)
        exact hu.comp _ hinj
      have hv' : Orthonormal ℂ (fun i : Fin (k + 1) => v i.1) := by
        have hinj : Function.Injective (fun i : Fin (k + 1) => (⟨i.1, hpos i⟩ : {n : ℕ // σ n ≠ 0})) :=
          fun a b h => Fin.ext (congrArg Subtype.val h)
        exact hv.comp _ hinj
      have hlb := lower_bound_of_orthonormal_singular (hasRankLe_schmidtPartialSum T k) hu' hv'
        (fun i => hT i.1) (fun i => hσ_anti (Nat.le_of_lt_succ i.2)) (hσ_nn k)
      rwa [norm_sub_schmidtPartialSum hK k] at hlb

private theorem singularValue_adjoint_le {T : H₁ →L[ℂ] H₂} (hK : IsCompactOperator T) (k : ℕ) :
    singularValue (T†) k ≤ singularValue T k := by
  have hrank : HasRankLe ((schmidtPartialSum T k)†) k :=
    (hasRankLe_schmidtPartialSum T k).adjoint
  calc singularValue (T†) k
      ≤ ‖T† - (schmidtPartialSum T k)†‖ :=
        singularValue_le_norm_sub_of_hasRankLe (isCompactOperator_adjoint hK) hrank
    _ = ‖(T - schmidtPartialSum T k)†‖ := by rw [map_sub]
    _ = ‖T - schmidtPartialSum T k‖ := LinearIsometryEquiv.norm_map _ _
    _ = singularValue T k := norm_sub_schmidtPartialSum hK k

/-- **Adjoint invariance of singular values:** `s_k(T†) = s_k(T)`. -/
theorem singularValue_adjoint {T : H₁ →L[ℂ] H₂} (hK : IsCompactOperator T) (k : ℕ) :
    singularValue (T†) k = singularValue T k := by
  refine le_antisymm (singularValue_adjoint_le hK k) ?_
  have h2 := singularValue_adjoint_le (isCompactOperator_adjoint hK) k
  rwa [adjoint_adjoint] at h2

/-- **Two-sided ideal monotonicity:** `s_k(A ∘L T ∘L B) ≤ ‖A‖ * ‖B‖ * s_k(T)` for any bounded
`A : H₂ →L[ℂ] H₃`, `B : H₀ →L[ℂ] H₁` and compact `T : H₁ →L[ℂ] H₂`. -/
theorem singularValue_comp_le {T : H₁ →L[ℂ] H₂} (hK : IsCompactOperator T)
    (A : H₂ →L[ℂ] H₃) (B : H₀ →L[ℂ] H₁) (k : ℕ) :
    singularValue (A ∘L T ∘L B) k ≤ ‖A‖ * ‖B‖ * singularValue T k := by
  have hK_ATB : IsCompactOperator (A ∘L T ∘L B) := by
    rw [ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_comp]
    exact (hK.comp_clm B).clm_comp A
  have hrank : HasRankLe (A ∘L schmidtPartialSum T k ∘L B) k :=
    ((hasRankLe_schmidtPartialSum T k).comp_right B).comp_left A
  have hsub : A ∘L T ∘L B - A ∘L schmidtPartialSum T k ∘L B =
      A ∘L (T - schmidtPartialSum T k) ∘L B := by
    ext x; simp
  calc singularValue (A ∘L T ∘L B) k
      ≤ ‖A ∘L T ∘L B - A ∘L schmidtPartialSum T k ∘L B‖ :=
        singularValue_le_norm_sub_of_hasRankLe hK_ATB hrank
    _ = ‖A ∘L (T - schmidtPartialSum T k) ∘L B‖ := by rw [hsub]
    _ ≤ ‖A‖ * ‖(T - schmidtPartialSum T k) ∘L B‖ := opNorm_comp_le _ _
    _ ≤ ‖A‖ * (‖T - schmidtPartialSum T k‖ * ‖B‖) :=
        mul_le_mul_of_nonneg_left (opNorm_comp_le _ _) (norm_nonneg A)
    _ = ‖A‖ * ‖B‖ * singularValue T k := by
        rw [norm_sub_schmidtPartialSum hK k]; ring

end SingularValuesCore

/-! ### Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: on `ℂ`, `(2 : ℂ) • id` is compact with `singularValue = 2` at `k = 0`
and obeys `s_0(T†) = s_0(T)`. -/
example :
    singularValue ((2 : ℂ) • ContinuousLinearMap.id ℂ ℂ) 0 = 2 ∧
      singularValue (((2 : ℂ) • ContinuousLinearMap.id ℂ ℂ)†) 0 = 2 := by
  have hK : IsCompactOperator ((2 : ℂ) • ContinuousLinearMap.id ℂ ℂ) :=
    isCompactOperator_of_locallyCompactSpace_dom _
  have h0 : singularValue ((2 : ℂ) • ContinuousLinearMap.id ℂ ℂ) 0 = 2 := by
    rw [singularValue_zero_eq_norm hK, norm_smul]
    simp
  exact ⟨h0, by rw [singularValue_adjoint hK 0, h0]⟩

end Foundations.LibOp
