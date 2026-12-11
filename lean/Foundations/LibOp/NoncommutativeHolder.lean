/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
/-
Foundations of `Lib-Op` (`standalone formalization`, Milestone M2):
Noncommutative Hölder Inequality for Schatten–von Neumann Classes `S_p(ℋ)`.

Proves the full infinite-dimensional Noncommutative Hölder Inequality on complex Hilbert spaces
atop `HoloInterpolation.lean`:
1. **2-Factor Finite-Rank Trace Hölder (`norm_opTrace_comp_le_of_hasRankLe`):**
   `‖opTrace (A ∘L B)‖ ≤ ‖A‖_p * ‖B‖_q` for `p⁻¹ + q⁻¹ = 1`, `1 < p, q`.
2. **3-Factor Finite-Rank Trace Hölder (`norm_opTrace_comp_comp_le_of_hasRankLe`):**
   `‖opTrace (W ∘L A ∘L B)‖ ≤ ‖W‖_{r'} * ‖A‖_p * ‖B‖_q` for `r'⁻¹ + p⁻¹ + q⁻¹ = 1`.
3. **Full Infinite-Dimensional Noncommutative Hölder (`IsSchatten.comp_holder`,
   `schattenNorm_comp_holder`):** for all `1 ≤ p, q, r` with `p⁻¹ + q⁻¹ = r⁻¹`,
   `A ∈ S_p`, `B ∈ S_q` imply `A ∘L B ∈ S_r` and `‖A ∘L B‖_r ≤ ‖A‖_p * ‖B‖_q`,
   plus the `S_p`–`S_q` trace duality corollary `norm_opTrace_comp_le_schattenNorm_mul`.
-/
import Foundations.LibOp.HoloInterpolation

set_option autoImplicit false

namespace Foundations.LibOp

open ContinuousLinearMap InnerProductSpace Filter Topology
open scoped InnerProduct

section NoncommutativeHolderCore

variable {H₁ H₂ H₃ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
  [NormedAddCommGroup H₃] [InnerProductSpace ℂ H₃] [CompleteSpace H₃]

/-! ### Exponential-Sum Expansions for 2-Factor & 3-Factor Traces -/

private lemma opTrace_comp_holoSchmidtOp_eq_exp_sum {A : H₂ →L[ℂ] H₁} {B : H₁ →L[ℂ] H₂}
    (M₁ M₂ : ℕ) (α β : ℝ) (z : ℂ) :
    opTrace (holoSchmidtOp A M₁ α z ∘L holoSchmidtOp B M₂ β (1 - z)) =
      ∑ p ∈ activeIdx A M₁ ×ˢ activeIdx B M₂,
        (Complex.exp ((β * Real.log (singularValue B p.2) : ℝ) : ℂ) *
            ⟪schmidtRightVec B p.2, schmidtLeftVec A p.1⟫_ℂ *
            ⟪schmidtRightVec A p.1, schmidtLeftVec B p.2⟫_ℂ) *
          Complex.exp (z * ((α * Real.log (singularValue A p.1) -
            β * Real.log (singularValue B p.2) : ℝ) : ℂ)) := by
  have hcomp_eq : holoSchmidtOp A M₁ α z ∘L holoSchmidtOp B M₂ β (1 - z) =
      ∑ p ∈ activeIdx A M₁ ×ˢ activeIdx B M₂,
        ((Complex.exp ((β * Real.log (singularValue B p.2) : ℝ) : ℂ) *
            ⟪schmidtRightVec A p.1, schmidtLeftVec B p.2⟫_ℂ) *
          Complex.exp (z * ((α * Real.log (singularValue A p.1) -
            β * Real.log (singularValue B p.2) : ℝ) : ℂ))) •
          rankOne ℂ (schmidtLeftVec A p.1) (schmidtRightVec B p.2) := by
    ext x
    simp only [holoSchmidtOp, comp_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply,
      rankOne_apply, map_sum, map_smul, Finset.sum_product, Finset.smul_sum]
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [smul_smul]
    congr 1
    have hexp : Complex.exp (z * ((α * Real.log (singularValue A i) : ℝ) : ℂ)) *
        Complex.exp ((1 - z) * ((β * Real.log (singularValue B j) : ℝ) : ℂ)) =
        Complex.exp ((β * Real.log (singularValue B j) : ℝ) : ℂ) *
          Complex.exp (z * ((α * Real.log (singularValue A i) -
            β * Real.log (singularValue B j) : ℝ) : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1; push_cast; ring
    have hmul : Complex.exp ((1 - z) * ((β * Real.log (singularValue B j) : ℝ) : ℂ)) *
          (⟪schmidtRightVec B j, x⟫_ℂ *
            (Complex.exp (z * ((α * Real.log (singularValue A i) : ℝ) : ℂ)) *
              ⟪schmidtRightVec A i, schmidtLeftVec B j⟫_ℂ)) =
        (Complex.exp (z * ((α * Real.log (singularValue A i) : ℝ) : ℂ)) *
            Complex.exp ((1 - z) * ((β * Real.log (singularValue B j) : ℝ) : ℂ))) *
          (⟪schmidtRightVec A i, schmidtLeftVec B j⟫_ℂ * ⟪schmidtRightVec B j, x⟫_ℂ) := by ring
    rw [hmul, hexp]; ring
  rw [hcomp_eq, opTrace_finset_sum _ _ fun p _ => ((hasRankLe_rankOne _ _).smul _).isSchatten zero_lt_one]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [opTrace_smul ((hasRankLe_rankOne _ _).isSchatten zero_lt_one), opTrace_rankOne]
  ring

private lemma opTrace_comp_comp_holoSchmidtOp_eq_exp_sum
    {W : H₃ →L[ℂ] H₁} {A : H₂ →L[ℂ] H₃} {B : H₁ →L[ℂ] H₂}
    (M₀ M₁ M₂ : ℕ) (γ α β : ℝ) (z : ℂ) :
    opTrace (holoSchmidtOp W M₀ γ (1 - z) ∘L holoSchmidtOp A M₁ α z ∘L
        holoSchmidtOp B M₂ β (1 - z)) =
      ∑ p ∈ (activeIdx W M₀ ×ˢ activeIdx A M₁) ×ˢ activeIdx B M₂,
        (Complex.exp (((γ * Real.log (singularValue W p.1.1) +
              β * Real.log (singularValue B p.2) : ℝ) : ℂ)) *
            ⟪schmidtRightVec B p.2, schmidtLeftVec W p.1.1⟫_ℂ *
            ⟪schmidtRightVec W p.1.1, schmidtLeftVec A p.1.2⟫_ℂ *
            ⟪schmidtRightVec A p.1.2, schmidtLeftVec B p.2⟫_ℂ) *
          Complex.exp (z * ((α * Real.log (singularValue A p.1.2) -
            γ * Real.log (singularValue W p.1.1) -
            β * Real.log (singularValue B p.2) : ℝ) : ℂ)) := by
  have hcomp_eq : holoSchmidtOp W M₀ γ (1 - z) ∘L holoSchmidtOp A M₁ α z ∘L
        holoSchmidtOp B M₂ β (1 - z) =
      ∑ p ∈ (activeIdx W M₀ ×ˢ activeIdx A M₁) ×ˢ activeIdx B M₂,
        ((Complex.exp (((γ * Real.log (singularValue W p.1.1) +
              β * Real.log (singularValue B p.2) : ℝ) : ℂ)) *
            ⟪schmidtRightVec W p.1.1, schmidtLeftVec A p.1.2⟫_ℂ *
            ⟪schmidtRightVec A p.1.2, schmidtLeftVec B p.2⟫_ℂ) *
          Complex.exp (z * ((α * Real.log (singularValue A p.1.2) -
            γ * Real.log (singularValue W p.1.1) -
            β * Real.log (singularValue B p.2) : ℝ) : ℂ))) •
          rankOne ℂ (schmidtLeftVec W p.1.1) (schmidtRightVec B p.2) := by
    ext x
    simp only [holoSchmidtOp, comp_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply,
      rankOne_apply, map_sum, map_smul, Finset.sum_product, Finset.smul_sum]
    conv_lhs => arg 2; ext k; rw [Finset.sum_comm]
    conv_lhs => rw [Finset.sum_comm]
    conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => ?_
    simp only [smul_smul]
    congr 1
    have hexp : Complex.exp ((1 - z) * ((γ * Real.log (singularValue W i) : ℝ) : ℂ)) *
        Complex.exp (z * ((α * Real.log (singularValue A j) : ℝ) : ℂ)) *
        Complex.exp ((1 - z) * ((β * Real.log (singularValue B k) : ℝ) : ℂ)) =
        Complex.exp (((γ * Real.log (singularValue W i) +
            β * Real.log (singularValue B k) : ℝ) : ℂ)) *
          Complex.exp (z * ((α * Real.log (singularValue A j) -
            γ * Real.log (singularValue W i) -
            β * Real.log (singularValue B k) : ℝ) : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 1; push_cast; ring
    have hmul : Complex.exp ((1 - z) * ((β * Real.log (singularValue B k) : ℝ) : ℂ)) *
        (⟪schmidtRightVec B k, x⟫_ℂ *
          (Complex.exp (z * ((α * Real.log (singularValue A j) : ℝ) : ℂ)) *
            (⟪schmidtRightVec A j, schmidtLeftVec B k⟫_ℂ *
              (Complex.exp ((1 - z) * ((γ * Real.log (singularValue W i) : ℝ) : ℂ)) *
                ⟪schmidtRightVec W i, schmidtLeftVec A j⟫_ℂ)))) =
        (Complex.exp ((1 - z) * ((γ * Real.log (singularValue W i) : ℝ) : ℂ)) *
          Complex.exp (z * ((α * Real.log (singularValue A j) : ℝ) : ℂ)) *
          Complex.exp ((1 - z) * ((β * Real.log (singularValue B k) : ℝ) : ℂ))) *
          (⟪schmidtRightVec W i, schmidtLeftVec A j⟫_ℂ *
            ⟪schmidtRightVec A j, schmidtLeftVec B k⟫_ℂ * ⟪schmidtRightVec B k, x⟫_ℂ) := by ring
    rw [hmul, hexp]; ring
  rw [hcomp_eq, opTrace_finset_sum _ _ fun p _ => ((hasRankLe_rankOne _ _).smul _).isSchatten zero_lt_one]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [opTrace_smul ((hasRankLe_rankOne _ _).isSchatten zero_lt_one), opTrace_rankOne]
  ring

/-! ### Step 1: 2-Factor Finite-Rank Trace Hölder Inequality -/

private theorem norm_opTrace_comp_le_of_hasRankLe {A : H₂ →L[ℂ] H₁} {B : H₁ →L[ℂ] H₂}
    {M₁ M₂ : ℕ} (hA : HasRankLe A M₁) (hB : HasRankLe B M₂)
    {p q : ℝ} (hp : 1 < p) (hq : 1 < q) (hpq : p⁻¹ + q⁻¹ = 1) :
    ‖opTrace (A ∘L B)‖ ≤ schattenNorm p A * schattenNorm q B := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hAp := hA.isSchatten hp0
  have hBq := hB.isSchatten hq0
  by_cases hA0 : A = 0
  · subst hA0; simp [schattenNorm_zero hp0]
  by_cases hB0 : B = 0
  · subst hB0; simp [schattenNorm_zero hq0]
  have hnA : 0 < schattenNorm p A := lt_of_lt_of_le (norm_pos_iff.mpr hA0) (norm_le_schattenNorm hp0 hAp)
  have hnB : 0 < schattenNorm q B := lt_of_lt_of_le (norm_pos_iff.mpr hB0) (norm_le_schattenNorm hq0 hBq)
  let A' : H₂ →L[ℂ] H₁ := ((schattenNorm p A : ℂ)⁻¹) • A
  let B' : H₁ →L[ℂ] H₂ := ((schattenNorm q B : ℂ)⁻¹) • B
  have hA'_rank : HasRankLe A' M₁ := hA.smul _
  have hB'_rank : HasRankLe B' M₂ := hB.smul _
  have hA'_norm : schattenNorm p A' = 1 := by
    rw [schattenNorm_smul hp0 hA.isCompactOperator, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg hnA.le, inv_mul_cancel₀ hnA.ne']
  have hB'_norm : schattenNorm q B' = 1 := by
    rw [schattenNorm_smul hq0 hB.isCompactOperator, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg hnB.le, inv_mul_cancel₀ hnB.ne']
  have hA'_sum : ∑ k ∈ activeIdx A' M₁, singularValue A' k ^ p ≤ 1 := by
    have h1 := (hA'_rank.isSchatten hp0).2.sum_le_tsum (activeIdx A' M₁)
      fun k _ => Real.rpow_nonneg (singularValue_nonneg A' k) p
    rwa [← schattenNorm_rpow hp0 A', hA'_norm, Real.one_rpow] at h1
  have hB'_sum : ∑ k ∈ activeIdx B' M₂, singularValue B' k ^ q ≤ 1 := by
    have h1 := (hB'_rank.isSchatten hq0).2.sum_le_tsum (activeIdx B' M₂)
      fun k _ => Real.rpow_nonneg (singularValue_nonneg B' k) q
    rwa [← schattenNorm_rpow hq0 B', hB'_norm, Real.one_rpow] at h1
  have hunit : ‖opTrace (A' ∘L B')‖ ≤ 1 := by
    have heval : opTrace (A' ∘L B') =
        opTrace (holoSchmidtOp A' M₁ p (p⁻¹ : ℂ) ∘L holoSchmidtOp B' M₂ q (1 - (p⁻¹ : ℂ))) := by
      have h1 : holoSchmidtOp A' M₁ p (p⁻¹ : ℂ) = A' := by
        rw [show (p⁻¹ : ℂ) = ((p⁻¹ : ℝ) : ℂ) by simp,
          holoSchmidtOp_eq_schmidtPartialSum A' M₁ (mul_inv_cancel₀ hp0.ne'),
          schmidtPartialSum_eq_self_of_hasRankLe hA'_rank]
      have h2 : holoSchmidtOp B' M₂ q (1 - (p⁻¹ : ℂ)) = B' := by
        have hsub : (1 : ℂ) - (p⁻¹ : ℂ) = ((q⁻¹ : ℝ) : ℂ) := by
          have : (1 : ℝ) - p⁻¹ = q⁻¹ := by linarith
          rw [← this]; simp
        rw [hsub, holoSchmidtOp_eq_schmidtPartialSum B' M₂ (mul_inv_cancel₀ hq0.ne'),
          schmidtPartialSum_eq_self_of_hasRankLe hB'_rank]
      rw [h1, h2]
    rw [heval, opTrace_comp_holoSchmidtOp_eq_exp_sum M₁ M₂ p q (p⁻¹ : ℂ)]
    refine norm_le_of_vertical_strip_exp_sum _ _ _ (fun z hz => ?_) (fun z hz => ?_)
      (by simp [inv_nonneg.mpr hp0.le]) (by simp [inv_le_one_of_one_le₀ hp.le])
    · rw [← opTrace_comp_holoSchmidtOp_eq_exp_sum M₁ M₂ p q z]
      have hA_op : ‖holoSchmidtOp A' M₁ p z‖ ≤ 1 :=
        norm_holoSchmidtOp_le_one hA'_rank.isCompactOperator M₁ p hz
      have hB_tc : IsTraceClass (holoSchmidtOp B' M₂ q (1 - z)) :=
        (hasRankLe_finset_sum_rankOne _ _ _ _).isSchatten zero_lt_one
      have hB_tr : traceNorm (holoSchmidtOp B' M₂ q (1 - z)) ≤ 1 :=
        (traceNorm_holoSchmidtOp_le hB'_rank.isCompactOperator M₂ q (by simp [hz])).trans hB'_sum
      calc ‖opTrace (holoSchmidtOp A' M₁ p z ∘L holoSchmidtOp B' M₂ q (1 - z))‖
          ≤ traceNorm (holoSchmidtOp A' M₁ p z ∘L holoSchmidtOp B' M₂ q (1 - z)) :=
            norm_opTrace_le_traceNorm (hB_tc.comp_left _)
        _ ≤ ‖holoSchmidtOp A' M₁ p z‖ * traceNorm (holoSchmidtOp B' M₂ q (1 - z)) :=
            schattenNorm_comp_left_le zero_lt_one hB_tc _
        _ ≤ 1 * 1 := mul_le_mul hA_op hB_tr (traceNorm_nonneg _) zero_le_one
        _ = 1 := mul_one 1
    · rw [← opTrace_comp_holoSchmidtOp_eq_exp_sum M₁ M₂ p q z]
      have hA_tc : IsTraceClass (holoSchmidtOp A' M₁ p z) :=
        (hasRankLe_finset_sum_rankOne _ _ _ _).isSchatten zero_lt_one
      have hA_tr : traceNorm (holoSchmidtOp A' M₁ p z) ≤ 1 :=
        (traceNorm_holoSchmidtOp_le hA'_rank.isCompactOperator M₁ p hz).trans hA'_sum
      have hB_op : ‖holoSchmidtOp B' M₂ q (1 - z)‖ ≤ 1 :=
        norm_holoSchmidtOp_le_one hB'_rank.isCompactOperator M₂ q (by simp [hz])
      calc ‖opTrace (holoSchmidtOp A' M₁ p z ∘L holoSchmidtOp B' M₂ q (1 - z))‖
          ≤ traceNorm (holoSchmidtOp A' M₁ p z ∘L holoSchmidtOp B' M₂ q (1 - z)) :=
            norm_opTrace_le_traceNorm (hA_tc.comp_right _)
        _ ≤ ‖holoSchmidtOp B' M₂ q (1 - z)‖ * traceNorm (holoSchmidtOp A' M₁ p z) :=
            schattenNorm_comp_right_le zero_lt_one hA_tc _
        _ ≤ 1 * 1 := mul_le_mul hB_op hA_tr (traceNorm_nonneg _) zero_le_one
        _ = 1 := mul_one 1
  have hscale : A' ∘L B' = ((schattenNorm p A : ℂ)⁻¹ * (schattenNorm q B : ℂ)⁻¹) • (A ∘L B) := by
    ext x; simp [A', B', smul_smul, mul_comm]
  rw [hscale, opTrace_smul ((hB.comp_left A).isSchatten zero_lt_one), norm_mul, norm_mul,
    norm_inv, norm_inv, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg hnA.le, Real.norm_of_nonneg hnB.le] at hunit
  have hprod_pos : 0 < schattenNorm p A * schattenNorm q B := mul_pos hnA hnB
  calc ‖opTrace (A ∘L B)‖
      = (schattenNorm p A * schattenNorm q B) *
          ((schattenNorm p A)⁻¹ * (schattenNorm q B)⁻¹ * ‖opTrace (A ∘L B)‖) := by
        field_simp [hnA.ne', hnB.ne']
    _ ≤ (schattenNorm p A * schattenNorm q B) * 1 := mul_le_mul_of_nonneg_left hunit hprod_pos.le
    _ = schattenNorm p A * schattenNorm q B := mul_one _

/-! ### Step 2: 3-Factor Finite-Rank Trace Hölder Inequality -/

private theorem norm_opTrace_comp_comp_le_of_hasRankLe
    {W : H₃ →L[ℂ] H₁} {A : H₂ →L[ℂ] H₃} {B : H₁ →L[ℂ] H₂}
    {M₀ M₁ M₂ : ℕ} (hW : HasRankLe W M₀) (hA : HasRankLe A M₁) (hB : HasRankLe B M₂)
    {r' p q : ℝ} (hr' : 1 < r') (hp : 1 < p) (hq : 1 < q)
    (hexp : r'⁻¹ + p⁻¹ + q⁻¹ = 1) :
    ‖opTrace (W ∘L A ∘L B)‖ ≤ schattenNorm r' W * schattenNorm p A * schattenNorm q B := by
  have hr'0 : 0 < r' := by linarith
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  by_cases hW0 : W = 0
  · subst hW0; simp [schattenNorm_zero hr'0]
  by_cases hA0 : A = 0
  · subst hA0; simp [schattenNorm_zero hp0]
  by_cases hB0 : B = 0
  · subst hB0; simp [schattenNorm_zero hq0]
  have hnW : 0 < schattenNorm r' W :=
    lt_of_lt_of_le (norm_pos_iff.mpr hW0) (norm_le_schattenNorm hr'0 (hW.isSchatten hr'0))
  have hnA : 0 < schattenNorm p A :=
    lt_of_lt_of_le (norm_pos_iff.mpr hA0) (norm_le_schattenNorm hp0 (hA.isSchatten hp0))
  have hnB : 0 < schattenNorm q B :=
    lt_of_lt_of_le (norm_pos_iff.mpr hB0) (norm_le_schattenNorm hq0 (hB.isSchatten hq0))
  let W' : H₃ →L[ℂ] H₁ := ((schattenNorm r' W : ℂ)⁻¹) • W
  let A' : H₂ →L[ℂ] H₃ := ((schattenNorm p A : ℂ)⁻¹) • A
  let B' : H₁ →L[ℂ] H₂ := ((schattenNorm q B : ℂ)⁻¹) • B
  have hW'_rank : HasRankLe W' M₀ := hW.smul _
  have hA'_rank : HasRankLe A' M₁ := hA.smul _
  have hB'_rank : HasRankLe B' M₂ := hB.smul _
  have hW'_norm : schattenNorm r' W' = 1 := by
    rw [schattenNorm_smul hr'0 hW.isCompactOperator, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg hnW.le, inv_mul_cancel₀ hnW.ne']
  have hA'_norm : schattenNorm p A' = 1 := by
    rw [schattenNorm_smul hp0 hA.isCompactOperator, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg hnA.le, inv_mul_cancel₀ hnA.ne']
  have hB'_norm : schattenNorm q B' = 1 := by
    rw [schattenNorm_smul hq0 hB.isCompactOperator, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg hnB.le, inv_mul_cancel₀ hnB.ne']
  have hW'_sum : ∑ k ∈ activeIdx W' M₀, singularValue W' k ^ r' ≤ 1 := by
    have h1 := (hW'_rank.isSchatten hr'0).2.sum_le_tsum (activeIdx W' M₀)
      fun k _ => Real.rpow_nonneg (singularValue_nonneg W' k) r'
    rwa [← schattenNorm_rpow hr'0 W', hW'_norm, Real.one_rpow] at h1
  have hA'_sum : ∑ k ∈ activeIdx A' M₁, singularValue A' k ^ p ≤ 1 := by
    have h1 := (hA'_rank.isSchatten hp0).2.sum_le_tsum (activeIdx A' M₁)
      fun k _ => Real.rpow_nonneg (singularValue_nonneg A' k) p
    rwa [← schattenNorm_rpow hp0 A', hA'_norm, Real.one_rpow] at h1
  have hB'_sum : ∑ k ∈ activeIdx B' M₂, singularValue B' k ^ q ≤ 1 := by
    have h1 := (hB'_rank.isSchatten hq0).2.sum_le_tsum (activeIdx B' M₂)
      fun k _ => Real.rpow_nonneg (singularValue_nonneg B' k) q
    rwa [← schattenNorm_rpow hq0 B', hB'_norm, Real.one_rpow] at h1
  have h1p : 0 < 1 - p⁻¹ := by
    have : p⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp; linarith
  let θW : ℝ := r'⁻¹ / (1 - p⁻¹)
  let θB : ℝ := q⁻¹ / (1 - p⁻¹)
  have hθW_pos : 0 < θW := div_pos (inv_pos.mpr hr'0) h1p
  have hθB_pos : 0 < θB := div_pos (inv_pos.mpr hq0) h1p
  have hθ_sum : θW + θB = 1 := by
    dsimp only [θW, θB]; rw [← add_div, show r'⁻¹ + q⁻¹ = 1 - p⁻¹ by linarith, div_self h1p.ne']
  let sW : ℝ := θW⁻¹
  let sB : ℝ := θB⁻¹
  have hsW_gt : 1 < sW := (one_lt_inv₀ hθW_pos).mpr (by linarith)
  have hsB_gt : 1 < sB := (one_lt_inv₀ hθB_pos).mpr (by linarith)
  have hs_conj : sW⁻¹ + sB⁻¹ = 1 := by simp [sW, sB, hθ_sum]
  let γ : ℝ := r' * θW
  let β : ℝ := q * θB
  have hγ_pos : 0 < γ := mul_pos hr'0 hθW_pos
  have hβ_pos : 0 < β := mul_pos hq0 hθB_pos
  have hunit : ‖opTrace (W' ∘L A' ∘L B')‖ ≤ 1 := by
    have heval : opTrace (W' ∘L A' ∘L B') =
        opTrace (holoSchmidtOp W' M₀ γ (1 - (p⁻¹ : ℂ)) ∘L
          holoSchmidtOp A' M₁ p (p⁻¹ : ℂ) ∘L
          holoSchmidtOp B' M₂ β (1 - (p⁻¹ : ℂ))) := by
      have h1 : holoSchmidtOp A' M₁ p (p⁻¹ : ℂ) = A' := by
        rw [show (p⁻¹ : ℂ) = ((p⁻¹ : ℝ) : ℂ) by simp,
          holoSchmidtOp_eq_schmidtPartialSum A' M₁ (mul_inv_cancel₀ hp0.ne'),
          schmidtPartialSum_eq_self_of_hasRankLe hA'_rank]
      have h2 : holoSchmidtOp W' M₀ γ (1 - (p⁻¹ : ℂ)) = W' := by
        have hmul : γ * (1 - p⁻¹) = 1 := by dsimp only [γ, θW]; field_simp [h1p.ne', hr'0.ne']
        rw [show (1 : ℂ) - (p⁻¹ : ℂ) = ((1 - p⁻¹ : ℝ) : ℂ) by simp,
          holoSchmidtOp_eq_schmidtPartialSum W' M₀ hmul,
          schmidtPartialSum_eq_self_of_hasRankLe hW'_rank]
      have h3 : holoSchmidtOp B' M₂ β (1 - (p⁻¹ : ℂ)) = B' := by
        have hmul : β * (1 - p⁻¹) = 1 := by dsimp only [β, θB]; field_simp [h1p.ne', hq0.ne']
        rw [show (1 : ℂ) - (p⁻¹ : ℂ) = ((1 - p⁻¹ : ℝ) : ℂ) by simp,
          holoSchmidtOp_eq_schmidtPartialSum B' M₂ hmul,
          schmidtPartialSum_eq_self_of_hasRankLe hB'_rank]
      rw [h1, h2, h3]
    rw [heval, opTrace_comp_comp_holoSchmidtOp_eq_exp_sum M₀ M₁ M₂ γ p β (p⁻¹ : ℂ)]
    refine norm_le_of_vertical_strip_exp_sum _ _ _ (fun z hz => ?_) (fun z hz => ?_)
      (by simp [inv_nonneg.mpr hp0.le]) (by simp [inv_le_one_of_one_le₀ hp.le])
    · rw [← opTrace_comp_comp_holoSchmidtOp_eq_exp_sum M₀ M₁ M₂ γ p β z]
      have h1z_re : (1 - z).re = 1 := by simp [hz]
      have hA_op : ‖holoSchmidtOp A' M₁ p z‖ ≤ 1 :=
        norm_holoSchmidtOp_le_one hA'_rank.isCompactOperator M₁ p hz
      have hW_sW : schattenNorm sW (holoSchmidtOp W' M₀ γ (1 - z)) ≤ 1 := by
        have h1 := schattenNorm_holoSchmidtOp_le hW'_rank.isCompactOperator M₀ hγ_pos
          (by linarith : 0 < sW) (by linarith : 0 < (1 - z).re)
        have hexpW : sW * (γ * (1 - z).re) = r' := by
          rw [h1z_re, mul_one]; dsimp only [sW, γ]; field_simp [hθW_pos.ne']
        rw [hexpW] at h1
        exact h1.trans (Real.rpow_le_one (Finset.sum_nonneg fun k _ =>
          Real.rpow_nonneg (singularValue_nonneg W' k) r') hW'_sum (inv_nonneg.mpr (by linarith)))
      have hB_sB : schattenNorm sB (holoSchmidtOp B' M₂ β (1 - z)) ≤ 1 := by
        have h1 := schattenNorm_holoSchmidtOp_le hB'_rank.isCompactOperator M₂ hβ_pos
          (by linarith : 0 < sB) (by linarith : 0 < (1 - z).re)
        have hexpB : sB * (β * (1 - z).re) = q := by
          rw [h1z_re, mul_one]; dsimp only [sB, β]; field_simp [hθB_pos.ne']
        rw [hexpB] at h1
        exact h1.trans (Real.rpow_le_one (Finset.sum_nonneg fun k _ =>
          Real.rpow_nonneg (singularValue_nonneg B' k) q) hB'_sum (inv_nonneg.mpr (by linarith)))
      have hW_rank : HasRankLe (holoSchmidtOp W' M₀ γ (1 - z)) (activeIdx W' M₀).card :=
        hasRankLe_finset_sum_rankOne _ _ _ _
      have hB_rank : HasRankLe (holoSchmidtOp B' M₂ β (1 - z)) (activeIdx B' M₂).card :=
        hasRankLe_finset_sum_rankOne _ _ _ _
      have hWA_rank : HasRankLe (holoSchmidtOp W' M₀ γ (1 - z) ∘L holoSchmidtOp A' M₁ p z)
          (activeIdx W' M₀).card := hW_rank.comp_right _
      rw [← ContinuousLinearMap.comp_assoc]
      calc ‖opTrace ((holoSchmidtOp W' M₀ γ (1 - z) ∘L holoSchmidtOp A' M₁ p z) ∘L
              holoSchmidtOp B' M₂ β (1 - z))‖
          ≤ schattenNorm sW (holoSchmidtOp W' M₀ γ (1 - z) ∘L holoSchmidtOp A' M₁ p z) *
              schattenNorm sB (holoSchmidtOp B' M₂ β (1 - z)) :=
            norm_opTrace_comp_le_of_hasRankLe hWA_rank hB_rank hsW_gt hsB_gt hs_conj
        _ ≤ (‖holoSchmidtOp A' M₁ p z‖ * schattenNorm sW (holoSchmidtOp W' M₀ γ (1 - z))) *
              schattenNorm sB (holoSchmidtOp B' M₂ β (1 - z)) :=
            mul_le_mul_of_nonneg_right
              (schattenNorm_comp_right_le (by linarith) (hW_rank.isSchatten (by linarith)) _)
              (schattenNorm_nonneg sB _)
        _ ≤ (1 * 1) * 1 := by
            have h1 : ‖holoSchmidtOp A' M₁ p z‖ * schattenNorm sW (holoSchmidtOp W' M₀ γ (1 - z)) ≤ 1 * 1 :=
              mul_le_mul hA_op hW_sW (schattenNorm_nonneg sW _) zero_le_one
            exact mul_le_mul h1 hB_sB (schattenNorm_nonneg sB _) (by norm_num)
        _ = 1 := by norm_num
    · rw [← opTrace_comp_comp_holoSchmidtOp_eq_exp_sum M₀ M₁ M₂ γ p β z]
      have hW_op : ‖holoSchmidtOp W' M₀ γ (1 - z)‖ ≤ 1 :=
        norm_holoSchmidtOp_le_one hW'_rank.isCompactOperator M₀ γ (by simp [hz])
      have hB_op : ‖holoSchmidtOp B' M₂ β (1 - z)‖ ≤ 1 :=
        norm_holoSchmidtOp_le_one hB'_rank.isCompactOperator M₂ β (by simp [hz])
      have hA_tc : IsTraceClass (holoSchmidtOp A' M₁ p z) :=
        (hasRankLe_finset_sum_rankOne _ _ _ _).isSchatten zero_lt_one
      have hA_tr : traceNorm (holoSchmidtOp A' M₁ p z) ≤ 1 :=
        (traceNorm_holoSchmidtOp_le hA'_rank.isCompactOperator M₁ p hz).trans hA'_sum
      calc ‖opTrace (holoSchmidtOp W' M₀ γ (1 - z) ∘L holoSchmidtOp A' M₁ p z ∘L
              holoSchmidtOp B' M₂ β (1 - z))‖
          ≤ traceNorm (holoSchmidtOp W' M₀ γ (1 - z) ∘L holoSchmidtOp A' M₁ p z ∘L
              holoSchmidtOp B' M₂ β (1 - z)) :=
            norm_opTrace_le_traceNorm (hA_tc.comp_two_sided zero_lt_one _ _)
        _ ≤ ‖holoSchmidtOp W' M₀ γ (1 - z)‖ * ‖holoSchmidtOp B' M₂ β (1 - z)‖ *
              traceNorm (holoSchmidtOp A' M₁ p z) :=
            schattenNorm_comp_le zero_lt_one hA_tc _ _
        _ ≤ 1 * 1 * 1 := by
            have hWB : ‖holoSchmidtOp W' M₀ γ (1 - z)‖ * ‖holoSchmidtOp B' M₂ β (1 - z)‖ ≤ 1 * 1 :=
              mul_le_mul hW_op hB_op (norm_nonneg _) zero_le_one
            exact mul_le_mul hWB hA_tr (traceNorm_nonneg _) (by norm_num)
        _ = 1 := by norm_num
  have hscale : W' ∘L A' ∘L B' =
      ((schattenNorm r' W : ℂ)⁻¹ * (schattenNorm p A : ℂ)⁻¹ * (schattenNorm q B : ℂ)⁻¹) •
        (W ∘L A ∘L B) := by
    ext x; simp [W', A', B', smul_smul]; ring_nf
  rw [hscale, opTrace_smul (((hB.comp_left A).comp_left W).isSchatten zero_lt_one),
    norm_mul, norm_mul, norm_mul, norm_inv, norm_inv, norm_inv,
    Complex.norm_real, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg hnW.le, Real.norm_of_nonneg hnA.le, Real.norm_of_nonneg hnB.le] at hunit
  have hprod_pos : 0 < schattenNorm r' W * schattenNorm p A * schattenNorm q B :=
    mul_pos (mul_pos hnW hnA) hnB
  calc ‖opTrace (W ∘L A ∘L B)‖
      = (schattenNorm r' W * schattenNorm p A * schattenNorm q B) *
          ((schattenNorm r' W)⁻¹ * (schattenNorm p A)⁻¹ * (schattenNorm q B)⁻¹ *
            ‖opTrace (W ∘L A ∘L B)‖) := by
        field_simp [hnW.ne', hnA.ne', hnB.ne']
    _ ≤ (schattenNorm r' W * schattenNorm p A * schattenNorm q B) * 1 :=
        mul_le_mul_of_nonneg_left hunit hprod_pos.le
    _ = schattenNorm r' W * schattenNorm p A * schattenNorm q B := mul_one _

/-! ### Step 3: Sharp Dual Witness & Full Infinite-Dimensional Noncommutative Hölder -/

/-- Dual-pairing identity for a finite-rank operator `T` (`HasRankLe T M`) and `r > 1`:
`W = (holoSchmidtOp T M (r - 1) 1)†` has `‖W‖_{r'} ≤ ‖T‖_r^{r/r'}` and `opTrace (W ∘L T) = ‖T‖_r^r`. -/
private theorem exists_dual_witness_of_hasRankLe {T : H₁ →L[ℂ] H₃} {M : ℕ} (hT : HasRankLe T M)
    {r r' : ℝ} (hr : 1 < r) (hr' : 1 < r') (hrr' : r⁻¹ + r'⁻¹ = 1) :
    ∃ W : H₃ →L[ℂ] H₁, HasRankLe W (activeIdx T M).card ∧
      schattenNorm r' W ≤ schattenNorm r T ^ (r / r') ∧
      opTrace (W ∘L T) = ((schattenNorm r T ^ r : ℝ) : ℂ) := by
  have hr0 : 0 < r := by linarith
  have hr'0 : 0 < r' := by linarith
  have hT_K : IsCompactOperator T := hT.isCompactOperator
  let W : H₃ →L[ℂ] H₁ := (holoSchmidtOp T M (r - 1) 1)†
  have hW_rank : HasRankLe W (activeIdx T M).card := (hasRankLe_finset_sum_rankOne _ _ _ _).adjoint
  have hW_eq : W = ∑ k ∈ activeIdx T M,
      ((singularValue T k ^ (r - 1) : ℝ) : ℂ) •
        rankOne ℂ (schmidtRightVec T k) (schmidtLeftVec T k) := by
    dsimp only [W, holoSchmidtOp]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hpos : 0 < singularValue T k :=
      lt_of_le_of_ne (singularValue_nonneg T k) (Ne.symm (Finset.mem_filter.mp hk).2)
    rw [map_smulₛₗ, InnerProductSpace.adjoint_rankOne, one_mul, ← Complex.ofReal_exp,
      Complex.conj_ofReal, Real.rpow_def_of_pos hpos, mul_comm (r - 1)]
  have hW_norm : schattenNorm r' W ≤ schattenNorm r T ^ (r / r') := by
    have hH_K : IsCompactOperator (holoSchmidtOp T M (r - 1) 1) :=
      (hasRankLe_finset_sum_rankOne _ _ _ _).isCompactOperator
    dsimp only [W]
    rw [schattenNorm_adjoint hH_K]
    have h1 := schattenNorm_holoSchmidtOp_le hT_K M (by linarith : 0 < r - 1) hr'0
      (by simp : (0 : ℝ) < (1 : ℂ).re)
    have hmul : r' * ((r - 1) * (1 : ℂ).re) = r := by
      simp only [Complex.one_re, mul_one]
      have h1' : r' * (1 - r⁻¹) = 1 := by
        have : 1 - r⁻¹ = r'⁻¹ := by linarith
        rw [this, mul_inv_cancel₀ hr'0.ne']
      have h2' : r * (1 - r⁻¹) = r - 1 := by field_simp [hr0.ne']
      have h3' : r' * (r - 1) = r * (r' * (1 - r⁻¹)) := by rw [← h2']; ring
      rw [h3', h1', mul_one]
    rw [hmul] at h1
    have hsum_le : ∑ k ∈ activeIdx T M, singularValue T k ^ r ≤ schattenNorm r T ^ r := by
      rw [schattenNorm_rpow hr0 T]
      exact (hT.isSchatten hr0).2.sum_le_tsum (activeIdx T M)
        fun k _ => Real.rpow_nonneg (singularValue_nonneg T k) r
    calc schattenNorm r' (holoSchmidtOp T M (r - 1) 1)
        ≤ (∑ k ∈ activeIdx T M, singularValue T k ^ r) ^ r'⁻¹ := h1
      _ ≤ (schattenNorm r T ^ r) ^ r'⁻¹ :=
          Real.rpow_le_rpow (Finset.sum_nonneg fun k _ => Real.rpow_nonneg (singularValue_nonneg T k) r)
            hsum_le (inv_nonneg.mpr hr'0.le)
      _ = schattenNorm r T ^ (r / r') := by
          rw [← Real.rpow_mul (schattenNorm_nonneg r T), div_eq_mul_inv]
  have hWT : W ∘L T = ∑ k ∈ activeIdx T M,
      ((singularValue T k ^ r : ℝ) : ℂ) •
        rankOne ℂ (schmidtRightVec T k) (schmidtRightVec T k) := by
    ext x
    have hT_eq : T = schmidtPartialSum T M := (schmidtPartialSum_eq_self_of_hasRankLe hT).symm
    rw [comp_apply]
    conv_lhs => rw [hT_eq]
    conv_lhs => arg 1; rw [hW_eq]
    simp only [schmidtPartialSum, FunLike.coe_sum, Finset.sum_apply, smul_apply,
      rankOne_apply, map_sum, map_smul, Finset.smul_sum]
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkM : k < M := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
    have hsk_ne : singularValue T k ≠ 0 := (Finset.mem_filter.mp hk).2
    have hsk_pos : 0 < singularValue T k := lt_of_le_of_ne (singularValue_nonneg T k) (Ne.symm hsk_ne)
    rw [Finset.sum_eq_single k]
    · rw [inner_self_eq_norm_sq_to_K, norm_schmidtLeftVec_of_ne_zero hT_K hsk_ne]
      simp only [RCLike.ofReal_one, one_pow, mul_one, smul_smul]
      congr 1
      have hpow : singularValue T k ^ (r - 1) * singularValue T k = singularValue T k ^ r := by
        rw [← Real.rpow_add_one hsk_pos.ne', sub_add_cancel]
      rw [← hpow, Complex.ofReal_mul]; ring
    · intro j _ hjk
      rw [inner_schmidtLeftVec_eq_zero_of_ne hT_K hjk.symm]; simp
    · intro hnot; exact absurd (Finset.mem_range.mpr hkM) hnot
  have htr : opTrace (W ∘L T) = ((schattenNorm r T ^ r : ℝ) : ℂ) := by
    rw [hWT, opTrace_finset_sum _ _ fun k _ => ((hasRankLe_rankOne _ _).smul _).isSchatten zero_lt_one,
      schattenNorm_rpow hr0 T, tsum_eq_sum (s := activeIdx T M)]
    · rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hsk_ne : singularValue T k ≠ 0 := (Finset.mem_filter.mp hk).2
      rw [opTrace_smul ((hasRankLe_rankOne _ _).isSchatten zero_lt_one), opTrace_rankOne,
        inner_self_eq_norm_sq_to_K, norm_schmidtRightVec_of_ne_zero hT_K hsk_ne]
      simp
    · intro k hk
      by_cases hkM : k < M
      · have hsk0 : singularValue T k = 0 := by
          by_contra hne
          exact hk (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkM, hne⟩)
        rw [hsk0, Real.zero_rpow hr0.ne']
      · rw [singularValue_eq_zero_of_hasRankLe hT (Nat.le_of_not_lt hkM), Real.zero_rpow hr0.ne']
  exact ⟨W, hW_rank, hW_norm, htr⟩

private theorem schattenNorm_comp_le_of_hasRankLe
    {A : H₂ →L[ℂ] H₃} {B : H₁ →L[ℂ] H₂} {M₁ M₂ : ℕ}
    (hA : HasRankLe A M₁) (hB : HasRankLe B M₂)
    {p q r : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r) (hpqr : p⁻¹ + q⁻¹ = r⁻¹) :
    schattenNorm r (A ∘L B) ≤ schattenNorm p A * schattenNorm q B := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hr0 : 0 < r := by linarith
  have hp_gt : 1 < p := by
    by_contra hle; push Not at hle
    have hp1 : p = 1 := le_antisymm hle hp
    have : 0 < q⁻¹ := inv_pos.mpr hq0
    have : r⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hr
    rw [hp1, inv_one] at hpqr; linarith
  have hq_gt : 1 < q := by
    by_contra hle; push Not at hle
    have hq1 : q = 1 := le_antisymm hle hq
    have : 0 < p⁻¹ := inv_pos.mpr hp0
    have : r⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hr
    rw [hq1, inv_one] at hpqr; linarith
  set T : H₁ →L[ℂ] H₃ := A ∘L B
  have hT_rank : HasRankLe T M₂ := hB.comp_left A
  rcases eq_or_lt_of_le hr with rfl | hr_gt
  · rw [inv_one] at hpqr
    let W : H₃ →L[ℂ] H₁ := (polarPartialIsometry T)†
    have hWA_rank : HasRankLe (W ∘L A) M₁ := hA.comp_left W
    have htr : opTrace ((W ∘L A) ∘L B) = ((traceNorm T : ℝ) : ℂ) := by
      rw [ContinuousLinearMap.comp_assoc]
      exact opTrace_adjoint_polar_comp (hT_rank.isSchatten zero_lt_one)
    calc schattenNorm 1 T = traceNorm T := rfl
      _ = ‖((traceNorm T : ℝ) : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_of_nonneg (traceNorm_nonneg T)]
      _ = ‖opTrace ((W ∘L A) ∘L B)‖ := by rw [htr]
      _ ≤ schattenNorm p (W ∘L A) * schattenNorm q B :=
          norm_opTrace_comp_le_of_hasRankLe hWA_rank hB hp_gt hq_gt hpqr
      _ ≤ (‖W‖ * schattenNorm p A) * schattenNorm q B :=
          mul_le_mul_of_nonneg_right
            (schattenNorm_comp_left_le hp0 (hA.isSchatten hp0) W) (schattenNorm_nonneg q B)
      _ ≤ (1 * schattenNorm p A) * schattenNorm q B := by
          have hW_le : ‖W‖ ≤ 1 := by
            dsimp only [W]; rw [LinearIsometryEquiv.norm_map]; exact norm_polarPartialIsometry_le_one T
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hW_le (schattenNorm_nonneg p A)) (schattenNorm_nonneg q B)
      _ = schattenNorm p A * schattenNorm q B := by rw [one_mul]
  · by_cases hT0 : T = 0
    · rw [hT0, schattenNorm_zero hr0]
      exact mul_nonneg (schattenNorm_nonneg p A) (schattenNorm_nonneg q B)
    let r' : ℝ := r / (r - 1)
    have hr'_gt : 1 < r' := by dsimp only [r']; rw [one_lt_div (by linarith : 0 < r - 1)]; linarith
    have hrr' : r⁻¹ + r'⁻¹ = 1 := by
      dsimp only [r']; field_simp [hr0.ne', (by linarith : r - 1 ≠ 0)]; ring
    obtain ⟨W, hW_rank, hW_norm, htr_WT⟩ := exists_dual_witness_of_hasRankLe hT_rank hr_gt hr'_gt hrr'
    have hmain := norm_opTrace_comp_comp_le_of_hasRankLe hW_rank hA hB hr'_gt hp_gt hq_gt (by linarith)
    change ‖opTrace (W ∘L T)‖ ≤ _ at hmain
    rw [htr_WT, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (schattenNorm_nonneg r T) r)] at hmain
    have hbound : schattenNorm r T ^ r ≤
        schattenNorm r T ^ (r / r') * (schattenNorm p A * schattenNorm q B) := by
      have h1 := hmain.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hW_norm (schattenNorm_nonneg p A)) (schattenNorm_nonneg q B))
      linarith [show schattenNorm r T ^ (r / r') * schattenNorm p A * schattenNorm q B =
        schattenNorm r T ^ (r / r') * (schattenNorm p A * schattenNorm q B) by ring]
    have hT_pos : 0 < schattenNorm r T :=
      lt_of_lt_of_le (norm_pos_iff.mpr hT0) (norm_le_schattenNorm hr0 (hT_rank.isSchatten hr0))
    have hpow_split : schattenNorm r T ^ (r / r') * schattenNorm r T = schattenNorm r T ^ r := by
      rw [← Real.rpow_add_one hT_pos.ne']
      congr 1; dsimp only [r']; field_simp [(by linarith : r - 1 ≠ 0)]; ring
    rw [← hpow_split] at hbound
    exact le_of_mul_le_mul_left hbound (Real.rpow_pos_of_pos hT_pos (r / r'))

/-- **Full Infinite-Dimensional Noncommutative Hölder Inequality:**
For all `1 ≤ p, q, r` with `p⁻¹ + q⁻¹ = r⁻¹`, if `A : H₂ →L[ℂ] H₃` is in `S_p` and
`B : H₁ →L[ℂ] H₂` is in `S_q`, then `A ∘L B ∈ S_r` and `‖A ∘L B‖_r ≤ ‖A‖_p * ‖B‖_q`. -/
theorem isSchatten_comp_and_norm_holder {p q r : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hpqr : p⁻¹ + q⁻¹ = r⁻¹) {A : H₂ →L[ℂ] H₃} {B : H₁ →L[ℂ] H₂}
    (hA : IsSchatten p A) (hB : IsSchatten q B) :
    IsSchatten r (A ∘L B) ∧ schattenNorm r (A ∘L B) ≤ schattenNorm p A * schattenNorm q B := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hr0 : 0 < r := by linarith
  have hAB_K : IsCompactOperator (A ∘L B) := by
    rw [ContinuousLinearMap.coe_comp]; exact hB.1.clm_comp A
  have hlim_op : Tendsto (fun M => schmidtPartialSum A M ∘L schmidtPartialSum B M)
      atTop (𝓝 (A ∘L B)) :=
    ((ContinuousLinearMap.compL ℂ H₁ H₂ H₃).continuous₂.tendsto _).comp
      ((tendsto_schmidtPartialSum hA.1).prodMk_nhds (tendsto_schmidtPartialSum hB.1))
  have hfin : ∀ N : ℕ, ∑ k ∈ Finset.range N, singularValue (A ∘L B) k ^ r ≤
      (schattenNorm p A * schattenNorm q B) ^ r := fun N => by
    have hlim_sum : Tendsto (fun M => ∑ k ∈ Finset.range N,
        singularValue (schmidtPartialSum A M ∘L schmidtPartialSum B M) k ^ r)
        atTop (𝓝 (∑ k ∈ Finset.range N, singularValue (A ∘L B) k ^ r)) := by
      refine tendsto_finset_sum_real (Finset.range N) fun k _ => ?_
      have hsv : Tendsto (fun M => singularValue (schmidtPartialSum A M ∘L schmidtPartialSum B M) k)
          atTop (𝓝 (singularValue (A ∘L B) k)) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        refine squeeze_zero (fun _ => norm_nonneg _) (fun M => ?_)
          (tendsto_iff_norm_sub_tendsto_zero.mp hlim_op)
        rw [Real.norm_eq_abs]
        exact abs_singularValue_sub_le_norm_sub
          (((hasRankLe_schmidtPartialSum B M).comp_left _).isCompactOperator) hAB_K k
      exact (Real.continuousAt_rpow_const _ r (Or.inr hr0.le)).tendsto.comp hsv
    refine le_of_tendsto hlim_sum (Filter.Eventually.of_forall fun M => ?_)
    have hAM_rank := hasRankLe_schmidtPartialSum A M
    have hBM_rank := hasRankLe_schmidtPartialSum B M
    have hAM_le := schattenNorm_schmidtPartialSum_le hp0 hA M
    have hBM_le := schattenNorm_schmidtPartialSum_le hq0 hB M
    have hM_bound := schattenNorm_comp_le_of_hasRankLe hAM_rank hBM_rank hp hq hr hpqr
    calc ∑ k ∈ Finset.range N, singularValue (schmidtPartialSum A M ∘L schmidtPartialSum B M) k ^ r
        ≤ ∑' k : ℕ, singularValue (schmidtPartialSum A M ∘L schmidtPartialSum B M) k ^ r :=
          ((hBM_rank.comp_left _).isSchatten hr0).2.sum_le_tsum (Finset.range N)
            fun k _ => Real.rpow_nonneg (singularValue_nonneg _ k) r
      _ = schattenNorm r (schmidtPartialSum A M ∘L schmidtPartialSum B M) ^ r :=
          (schattenNorm_rpow hr0 _).symm
      _ ≤ (schattenNorm p (schmidtPartialSum A M) * schattenNorm q (schmidtPartialSum B M)) ^ r :=
          Real.rpow_le_rpow (schattenNorm_nonneg r _) hM_bound hr0.le
      _ ≤ (schattenNorm p A * schattenNorm q B) ^ r :=
          Real.rpow_le_rpow (mul_nonneg (schattenNorm_nonneg p _) (schattenNorm_nonneg q _))
            (mul_le_mul hAM_le hBM_le (schattenNorm_nonneg q _) (schattenNorm_nonneg p A)) hr0.le
  have hsum : Summable (fun k : ℕ => singularValue (A ∘L B) k ^ r) :=
    summable_of_sum_range_le (fun k => Real.rpow_nonneg (singularValue_nonneg _ k) r) hfin
  refine ⟨⟨hAB_K, hsum⟩, ?_⟩
  have htsum : ∑' k : ℕ, singularValue (A ∘L B) k ^ r ≤ (schattenNorm p A * schattenNorm q B) ^ r :=
    hsum.tsum_le_of_sum_range_le hfin
  have hnn : 0 ≤ ∑' k : ℕ, singularValue (A ∘L B) k ^ r :=
    tsum_nonneg fun k => Real.rpow_nonneg (singularValue_nonneg _ k) r
  calc schattenNorm r (A ∘L B)
      = (∑' k : ℕ, singularValue (A ∘L B) k ^ r) ^ r⁻¹ := rfl
    _ ≤ ((schattenNorm p A * schattenNorm q B) ^ r) ^ r⁻¹ :=
        Real.rpow_le_rpow hnn htsum (inv_nonneg.mpr hr0.le)
    _ = schattenNorm p A * schattenNorm q B := by
        rw [← Real.rpow_mul (mul_nonneg (schattenNorm_nonneg p A) (schattenNorm_nonneg q B)),
          mul_inv_cancel₀ hr0.ne', Real.rpow_one]

/-- **Noncommutative Hölder Membership:** `A ∈ S_p`, `B ∈ S_q`, `p⁻¹ + q⁻¹ = r⁻¹` → `A ∘L B ∈ S_r`. -/
theorem IsSchatten.comp_holder {p q r : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hpqr : p⁻¹ + q⁻¹ = r⁻¹) {A : H₂ →L[ℂ] H₃} {B : H₁ →L[ℂ] H₂}
    (hA : IsSchatten p A) (hB : IsSchatten q B) : IsSchatten r (A ∘L B) :=
  (isSchatten_comp_and_norm_holder hp hq hr hpqr hA hB).1

/-- **Noncommutative Hölder Norm Inequality:** `‖A ∘L B‖_r ≤ ‖A‖_p * ‖B‖_q`. -/
theorem schattenNorm_comp_holder {p q r : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hpqr : p⁻¹ + q⁻¹ = r⁻¹) {A : H₂ →L[ℂ] H₃} {B : H₁ →L[ℂ] H₂}
    (hA : IsSchatten p A) (hB : IsSchatten q B) :
    schattenNorm r (A ∘L B) ≤ schattenNorm p A * schattenNorm q B :=
  (isSchatten_comp_and_norm_holder hp hq hr hpqr hA hB).2

/-- **`S_p`–`S_q` Trace Duality Corollary:**
For `A ∈ S_p`, `B ∈ S_q` with `p⁻¹ + q⁻¹ = 1` (`1 ≤ p, q`), `‖opTrace (A ∘L B)‖ ≤ ‖A‖_p * ‖B‖_q`. -/
theorem norm_opTrace_comp_le_schattenNorm_mul {p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hpq : p⁻¹ + q⁻¹ = 1) {A : H₂ →L[ℂ] H₁} {B : H₁ →L[ℂ] H₂}
    (hA : IsSchatten p A) (hB : IsSchatten q B) :
    ‖opTrace (A ∘L B)‖ ≤ schattenNorm p A * schattenNorm q B := by
  have hpqr : p⁻¹ + q⁻¹ = (1 : ℝ)⁻¹ := by simpa using hpq
  have htc : IsTraceClass (A ∘L B) := hA.comp_holder hp hq le_rfl hpqr hB
  exact (norm_opTrace_le_traceNorm htc).trans (schattenNorm_comp_holder hp hq le_rfl hpqr hA hB)

end NoncommutativeHolderCore

/-! ### Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: on `ℂ`, Noncommutative Hölder holds for `(p, q, r) = (3, 6, 2)`. -/
example :
    schattenNorm 2 (((2 : ℂ) • ContinuousLinearMap.id ℂ ℂ) ∘L ((3 : ℂ) • ContinuousLinearMap.id ℂ ℂ)) ≤
      schattenNorm 3 ((2 : ℂ) • ContinuousLinearMap.id ℂ ℂ) *
        schattenNorm 6 ((3 : ℂ) • ContinuousLinearMap.id ℂ ℂ) := by
  have hrank : HasRankLe (ContinuousLinearMap.id ℂ ℂ) 1 :=
    ⟨inferInstance, (Submodule.finrank_le _).trans (by simp)⟩
  exact schattenNorm_comp_holder (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ((hrank.smul 2).isSchatten (by norm_num)) ((hrank.smul 3).isSchatten (by norm_num))

end Foundations.LibOp
