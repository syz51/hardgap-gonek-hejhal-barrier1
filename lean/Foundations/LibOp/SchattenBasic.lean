/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
/-
Foundations of `Lib-Op` (`standalone formalization`, Milestone M2):
Schatten–von Neumann Classes `S_p(ℋ)` (`1 ≤ p < ∞`):
Operator Ideal Property, Adjoint Invariance, Monotonicity, Triangle Inequality,
Finite-Rank Density & Banach Completeness.
-/
import Foundations.LibOp.KyFanMajorization

set_option autoImplicit false

namespace Foundations.LibOp

open ContinuousLinearMap InnerProductSpace Filter Topology
open scoped InnerProduct

section SchattenCore

variable {H₀ H₁ H₂ H₃ : Type*}
  [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
  [NormedAddCommGroup H₃] [InnerProductSpace ℂ H₃] [CompleteSpace H₃]

/-- `IsSchatten p T` holds when `T : H₁ →L[ℂ] H₂` is compact and `∑_n s_n(T)^p < ∞`. -/
def IsSchatten (p : ℝ) (T : H₁ →L[ℂ] H₂) : Prop :=
  IsCompactOperator T ∧ Summable (fun n : ℕ => singularValue T n ^ p)

/-- The Schatten `p`-norm `‖T‖_p := (∑'_n s_n(T)^p)^(1/p)`. -/
noncomputable def schattenNorm (p : ℝ) (T : H₁ →L[ℂ] H₂) : ℝ :=
  (∑' n : ℕ, singularValue T n ^ p) ^ p⁻¹

/-- Every finite-rank operator belongs to `S_p` for all `p > 0`. -/
theorem HasRankLe.isSchatten {F : H₁ →L[ℂ] H₂} {r : ℕ} (hF : HasRankLe F r)
    {p : ℝ} (hp : 0 < p) : IsSchatten p F := by
  refine ⟨hF.isCompactOperator, summable_of_ne_finset_zero (s := Finset.range r) fun n hn => ?_⟩
  have hrn : r ≤ n := Nat.le_of_not_lt (Finset.mem_range.not.mp hn)
  rw [singularValue_eq_zero_of_hasRankLe hF hrn, Real.zero_rpow hp.ne']

/-- The zero operator belongs to `S_p` for all `p > 0`. -/
theorem isSchatten_zero {p : ℝ} (hp : 0 < p) : IsSchatten p (0 : H₁ →L[ℂ] H₂) :=
  (hasRankLe_zero 0).isSchatten hp

/-- `schattenNorm p T ≥ 0`. -/
theorem schattenNorm_nonneg (p : ℝ) (T : H₁ →L[ℂ] H₂) : 0 ≤ schattenNorm p T :=
  Real.rpow_nonneg (tsum_nonneg fun n => Real.rpow_nonneg (singularValue_nonneg T n) p) _

/-- `‖0‖_p = 0` for `p > 0`. -/
theorem schattenNorm_zero {p : ℝ} (hp : 0 < p) :
    schattenNorm p (0 : H₁ →L[ℂ] H₂) = 0 := by
  simp [schattenNorm, hp.ne', Real.zero_rpow]

/-- `‖T‖_p ^ p = ∑'_n s_n(T)^p` for `p > 0`. -/
theorem schattenNorm_rpow {p : ℝ} (hp : 0 < p) (T : H₁ →L[ℂ] H₂) :
    schattenNorm p T ^ p = ∑' n : ℕ, singularValue T n ^ p := by
  have hnn : 0 ≤ ∑' n : ℕ, singularValue T n ^ p :=
    tsum_nonneg fun n => Real.rpow_nonneg (singularValue_nonneg T n) p
  rw [schattenNorm, ← Real.rpow_mul hnn, inv_mul_cancel₀ hp.ne', Real.rpow_one]

/-- Every singular value is bounded by the Schatten norm: `s_k(T) ≤ ‖T‖_p` (`p > 0`). -/
theorem singularValue_le_schattenNorm {p : ℝ} (hp : 0 < p) {T : H₁ →L[ℂ] H₂}
    (hT : IsSchatten p T) (k : ℕ) :
    singularValue T k ≤ schattenNorm p T := by
  have hle : singularValue T k ^ p ≤ ∑' n : ℕ, singularValue T n ^ p :=
    hT.2.le_tsum k fun n _ => Real.rpow_nonneg (singularValue_nonneg T n) p
  have h1 := Real.rpow_le_rpow (Real.rpow_nonneg (singularValue_nonneg T k) p) hle
    (inv_nonneg.mpr hp.le)
  rwa [← Real.rpow_mul (singularValue_nonneg T k), mul_inv_cancel₀ hp.ne', Real.rpow_one] at h1

/-- **Operator-norm domination:** `‖T‖ = s_0(T) ≤ ‖T‖_p` for `T ∈ S_p` (`p > 0`). -/
theorem norm_le_schattenNorm {p : ℝ} (hp : 0 < p) {T : H₁ →L[ℂ] H₂}
    (hT : IsSchatten p T) : ‖T‖ ≤ schattenNorm p T := by
  rw [← singularValue_zero_eq_norm hT.1]
  exact singularValue_le_schattenNorm hp hT 0

/-- Definiteness: for `T ∈ S_p` (`p > 0`), `‖T‖_p = 0 ↔ T = 0`. -/
theorem schattenNorm_eq_zero_iff {p : ℝ} (hp : 0 < p) {T : H₁ →L[ℂ] H₂}
    (hT : IsSchatten p T) : schattenNorm p T = 0 ↔ T = 0 := by
  constructor
  · intro h0
    have hle := norm_le_schattenNorm hp hT
    rw [h0] at hle
    exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg T))
  · rintro rfl
    exact schattenNorm_zero hp

/-- Scalar multiplication preserves `S_p`. -/
theorem IsSchatten.smul {p : ℝ} {T : H₁ →L[ℂ] H₂} (hT : IsSchatten p T) (c : ℂ) :
    IsSchatten p (c • T) := by
  refine ⟨by simpa using hT.1.smul c, ?_⟩
  have hfun : (fun n => singularValue (c • T) n ^ p) =
      fun n => ‖c‖ ^ p * singularValue T n ^ p := by
    ext n
    rw [singularValue_smul hT.1 c n, Real.mul_rpow (norm_nonneg c) (singularValue_nonneg T n)]
  rw [hfun]
  exact hT.2.mul_left (‖c‖ ^ p)

/-- Homogeneity of the Schatten norm: `‖c • T‖_p = ‖c‖ * ‖T‖_p` (`p > 0`). -/
theorem schattenNorm_smul {p : ℝ} (hp : 0 < p) {T : H₁ →L[ℂ] H₂}
    (hK : IsCompactOperator T) (c : ℂ) :
    schattenNorm p (c • T) = ‖c‖ * schattenNorm p T := by
  have hfun : (fun n => singularValue (c • T) n ^ p) =
      fun n => ‖c‖ ^ p * singularValue T n ^ p := by
    ext n
    rw [singularValue_smul hK c n, Real.mul_rpow (norm_nonneg c) (singularValue_nonneg T n)]
  rw [schattenNorm, hfun, tsum_mul_left,
    Real.mul_rpow (Real.rpow_nonneg (norm_nonneg c) p)
      (tsum_nonneg fun n => Real.rpow_nonneg (singularValue_nonneg T n) p),
    ← Real.rpow_mul (norm_nonneg c), mul_inv_cancel₀ hp.ne', Real.rpow_one]
  rfl

/-- Negation preserves `S_p`. -/
theorem IsSchatten.neg {p : ℝ} {T : H₁ →L[ℂ] H₂} (hT : IsSchatten p T) :
    IsSchatten p (-T) := by
  simpa using hT.smul (-1 : ℂ)

/-- `‖-T‖_p = ‖T‖_p` for compact `T` (`p > 0`). -/
theorem schattenNorm_neg {p : ℝ} (hp : 0 < p) {T : H₁ →L[ℂ] H₂}
    (hK : IsCompactOperator T) : schattenNorm p (-T) = schattenNorm p T := by
  have h := schattenNorm_smul hp hK (-1 : ℂ)
  simpa using h

/-- **Adjoint invariance of `S_p`:** `T ∈ S_p → T† ∈ S_p`. -/
theorem IsSchatten.adjoint {p : ℝ} {T : H₁ →L[ℂ] H₂} (hT : IsSchatten p T) :
    IsSchatten p (T†) := by
  refine ⟨isCompactOperator_adjoint hT.1, ?_⟩
  have hfun : (fun n => singularValue (T†) n ^ p) = fun n => singularValue T n ^ p := by
    ext n; rw [singularValue_adjoint hT.1 n]
  rw [hfun]
  exact hT.2

/-- **Adjoint invariance of the Schatten norm:** `‖T†‖_p = ‖T‖_p`. -/
theorem schattenNorm_adjoint {p : ℝ} {T : H₁ →L[ℂ] H₂} (hK : IsCompactOperator T) :
    schattenNorm p (T†) = schattenNorm p T := by
  unfold schattenNorm
  congr 1
  refine tsum_congr fun n => ?_
  rw [singularValue_adjoint hK n]

/-- **Two-sided operator ideal property of `S_p`:** if `T ∈ S_p` (`p > 0`), then `A ∘L T ∘L B ∈ S_p`. -/
theorem IsSchatten.comp_two_sided {p : ℝ} (hp : 0 < p) {T : H₁ →L[ℂ] H₂} (hT : IsSchatten p T)
    (A : H₂ →L[ℂ] H₃) (B : H₀ →L[ℂ] H₁) :
    IsSchatten p (A ∘L T ∘L B) := by
  have hK : IsCompactOperator (A ∘L T ∘L B) := by
    rw [ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_comp]
    exact (hT.1.comp_clm B).clm_comp A
  refine ⟨hK, Summable.of_nonneg_of_le (fun n => Real.rpow_nonneg (singularValue_nonneg _ n) p)
    (fun n => ?_) (hT.2.mul_left ((‖A‖ * ‖B‖) ^ p))⟩
  calc singularValue (A ∘L T ∘L B) n ^ p
      ≤ (‖A‖ * ‖B‖ * singularValue T n) ^ p :=
        Real.rpow_le_rpow (singularValue_nonneg _ n) (singularValue_comp_le hT.1 A B n) hp.le
    _ = (‖A‖ * ‖B‖) ^ p * singularValue T n ^ p :=
        Real.mul_rpow (mul_nonneg (norm_nonneg A) (norm_nonneg B)) (singularValue_nonneg T n)

/-- Left ideal closure `T ∈ S_p → A ∘L T ∈ S_p`. -/
theorem IsSchatten.comp_left {p : ℝ} (hp : 0 < p) {T : H₁ →L[ℂ] H₂} (hT : IsSchatten p T)
    (A : H₂ →L[ℂ] H₃) : IsSchatten p (A ∘L T) := by
  simpa using hT.comp_two_sided hp A (ContinuousLinearMap.id ℂ H₁)

/-- Right ideal closure `T ∈ S_p → T ∘L B ∈ S_p`. -/
theorem IsSchatten.comp_right {p : ℝ} (hp : 0 < p) {T : H₁ →L[ℂ] H₂} (hT : IsSchatten p T)
    (B : H₀ →L[ℂ] H₁) : IsSchatten p (T ∘L B) := by
  simpa using hT.comp_two_sided hp (ContinuousLinearMap.id ℂ H₂) B

/-- **Two-sided ideal norm bound:** `‖A ∘L T ∘L B‖_p ≤ ‖A‖ * ‖B‖ * ‖T‖_p` (`p > 0`). -/
theorem schattenNorm_comp_le {p : ℝ} (hp : 0 < p) {T : H₁ →L[ℂ] H₂} (hT : IsSchatten p T)
    (A : H₂ →L[ℂ] H₃) (B : H₀ →L[ℂ] H₁) :
    schattenNorm p (A ∘L T ∘L B) ≤ ‖A‖ * ‖B‖ * schattenNorm p T := by
  have hATB := hT.comp_two_sided hp A B
  have hsum : ∑' n : ℕ, singularValue (A ∘L T ∘L B) n ^ p ≤
      (‖A‖ * ‖B‖) ^ p * ∑' n : ℕ, singularValue T n ^ p := by
    rw [← tsum_mul_left]
    refine hATB.2.tsum_le_tsum (fun n => ?_) (hT.2.mul_left _)
    calc singularValue (A ∘L T ∘L B) n ^ p
        ≤ (‖A‖ * ‖B‖ * singularValue T n) ^ p :=
          Real.rpow_le_rpow (singularValue_nonneg _ n) (singularValue_comp_le hT.1 A B n) hp.le
      _ = (‖A‖ * ‖B‖) ^ p * singularValue T n ^ p :=
          Real.mul_rpow (mul_nonneg (norm_nonneg A) (norm_nonneg B)) (singularValue_nonneg T n)
  have hnn : 0 ≤ ∑' n : ℕ, singularValue (A ∘L T ∘L B) n ^ p :=
    tsum_nonneg fun n => Real.rpow_nonneg (singularValue_nonneg _ n) p
  calc schattenNorm p (A ∘L T ∘L B)
      = (∑' n : ℕ, singularValue (A ∘L T ∘L B) n ^ p) ^ p⁻¹ := rfl
    _ ≤ ((‖A‖ * ‖B‖) ^ p * ∑' n : ℕ, singularValue T n ^ p) ^ p⁻¹ :=
        Real.rpow_le_rpow hnn hsum (inv_nonneg.mpr hp.le)
    _ = ((‖A‖ * ‖B‖) ^ p) ^ p⁻¹ * schattenNorm p T :=
        Real.mul_rpow (Real.rpow_nonneg (mul_nonneg (norm_nonneg A) (norm_nonneg B)) p)
          (tsum_nonneg fun n => Real.rpow_nonneg (singularValue_nonneg T n) p)
    _ = ‖A‖ * ‖B‖ * schattenNorm p T := by
        rw [← Real.rpow_mul (mul_nonneg (norm_nonneg A) (norm_nonneg B)),
          mul_inv_cancel₀ hp.ne', Real.rpow_one]

/-- Left ideal norm bound `‖A ∘L T‖_p ≤ ‖A‖ * ‖T‖_p`. -/
theorem schattenNorm_comp_left_le {p : ℝ} (hp : 0 < p) {T : H₁ →L[ℂ] H₂} (hT : IsSchatten p T)
    (A : H₂ →L[ℂ] H₃) : schattenNorm p (A ∘L T) ≤ ‖A‖ * schattenNorm p T := by
  have h := schattenNorm_comp_le hp hT A (ContinuousLinearMap.id ℂ H₁)
  have hI : ‖ContinuousLinearMap.id ℂ H₁‖ ≤ 1 := norm_id_le
  have hmul : ‖A‖ * ‖ContinuousLinearMap.id ℂ H₁‖ * schattenNorm p T ≤ ‖A‖ * 1 * schattenNorm p T := by
    have := schattenNorm_nonneg p T
    gcongr
  simpa using h.trans hmul

/-- Right ideal norm bound `‖T ∘L B‖_p ≤ ‖B‖ * ‖T‖_p`. -/
theorem schattenNorm_comp_right_le {p : ℝ} (hp : 0 < p) {T : H₁ →L[ℂ] H₂} (hT : IsSchatten p T)
    (B : H₀ →L[ℂ] H₁) : schattenNorm p (T ∘L B) ≤ ‖B‖ * schattenNorm p T := by
  have h := schattenNorm_comp_le hp hT (ContinuousLinearMap.id ℂ H₂) B
  have hI : ‖ContinuousLinearMap.id ℂ H₂‖ ≤ 1 := norm_id_le
  have hmul : ‖ContinuousLinearMap.id ℂ H₂‖ * ‖B‖ * schattenNorm p T ≤ 1 * ‖B‖ * schattenNorm p T := by
    have := schattenNorm_nonneg p T
    gcongr
  simpa using h.trans hmul

/-- **Monotonicity of Schatten classes:** `0 < p ≤ q → S_p ⊆ S_q`. -/
theorem IsSchatten.mono {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q)
    {T : H₁ →L[ℂ] H₂} (hT : IsSchatten p T) : IsSchatten q T := by
  have hq : 0 < q := lt_of_lt_of_le hp hpq
  by_cases hT0 : T = 0
  · subst hT0; exact isSchatten_zero hq
  · have hc_pos : 0 < schattenNorm p T :=
      lt_of_lt_of_le (norm_pos_iff.mpr hT0) (norm_le_schattenNorm hp hT)
    refine ⟨hT.1, Summable.of_nonneg_of_le (fun n => Real.rpow_nonneg (singularValue_nonneg T n) q)
      (fun n => ?_) (hT.2.mul_left (schattenNorm p T ^ (q - p)))⟩
    have hle1 : singularValue T n / schattenNorm p T ≤ 1 :=
      (div_le_one hc_pos).mpr (singularValue_le_schattenNorm hp hT n)
    have hdiv_nn : 0 ≤ singularValue T n / schattenNorm p T :=
      div_nonneg (singularValue_nonneg T n) hc_pos.le
    have hrpow : (singularValue T n / schattenNorm p T) ^ q ≤
        (singularValue T n / schattenNorm p T) ^ p :=
      Real.rpow_le_rpow_of_exponent_ge' hdiv_nn hle1 hp.le hpq
    rw [Real.div_rpow (singularValue_nonneg T n) hc_pos.le,
      Real.div_rpow (singularValue_nonneg T n) hc_pos.le] at hrpow
    have hq_pos : 0 < schattenNorm p T ^ q := Real.rpow_pos_of_pos hc_pos q
    have hmul := (div_le_iff₀ hq_pos).mp hrpow
    calc singularValue T n ^ q
        ≤ singularValue T n ^ p / schattenNorm p T ^ p * schattenNorm p T ^ q := hmul
      _ = (schattenNorm p T ^ q / schattenNorm p T ^ p) * singularValue T n ^ p := by ring
      _ = schattenNorm p T ^ (q - p) * singularValue T n ^ p := by
          rw [← Real.rpow_sub hc_pos]

/-- **Norm monotonicity:** `0 < p ≤ q → ‖T‖_q ≤ ‖T‖_p` for `T ∈ S_p`. -/
theorem schattenNorm_anti {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q)
    {T : H₁ →L[ℂ] H₂} (hT : IsSchatten p T) :
    schattenNorm q T ≤ schattenNorm p T := by
  have hq : 0 < q := lt_of_lt_of_le hp hpq
  by_cases hT0 : T = 0
  · subst hT0; rw [schattenNorm_zero hp, schattenNorm_zero hq]
  · have hc_pos : 0 < schattenNorm p T :=
      lt_of_lt_of_le (norm_pos_iff.mpr hT0) (norm_le_schattenNorm hp hT)
    have hTq := hT.mono hp hpq
    have hsum_q : Summable (fun n => (singularValue T n / schattenNorm p T) ^ q) := by
      have hfun : (fun n => (singularValue T n / schattenNorm p T) ^ q) =
          fun n => singularValue T n ^ q * (schattenNorm p T ^ q)⁻¹ := by
        ext n; rw [Real.div_rpow (singularValue_nonneg T n) hc_pos.le, div_eq_mul_inv]
      rw [hfun]; exact hTq.2.mul_right _
    have hsum_p : Summable (fun n => (singularValue T n / schattenNorm p T) ^ p) := by
      have hfun : (fun n => (singularValue T n / schattenNorm p T) ^ p) =
          fun n => singularValue T n ^ p * (schattenNorm p T ^ p)⁻¹ := by
        ext n; rw [Real.div_rpow (singularValue_nonneg T n) hc_pos.le, div_eq_mul_inv]
      rw [hfun]; exact hT.2.mul_right _
    have hsum : ∑' n : ℕ, (singularValue T n / schattenNorm p T) ^ q ≤ 1 := by
      calc ∑' n : ℕ, (singularValue T n / schattenNorm p T) ^ q
          ≤ ∑' n : ℕ, (singularValue T n / schattenNorm p T) ^ p :=
            hsum_q.tsum_le_tsum (fun n => Real.rpow_le_rpow_of_exponent_ge'
              (div_nonneg (singularValue_nonneg T n) hc_pos.le)
              ((div_le_one hc_pos).mpr (singularValue_le_schattenNorm hp hT n)) hp.le hpq) hsum_p
        _ = (∑' n : ℕ, singularValue T n ^ p) / schattenNorm p T ^ p := by
            have hfun : (fun n => (singularValue T n / schattenNorm p T) ^ p) =
                fun n => singularValue T n ^ p * (schattenNorm p T ^ p)⁻¹ := by
              ext n; rw [Real.div_rpow (singularValue_nonneg T n) hc_pos.le, div_eq_mul_inv]
            rw [hfun, tsum_mul_right, div_eq_mul_inv]
        _ = 1 := by
            rw [← schattenNorm_rpow hp T, div_self (Real.rpow_pos_of_pos hc_pos p).ne']
    have hsum' : ∑' n : ℕ, singularValue T n ^ q ≤ schattenNorm p T ^ q := by
      have hrew : ∑' n : ℕ, (singularValue T n / schattenNorm p T) ^ q =
          (∑' n : ℕ, singularValue T n ^ q) / schattenNorm p T ^ q := by
        have hfun : (fun n => (singularValue T n / schattenNorm p T) ^ q) =
            fun n => singularValue T n ^ q * (schattenNorm p T ^ q)⁻¹ := by
          ext n; rw [Real.div_rpow (singularValue_nonneg T n) hc_pos.le, div_eq_mul_inv]
        rw [hfun, tsum_mul_right, div_eq_mul_inv]
      rw [hrew, div_le_one (Real.rpow_pos_of_pos hc_pos q)] at hsum
      exact hsum
    have hnn : 0 ≤ ∑' n : ℕ, singularValue T n ^ q :=
      tsum_nonneg fun n => Real.rpow_nonneg (singularValue_nonneg T n) q
    calc schattenNorm q T
        = (∑' n : ℕ, singularValue T n ^ q) ^ q⁻¹ := rfl
      _ ≤ (schattenNorm p T ^ q) ^ q⁻¹ := Real.rpow_le_rpow hnn hsum' (inv_nonneg.mpr hq.le)
      _ = schattenNorm p T := by
          rw [← Real.rpow_mul hc_pos.le, mul_inv_cancel₀ hq.ne', Real.rpow_one]

/-- **Schatten `S_p` closure under addition and triangle inequality (`1 ≤ p`):**
If `A, B ∈ S_p` with `1 ≤ p`, then `A + B ∈ S_p` and `‖A + B‖_p ≤ ‖A‖_p + ‖B‖_p`. -/
theorem isSchatten_add_and_norm_le {p : ℝ} (hp : 1 ≤ p) {A B : H₁ →L[ℂ] H₂}
    (hA : IsSchatten p A) (hB : IsSchatten p B) :
    IsSchatten p (A + B) ∧ schattenNorm p (A + B) ≤ schattenNorm p A + schattenNorm p B := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hAB_K : IsCompactOperator (A + B) := hA.1.add hB.1
  have hfin : ∀ N : ℕ, ∑ k ∈ Finset.range N, singularValue (A + B) k ^ p ≤
      (schattenNorm p A + schattenNorm p B) ^ p := fun N => by
    have hkar : ∑ k ∈ Finset.range N, singularValue (A + B) k ^ p ≤
        ∑ k ∈ Finset.range N, (singularValue A k + singularValue B k) ^ p := by
      refine sum_rpow_le_of_submajorizes hp (singularValue_nonneg _)
        (fun k => add_nonneg (singularValue_nonneg A k) (singularValue_nonneg B k))
        (antitone_singularValue hAB_K) fun m _ => ?_
      rw [Finset.sum_add_distrib]
      exact kyFanNorm_add_le hA.1 hB.1 m
    have hmink := Real.Lp_add_le_of_nonneg (s := Finset.range N)
      (f := singularValue A) (g := singularValue B) hp
      (fun k _ => singularValue_nonneg A k) (fun k _ => singularValue_nonneg B k)
    have hA_le : (∑ k ∈ Finset.range N, singularValue A k ^ p) ^ (1 / p) ≤ schattenNorm p A := by
      rw [one_div]
      refine Real.rpow_le_rpow (Finset.sum_nonneg fun k _ => Real.rpow_nonneg (singularValue_nonneg A k) p)
        (hA.2.sum_le_tsum (Finset.range N) fun k _ => Real.rpow_nonneg (singularValue_nonneg A k) p)
        (inv_nonneg.mpr hp0.le)
    have hB_le : (∑ k ∈ Finset.range N, singularValue B k ^ p) ^ (1 / p) ≤ schattenNorm p B := by
      rw [one_div]
      refine Real.rpow_le_rpow (Finset.sum_nonneg fun k _ => Real.rpow_nonneg (singularValue_nonneg B k) p)
        (hB.2.sum_le_tsum (Finset.range N) fun k _ => Real.rpow_nonneg (singularValue_nonneg B k) p)
        (inv_nonneg.mpr hp0.le)
    have hbase : (∑ k ∈ Finset.range N, (singularValue A k + singularValue B k) ^ p) ^ p⁻¹ ≤
        schattenNorm p A + schattenNorm p B := by
      rw [← one_div]
      exact hmink.trans (add_le_add hA_le hB_le)
    have hnn : 0 ≤ ∑ k ∈ Finset.range N, (singularValue A k + singularValue B k) ^ p :=
      Finset.sum_nonneg fun k _ => Real.rpow_nonneg
        (add_nonneg (singularValue_nonneg A k) (singularValue_nonneg B k)) p
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hnn p⁻¹) hbase hp0.le
    rw [← Real.rpow_mul hnn, inv_mul_cancel₀ hp0.ne', Real.rpow_one] at hpow
    exact hkar.trans hpow
  have hsum : Summable (fun k : ℕ => singularValue (A + B) k ^ p) :=
    summable_of_sum_range_le (fun k => Real.rpow_nonneg (singularValue_nonneg _ k) p) hfin
  have htsum : ∑' k : ℕ, singularValue (A + B) k ^ p ≤ (schattenNorm p A + schattenNorm p B) ^ p :=
    hsum.tsum_le_of_sum_range_le hfin
  refine ⟨⟨hAB_K, hsum⟩, ?_⟩
  have hnn : 0 ≤ ∑' k : ℕ, singularValue (A + B) k ^ p :=
    tsum_nonneg fun k => Real.rpow_nonneg (singularValue_nonneg _ k) p
  calc schattenNorm p (A + B)
      = (∑' k : ℕ, singularValue (A + B) k ^ p) ^ p⁻¹ := rfl
    _ ≤ ((schattenNorm p A + schattenNorm p B) ^ p) ^ p⁻¹ :=
        Real.rpow_le_rpow hnn htsum (inv_nonneg.mpr hp0.le)
    _ = schattenNorm p A + schattenNorm p B := by
        rw [← Real.rpow_mul (add_nonneg (schattenNorm_nonneg p A) (schattenNorm_nonneg p B)),
          mul_inv_cancel₀ hp0.ne', Real.rpow_one]

/-- Closure of `S_p` (`1 ≤ p`) under addition. -/
theorem IsSchatten.add {p : ℝ} (hp : 1 ≤ p) {A B : H₁ →L[ℂ] H₂}
    (hA : IsSchatten p A) (hB : IsSchatten p B) : IsSchatten p (A + B) :=
  (isSchatten_add_and_norm_le hp hA hB).1

/-- **Schatten Triangle Inequality (`1 ≤ p`):** `‖A + B‖_p ≤ ‖A‖_p + ‖B‖_p`. -/
theorem schattenNorm_add_le {p : ℝ} (hp : 1 ≤ p) {A B : H₁ →L[ℂ] H₂}
    (hA : IsSchatten p A) (hB : IsSchatten p B) :
    schattenNorm p (A + B) ≤ schattenNorm p A + schattenNorm p B :=
  (isSchatten_add_and_norm_le hp hA hB).2

/-- Closure of `S_p` (`1 ≤ p`) under subtraction. -/
theorem IsSchatten.sub {p : ℝ} (hp : 1 ≤ p) {A B : H₁ →L[ℂ] H₂}
    (hA : IsSchatten p A) (hB : IsSchatten p B) : IsSchatten p (A - B) := by
  rw [sub_eq_add_neg]
  exact hA.add hp hB.neg

/-- Subtraction triangle inequality: `‖A - B‖_p ≤ ‖A‖_p + ‖B‖_p` (`1 ≤ p`). -/
theorem schattenNorm_sub_le {p : ℝ} (hp : 1 ≤ p) {A B : H₁ →L[ℂ] H₂}
    (hA : IsSchatten p A) (hB : IsSchatten p B) :
    schattenNorm p (A - B) ≤ schattenNorm p A + schattenNorm p B := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  rw [sub_eq_add_neg]
  exact (schattenNorm_add_le hp hA hB.neg).trans_eq (by rw [schattenNorm_neg hp0 hB.1])

/-! ### Finite-Rank Density & Banach Completeness of `S_p` -/

/-- **Finite-Rank Density in `S_p` (`p > 0`):** the finite-rank Schmidt partial sums converge to `T`
in the Schatten `p`-norm (`‖T - schmidtPartialSum T N‖_p → 0`). -/
theorem tendsto_schattenNorm_sub_schmidtPartialSum {p : ℝ} (hp : 0 < p)
    {T : H₁ →L[ℂ] H₂} (hT : IsSchatten p T) :
    Tendsto (fun N => schattenNorm p (T - schmidtPartialSum T N)) atTop (𝓝 0) := by
  have htail : Tendsto (fun N => ∑' k : ℕ, singularValue T (N + k) ^ p) atTop (𝓝 0) := by
    have hlim : Tendsto (fun N => ∑ k ∈ Finset.range N, singularValue T k ^ p)
        atTop (𝓝 (∑' k : ℕ, singularValue T k ^ p)) := hT.2.hasSum.tendsto_sum_nat
    have hsub := tendsto_const_nhds (x := ∑' k : ℕ, singularValue T k ^ p) |>.sub hlim
    rw [sub_self] at hsub
    refine hsub.congr fun N => ?_
    have hsplit := hT.2.sum_add_tsum_nat_add N
    have hcomm : ∑' k : ℕ, singularValue T (k + N) ^ p = ∑' k : ℕ, singularValue T (N + k) ^ p :=
      tsum_congr fun k => by rw [Nat.add_comm]
    rw [hcomm] at hsplit
    linarith
  have hnorm_eq : (fun N => schattenNorm p (T - schmidtPartialSum T N)) =
      fun N => (∑' k : ℕ, singularValue T (N + k) ^ p) ^ p⁻¹ := by
    ext N
    unfold schattenNorm
    congr 1
    exact tsum_congr fun k => by rw [singularValue_sub_schmidtPartialSum hT.1 N k]
  rw [hnorm_eq]
  have hcont : ContinuousAt (fun x : ℝ => x ^ p⁻¹) 0 :=
    Real.continuousAt_rpow_const 0 p⁻¹ (Or.inr (inv_nonneg.mpr hp.le))
  have hcomp := hcont.tendsto.comp htail
  simpa [Function.comp_def, Real.zero_rpow (inv_pos.mpr hp).ne'] using hcomp

/-- **Completeness of `S_p(H₁, H₂)` (`1 ≤ p`):** every sequence in `S_p` that is Cauchy in
`schattenNorm p` converges in `schattenNorm p` to an operator `T ∈ S_p`. -/
theorem schatten_complete {p : ℝ} (hp : 1 ≤ p) {T : ℕ → H₁ →L[ℂ] H₂}
    (hmem : ∀ m, IsSchatten p (T m))
    (hcauchy : ∀ ε > 0, ∃ M, ∀ m ≥ M, ∀ n ≥ M, schattenNorm p (T m - T n) < ε) :
    ∃ L : H₁ →L[ℂ] H₂, IsSchatten p L ∧
      Tendsto (fun m => schattenNorm p (T m - L)) atTop (𝓝 0) := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hCauchyOp : CauchySeq T := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨M, hM⟩ := hcauchy ε hε
    refine ⟨M, fun m hm n hn => ?_⟩
    rw [dist_eq_norm]
    exact (norm_le_schattenNorm hp0 ((hmem m).sub hp (hmem n))).trans_lt (hM m hm n hn)
  obtain ⟨L, hL_lim⟩ := cauchySeq_tendsto_of_complete hCauchyOp
  have hL_compact : IsCompactOperator L :=
    isCompactOperator_of_tendsto hL_lim (Filter.Eventually.of_forall fun m => (hmem m).1)
  have hbound : ∀ ε > 0, ∃ M, ∀ m ≥ M,
      IsSchatten p (T m - L) ∧ schattenNorm p (T m - L) ≤ ε := by
    intro ε hε
    obtain ⟨M, hM⟩ := hcauchy ε hε
    refine ⟨M, fun m hm => ?_⟩
    have hK_diff : IsCompactOperator (T m - L) := (hmem m).1.sub hL_compact
    have hfin : ∀ N : ℕ, ∑ k ∈ Finset.range N, singularValue (T m - L) k ^ p ≤ ε ^ p := fun N => by
      have hlim_sum : Tendsto (fun n => ∑ k ∈ Finset.range N, singularValue (T m - T n) k ^ p)
          atTop (𝓝 (∑ k ∈ Finset.range N, singularValue (T m - L) k ^ p)) := by
        refine tendsto_finset_sum_real (Finset.range N) fun k _ => ?_
        have hsv : Tendsto (fun n => singularValue (T m - T n) k)
            atTop (𝓝 (singularValue (T m - L) k)) := by
          rw [tendsto_iff_norm_sub_tendsto_zero]
          refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
            (tendsto_iff_norm_sub_tendsto_zero.mp hL_lim)
          rw [Real.norm_eq_abs]
          have hweyl := abs_singularValue_sub_le_norm_sub ((hmem m).sub hp (hmem n)).1 hK_diff k
          have hsub : (T m - T n) - (T m - L) = -(T n - L) := by abel
          rwa [hsub, norm_neg] at hweyl
        have hcont : ContinuousAt (fun x : ℝ => x ^ p) (singularValue (T m - L) k) :=
          Real.continuousAt_rpow_const _ p (Or.inr hp0.le)
        exact hcont.tendsto.comp hsv
      refine le_of_tendsto hlim_sum (eventually_atTop.mpr ⟨M, fun n hn => ?_⟩)
      have hmn := hM m hm n hn
      calc ∑ k ∈ Finset.range N, singularValue (T m - T n) k ^ p
          ≤ ∑' k : ℕ, singularValue (T m - T n) k ^ p :=
            ((hmem m).sub hp (hmem n)).2.sum_le_tsum (Finset.range N)
              fun k _ => Real.rpow_nonneg (singularValue_nonneg _ k) p
        _ = schattenNorm p (T m - T n) ^ p := (schattenNorm_rpow hp0 _).symm
        _ ≤ ε ^ p := Real.rpow_le_rpow (schattenNorm_nonneg p _) hmn.le hp0.le
    have hsum : Summable (fun k : ℕ => singularValue (T m - L) k ^ p) :=
      summable_of_sum_range_le (fun k => Real.rpow_nonneg (singularValue_nonneg _ k) p) hfin
    refine ⟨⟨hK_diff, hsum⟩, ?_⟩
    have htsum : ∑' k : ℕ, singularValue (T m - L) k ^ p ≤ ε ^ p :=
      hsum.tsum_le_of_sum_range_le hfin
    have hnn : 0 ≤ ∑' k : ℕ, singularValue (T m - L) k ^ p :=
      tsum_nonneg fun k => Real.rpow_nonneg (singularValue_nonneg _ k) p
    calc schattenNorm p (T m - L)
        = (∑' k : ℕ, singularValue (T m - L) k ^ p) ^ p⁻¹ := rfl
      _ ≤ (ε ^ p) ^ p⁻¹ := Real.rpow_le_rpow hnn htsum (inv_nonneg.mpr hp0.le)
      _ = ε := by rw [← Real.rpow_mul hε.le, mul_inv_cancel₀ hp0.ne', Real.rpow_one]
  obtain ⟨M0, hM0⟩ := hbound 1 zero_lt_one
  have hL_schatten : IsSchatten p L := by
    have hEq : L = T M0 - (T M0 - L) := by abel
    rw [hEq]
    exact (hmem M0).sub hp (hM0 M0 le_rfl).1
  refine ⟨L, hL_schatten, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hM⟩ := hbound (ε / 2) (half_pos hε)
  refine ⟨M, fun m hm => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (schattenNorm_nonneg p _)]
  linarith [(hM m hm).2]

end SchattenCore

/-! ### Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: on `ℂ`, `id` belongs to `S_2`, has `‖id‖_2 = 1`, and obeys monotonicity
`‖id‖_3 ≤ ‖id‖_2`. -/
example :
    IsSchatten 2 (ContinuousLinearMap.id ℂ ℂ) ∧
      schattenNorm 2 (ContinuousLinearMap.id ℂ ℂ) = 1 ∧
      schattenNorm 3 (ContinuousLinearMap.id ℂ ℂ) ≤
        schattenNorm 2 (ContinuousLinearMap.id ℂ ℂ) := by
  have hrank : HasRankLe (ContinuousLinearMap.id ℂ ℂ) 1 := by
    refine ⟨inferInstance, ?_⟩
    have hle : Module.finrank ℂ (LinearMap.range (ContinuousLinearMap.id ℂ ℂ).toLinearMap) ≤
        Module.finrank ℂ ℂ := Submodule.finrank_le _
    simpa using hle
  have hS2 : IsSchatten 2 (ContinuousLinearMap.id ℂ ℂ) := hrank.isSchatten (by norm_num)
  have h0 : singularValue (ContinuousLinearMap.id ℂ ℂ) 0 = 1 := by
    rw [singularValue_zero_eq_norm hS2.1]; simp
  have htail : ∀ n, n ≠ 0 → singularValue (ContinuousLinearMap.id ℂ ℂ) n ^ (2 : ℝ) = 0 := by
    intro n hn
    rw [singularValue_eq_zero_of_hasRankLe hrank (Nat.one_le_iff_ne_zero.mpr hn),
      Real.zero_rpow (by norm_num)]
  have hnorm : schattenNorm 2 (ContinuousLinearMap.id ℂ ℂ) = 1 := by
    unfold schattenNorm
    rw [tsum_eq_single 0 htail, h0]
    norm_num
  exact ⟨hS2, hnorm, schattenNorm_anti (by norm_num) (by norm_num) hS2⟩

end Foundations.LibOp
