/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
/-
Foundations of `Lib-Op` (`standalone formalization`, Milestone M1):
Concrete Infinite-Dimensional & Non-Diagonal Witnesses on `ℓ²(ℕ)`.

1. **Infinite-dimensional compact self-adjoint diagonal witness** on `L2Nat := lp (fun _ : ℕ => ℂ) 2`:
   `(harmonicDiagOp x) n = (n + 1)⁻¹ * x n`.
   Proves `IsCompactOperator harmonicDiagOp`, `harmonicDiagOp.IsSymmetric`,
   `harmonicDiagOp.IsPositive`, exact singular values `singularValue harmonicDiagOp k = (k + 1)⁻¹`,
   exact rank-`k` approximation error `approximationNumber harmonicDiagOp k = (k + 1)⁻¹`,
   and exact Courant–Fischer min-max value `courantFischerMinMax harmonicDiagOp k = (k + 1)⁻¹`.
2. **Non-diagonal, non-self-adjoint rank-2 shift witness** on `L2Nat`:
   `rankTwoShiftOp = 3 • rankOne e₁ e₀ + 2 • rankOne e₂ e₁`.
   Proves `¬ rankTwoShiftOp.IsSymmetric`, `IsCompactOperator rankTwoShiftOp`,
   exact singular values `s₀ = 3`, `s₁ = 2`, `s_k = 0` (`k ≥ 2`), adjoint invariance,
   and polar decomposition `U ∘L |S| = S`.
-/
import Foundations.LibOp.MinMaxApproximation
import Mathlib.Analysis.InnerProductSpace.l2Space

set_option autoImplicit false

namespace Foundations.LibOp

open ContinuousLinearMap InnerProductSpace Filter Topology
open scoped InnerProduct

/-- The standard separable complex Hilbert space `ℓ²(ℕ) = lp (fun _ : ℕ => ℂ) 2`. -/
abbrev L2Nat : Type := lp (fun _ : ℕ => ℂ) 2

/-- The `n`-th standard orthonormal basis vector `e_n` of `ℓ²(ℕ)`. -/
noncomputable def l2BasisVec (n : ℕ) : L2Nat :=
  lp.single 2 n (1 : ℂ)

/-- The standard basis `{e_n}` of `ℓ²(ℕ)` is orthonormal. -/
theorem l2BasisVec_orthonormal : Orthonormal ℂ l2BasisVec := by
  rw [orthonormal_iff_ite]
  intro i j
  simp only [l2BasisVec, lp.inner_single_left, lp.single_apply, Pi.single_apply]
  split_ifs with h
  · simp
  · simp

/-- Coordinate extraction via inner product: `⟪e_n, x⟫ = x n`. -/
theorem inner_l2BasisVec_left (n : ℕ) (x : L2Nat) :
    ⟪l2BasisVec n, x⟫_ℂ = x n := by
  simp [l2BasisVec, lp.inner_single_left]

/-- Harmonic diagonal weight `(n + 1)⁻¹`. -/
noncomputable def harmonicWeight (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹

theorem harmonicWeight_pos (n : ℕ) : 0 < harmonicWeight n := by
  unfold harmonicWeight
  positivity

theorem harmonicWeight_nonneg (n : ℕ) : 0 ≤ harmonicWeight n :=
  (harmonicWeight_pos n).le

theorem harmonicWeight_le_one (n : ℕ) : harmonicWeight n ≤ 1 := by
  unfold harmonicWeight
  exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])

theorem harmonicWeight_antitone : Antitone harmonicWeight := by
  intro i j hij
  unfold harmonicWeight
  have hi : (0 : ℝ) < (i : ℝ) + 1 := by positivity
  have hle : (i : ℝ) + 1 ≤ (j : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hij 1
  exact inv_anti₀ hi hle

theorem tendsto_harmonicWeight_zero : Tendsto harmonicWeight atTop (𝓝 0) := by
  unfold harmonicWeight
  exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

/-- Helper: `‖x‖^2 = ∑' n, ‖x n‖^2` on `L2Nat`. -/
private theorem l2Nat_hasSum_norm_sq (x : L2Nat) : HasSum (fun n : ℕ => ‖x n‖ ^ 2) (‖x‖ ^ 2) := by
  have h := (lp.hasSum_inner (𝕜 := ℂ) x x).map Complex.reAddGroupHom Complex.continuous_re
  have hfun : (fun n : ℕ => Complex.reAddGroupHom ⟪x n, x n⟫_ℂ) = fun n => ‖x n‖ ^ 2 := by
    ext n
    change (⟪x n, x n⟫_ℂ).re = ‖x n‖ ^ 2
    simpa [-Complex.ofReal_pow] using (inner_self_eq_norm_sq (𝕜 := ℂ) (x n))
  have hlim : Complex.reAddGroupHom ⟪x, x⟫_ℂ = ‖x‖ ^ 2 := by
    change (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2
    simpa [-Complex.ofReal_pow] using (inner_self_eq_norm_sq (𝕜 := ℂ) x)
  rwa [Function.comp_def, hfun, hlim] at h

/-- Helper: pointwise bound `‖y n‖ ≤ C * ‖x n‖` on `L2Nat` implies `‖y‖ ≤ C * ‖x‖`. -/
private theorem l2Nat_norm_le_of_pointwise {C : ℝ} (hC : 0 ≤ C) {x y : L2Nat}
    (h : ∀ n : ℕ, ‖y n‖ ≤ C * ‖x n‖) : ‖y‖ ≤ C * ‖x‖ := by
  have hx := l2Nat_hasSum_norm_sq x
  have hy := l2Nat_hasSum_norm_sq y
  have hsq : ‖y‖ ^ 2 ≤ (C * ‖x‖) ^ 2 := by
    rw [mul_pow, ← hy.tsum_eq, ← hx.tsum_eq, ← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun n => ?_) hy.summable (hx.summable.mul_left (C ^ 2))
    have hn := h n
    have hnn : 0 ≤ C * ‖x n‖ := mul_nonneg hC (norm_nonneg _)
    nlinarith [norm_nonneg (y n)]
  nlinarith [norm_nonneg y, mul_nonneg hC (norm_nonneg x)]

private lemma memℓp_harmonicDiag (x : L2Nat) :
    Memℓp (fun n : ℕ => (harmonicWeight n : ℂ) * x n) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
  have hx := (l2Nat_hasSum_norm_sq x).summable
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) hx
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (harmonicWeight_nonneg n), mul_pow]
  have hle : harmonicWeight n ^ 2 ≤ 1 := by
    nlinarith [harmonicWeight_nonneg n, harmonicWeight_le_one n]
  nlinarith [sq_nonneg ‖x n‖]

/-- Linear map underlying the harmonic diagonal operator `(T x)_n = (n + 1)⁻¹ x_n` on `ℓ²(ℕ)`. -/
private noncomputable def harmonicDiagLinear : L2Nat →ₗ[ℂ] L2Nat where
  toFun x := ⟨fun n => (harmonicWeight n : ℂ) * x n, memℓp_harmonicDiag x⟩
  map_add' x y := by
    ext n
    change (harmonicWeight n : ℂ) * (x n + y n) =
      (harmonicWeight n : ℂ) * x n + (harmonicWeight n : ℂ) * y n
    ring
  map_smul' c x := by
    ext n
    change (harmonicWeight n : ℂ) * (c * x n) = c * ((harmonicWeight n : ℂ) * x n)
    ring

/-- The concrete infinite-dimensional compact diagonal operator `(T x)_n = (n + 1)⁻¹ x_n`
on `ℓ²(ℕ)`. -/
noncomputable def harmonicDiagOp : L2Nat →L[ℂ] L2Nat :=
  harmonicDiagLinear.mkContinuous 1 fun x => by
    refine l2Nat_norm_le_of_pointwise zero_le_one fun n => ?_
    change ‖(harmonicWeight n : ℂ) * x n‖ ≤ 1 * ‖x n‖
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (harmonicWeight_nonneg n)]
    exact mul_le_mul_of_nonneg_right (harmonicWeight_le_one n) (norm_nonneg _)

@[simp]
theorem harmonicDiagOp_apply (x : L2Nat) (n : ℕ) :
    harmonicDiagOp x n = (harmonicWeight n : ℂ) * x n := rfl

/-- `harmonicDiagOp` is symmetric (self-adjoint). -/
theorem harmonicDiagOp_isSymmetric : harmonicDiagOp.IsSymmetric := by
  intro x y
  have h1 := lp.hasSum_inner (𝕜 := ℂ) (harmonicDiagOp x) y
  have h2 := lp.hasSum_inner (𝕜 := ℂ) x (harmonicDiagOp y)
  have hfun : (fun n : ℕ => ⟪harmonicDiagOp x n, y n⟫_ℂ) =
      fun n => ⟪x n, harmonicDiagOp y n⟫_ℂ := by
    ext n
    simp only [harmonicDiagOp_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
    ring
  rw [hfun] at h1
  exact h1.unique h2

/-- `harmonicDiagOp` is positive. -/
theorem harmonicDiagOp_isPositive : harmonicDiagOp.IsPositive := by
  refine ⟨harmonicDiagOp_isSymmetric, fun x => ?_⟩
  have h := (lp.hasSum_inner (𝕜 := ℂ) (harmonicDiagOp x) x).map
    Complex.reAddGroupHom Complex.continuous_re
  have hfun : (fun n : ℕ => Complex.reAddGroupHom ⟪harmonicDiagOp x n, x n⟫_ℂ) =
      fun n => harmonicWeight n * ‖x n‖ ^ 2 := by
    ext n
    change (⟪harmonicDiagOp x n, x n⟫_ℂ).re = harmonicWeight n * ‖x n‖ ^ 2
    simp only [harmonicDiagOp_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
    have h1 : x n * ((harmonicWeight n : ℂ) * starRingEnd ℂ (x n)) =
        (harmonicWeight n : ℂ) * (x n * starRingEnd ℂ (x n)) := by ring
    rw [h1, Complex.re_ofReal_mul, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hsum : HasSum (fun n : ℕ => harmonicWeight n * ‖x n‖ ^ 2) (⟪harmonicDiagOp x, x⟫_ℂ).re := by
    rwa [Function.comp_def, hfun] at h
  change 0 ≤ (⟪harmonicDiagOp x, x⟫_ℂ).re
  rw [← hsum.tsum_eq]
  exact tsum_nonneg fun n => mul_nonneg (harmonicWeight_nonneg n) (sq_nonneg _)

/-- Eigenvalue action on the standard basis: `T e_n = (n + 1)⁻¹ e_n`. -/
theorem harmonicDiagOp_apply_basis (n : ℕ) :
    harmonicDiagOp (l2BasisVec n) = (harmonicWeight n : ℂ) • l2BasisVec n := by
  ext m
  simp only [harmonicDiagOp_apply, l2BasisVec, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    lp.single_apply, Pi.single_apply]
  split_ifs with h
  · subst h; ring
  · simp

/-- The `N`-th finite-rank diagonal truncation `∑_{k < N} (k + 1)⁻¹ ⟨e_k, ·⟩ e_k`. -/
noncomputable def harmonicPartialSum (N : ℕ) : L2Nat →L[ℂ] L2Nat :=
  ∑ k ∈ Finset.range N, (harmonicWeight k : ℂ) • rankOne ℂ (l2BasisVec k) (l2BasisVec k)

/-- Exact truncation norm bound: `‖harmonicDiagOp - harmonicPartialSum N‖ ≤ (N + 1)⁻¹`. -/
theorem norm_sub_harmonicPartialSum_le (N : ℕ) :
    ‖harmonicDiagOp - harmonicPartialSum N‖ ≤ harmonicWeight N := by
  refine ContinuousLinearMap.opNorm_le_bound _ (harmonicWeight_nonneg N) fun x => ?_
  refine l2Nat_norm_le_of_pointwise (harmonicWeight_nonneg N) fun n => ?_
  have hP : (harmonicPartialSum N x) n =
      if n < N then (harmonicWeight n : ℂ) * x n else 0 := by
    simp only [harmonicPartialSum, FunLike.coe_sum, Finset.sum_apply, smul_apply, rankOne_apply,
      inner_l2BasisVec_left, lp.coeFn_sum, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    simp only [l2BasisVec, lp.single_apply, Pi.single_apply]
    split_ifs with hlt
    · rw [Finset.sum_eq_single n]
      · simp
      · intro k _ hkn
        simp [hkn.symm]
      · intro hnot; exact absurd (Finset.mem_range.mpr hlt) hnot
    · refine Finset.sum_eq_zero fun k hk => ?_
      have hkn : n ≠ k := fun heq => hlt (heq ▸ Finset.mem_range.mp hk)
      simp [hkn]
  have hsub : ((harmonicDiagOp - harmonicPartialSum N) x) n =
      if n < N then 0 else (harmonicWeight n : ℂ) * x n := by
    simp only [sub_apply, lp.coeFn_sub, Pi.sub_apply, harmonicDiagOp_apply, hP]
    split_ifs <;> simp
  rw [hsub]
  split_ifs with hlt
  · rw [norm_zero]
    exact mul_nonneg (harmonicWeight_nonneg N) (norm_nonneg _)
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (harmonicWeight_nonneg n)]
    exact mul_le_mul_of_nonneg_right (harmonicWeight_antitone (Nat.le_of_not_lt hlt)) (norm_nonneg _)

/-- **Compactness of `harmonicDiagOp`:** it is the operator-norm limit of `harmonicPartialSum N`. -/
theorem harmonicDiagOp_isCompact : IsCompactOperator harmonicDiagOp := by
  have hlim : Tendsto harmonicPartialSum atTop (𝓝 harmonicDiagOp) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_) tendsto_harmonicWeight_zero
    rw [norm_sub_rev]
    exact norm_sub_harmonicPartialSum_le N
  refine isCompactOperator_of_tendsto hlim (Filter.Eventually.of_forall fun N => ?_)
  exact (hasRankLe_finset_sum_rankOne (Finset.range N) (fun k => (harmonicWeight k : ℂ))
    l2BasisVec l2BasisVec).isCompactOperator

/-- **Exact singular values of `harmonicDiagOp`:** `s_k(T) = (k + 1)⁻¹` for every `k : ℕ`. -/
theorem singularValue_harmonicDiagOp (k : ℕ) :
    singularValue harmonicDiagOp k = ((k : ℝ) + 1)⁻¹ := by
  have hu : Orthonormal ℂ (fun i : {n : ℕ // harmonicWeight n ≠ 0} => l2BasisVec i.1) :=
    l2BasisVec_orthonormal.comp _ Subtype.val_injective
  exact singularValue_eq_of_schmidt harmonicDiagOp_isCompact harmonicWeight_nonneg
    harmonicWeight_antitone hu hu harmonicDiagOp_apply_basis norm_sub_harmonicPartialSum_le k

/-- **Exact rank-`k` approximation error of `harmonicDiagOp`:**
`inf {‖T - F‖ : rank(F) ≤ k} = (k + 1)⁻¹`. -/
theorem approximationNumber_harmonicDiagOp (k : ℕ) :
    approximationNumber harmonicDiagOp k = ((k : ℝ) + 1)⁻¹ := by
  rw [← singularValue_eq_approximationNumber harmonicDiagOp_isCompact k,
    singularValue_harmonicDiagOp k]

/-- **Exact Courant–Fischer min-max value of `harmonicDiagOp`:**
`inf_{dim Vᗮ ≤ k} sup_{x ∈ V, ‖x‖ = 1} ‖T x‖ = (k + 1)⁻¹`. -/
theorem courantFischerMinMax_harmonicDiagOp (k : ℕ) :
    courantFischerMinMax harmonicDiagOp k = ((k : ℝ) + 1)⁻¹ := by
  rw [← singularValue_eq_courantFischerMinMax harmonicDiagOp_isCompact k,
    singularValue_harmonicDiagOp k]

/-! ### Non-Diagonal Rank-2 Weighted Shift Witness on `ℓ²(ℕ)` -/

/-- A concrete non-diagonal, non-self-adjoint rank-2 shift operator on `ℓ²(ℕ)`:
`S(e_0) = 3 e_1`, `S(e_1) = 2 e_2`, and `S(e_n) = 0` for `n ≥ 2`. -/
noncomputable def rankTwoShiftOp : L2Nat →L[ℂ] L2Nat :=
  (3 : ℂ) • rankOne ℂ (l2BasisVec 1) (l2BasisVec 0) +
    (2 : ℂ) • rankOne ℂ (l2BasisVec 2) (l2BasisVec 1)

theorem rankTwoShiftOp_hasRankLe : HasRankLe rankTwoShiftOp 2 :=
  ((hasRankLe_rankOne (l2BasisVec 1) (l2BasisVec 0)).smul 3).add
    ((hasRankLe_rankOne (l2BasisVec 2) (l2BasisVec 1)).smul 2)

theorem rankTwoShiftOp_isCompact : IsCompactOperator rankTwoShiftOp :=
  rankTwoShiftOp_hasRankLe.isCompactOperator

/-- `rankTwoShiftOp` is genuinely non-self-adjoint (`⟪S e_0, e_1⟫ = 3 ≠ 0 = ⟪e_0, S e_1⟫`). -/
theorem rankTwoShiftOp_not_isSymmetric : ¬ rankTwoShiftOp.IsSymmetric := by
  intro hS
  have h := hS.apply_clm (l2BasisVec 0) (l2BasisVec 1)
  have hL : ⟪rankTwoShiftOp (l2BasisVec 0), l2BasisVec 1⟫_ℂ = 3 := by
    have h01 : ⟪l2BasisVec 1, l2BasisVec 0⟫_ℂ = 0 :=
      (orthonormal_iff_ite.mp l2BasisVec_orthonormal 1 0).trans (by simp)
    simp [rankTwoShiftOp, rankOne_apply, h01, inner_smul_left,
      l2BasisVec_orthonormal.1 0, l2BasisVec_orthonormal.1 1]
    exact map_ofNat (starRingEnd ℂ) 3
  have hR : ⟪l2BasisVec 0, rankTwoShiftOp (l2BasisVec 1)⟫_ℂ = 0 := by
    have h01 : ⟪l2BasisVec 0, l2BasisVec 1⟫_ℂ = 0 :=
      (orthonormal_iff_ite.mp l2BasisVec_orthonormal 0 1).trans (by simp)
    have h02 : ⟪l2BasisVec 0, l2BasisVec 2⟫_ℂ = 0 :=
      (orthonormal_iff_ite.mp l2BasisVec_orthonormal 0 2).trans (by simp)
    simp [rankTwoShiftOp, rankOne_apply, h01, inner_smul_right, h02]
  rw [hL, hR] at h
  norm_num at h

private def rankTwoShiftSigma : ℕ → ℝ
  | 0 => 3
  | 1 => 2
  | _ + 2 => 0

/-- Exact singular values of the non-diagonal rank-2 shift: `s_0 = 3`, `s_1 = 2`, `s_{k+2} = 0`. -/
theorem singularValue_rankTwoShiftOp :
    singularValue rankTwoShiftOp 0 = 3 ∧
      singularValue rankTwoShiftOp 1 = 2 ∧
      ∀ k, singularValue rankTwoShiftOp (k + 2) = 0 := by
  let u : ℕ → L2Nat := fun n => l2BasisVec n
  let v : ℕ → L2Nat := fun n => l2BasisVec (n + 1)
  have hnn : ∀ k, 0 ≤ rankTwoShiftSigma k := by
    intro k; rcases k with _ | _ | k <;> simp [rankTwoShiftSigma]
  have hanti : Antitone rankTwoShiftSigma := by
    intro i j hij
    rcases i with _ | _ | i <;> rcases j with _ | _ | j <;>
      simp [rankTwoShiftSigma] <;> norm_num <;> omega
  have hu : Orthonormal ℂ (fun k : {n : ℕ // rankTwoShiftSigma n ≠ 0} => u k.1) :=
    l2BasisVec_orthonormal.comp _ Subtype.val_injective
  have hv : Orthonormal ℂ (fun k : {n : ℕ // rankTwoShiftSigma n ≠ 0} => v k.1) :=
    l2BasisVec_orthonormal.comp _ fun a b h => Subtype.ext (Nat.succ.inj h)
  have hact : ∀ k, rankTwoShiftOp (u k) = (rankTwoShiftSigma k : ℂ) • v k := by
    intro k
    have horth : ∀ a b : ℕ, a ≠ b → ⟪l2BasisVec a, l2BasisVec b⟫_ℂ = 0 := fun a b hab =>
      (orthonormal_iff_ite.mp l2BasisVec_orthonormal a b).trans (by simp [hab])
    rcases k with _ | _ | k
    · simp [u, v, rankTwoShiftOp, rankTwoShiftSigma, rankOne_apply,
        l2BasisVec_orthonormal.1 0, horth 1 0 (by decide)]
    · simp [u, v, rankTwoShiftOp, rankTwoShiftSigma, rankOne_apply,
        l2BasisVec_orthonormal.1 1, horth 0 1 (by decide)]
    · simp [u, v, rankTwoShiftOp, rankTwoShiftSigma, rankOne_apply,
        horth 0 (k + 2) (by omega), horth 1 (k + 2) (by omega)]
  have herr : ∀ k, ‖rankTwoShiftOp -
      ∑ i ∈ Finset.range k, (rankTwoShiftSigma i : ℂ) • rankOne ℂ (v i) (u i)‖ ≤
      rankTwoShiftSigma k := by
    intro k
    rcases k with _ | _ | k
    · simp only [Finset.range_zero, Finset.sum_empty, sub_zero, rankTwoShiftSigma]
      refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x => ?_
      have hnorm : ‖rankTwoShiftOp x‖ ^ 2 ≤ (3 * ‖x‖) ^ 2 := by
        have h1 : rankTwoShiftOp x =
            ((3 : ℂ) * x 0) • l2BasisVec 1 + ((2 : ℂ) * x 1) • l2BasisVec 2 := by
          simp [rankTwoShiftOp, rankOne_apply, inner_l2BasisVec_left, smul_smul]
        have h12 : ⟪l2BasisVec 1, l2BasisVec 2⟫_ℂ = 0 := by
          rw [orthonormal_iff_ite.mp l2BasisVec_orthonormal]; simp
        have horth : ⟪((3 : ℂ) * x 0) • l2BasisVec 1, ((2 : ℂ) * x 1) • l2BasisVec 2⟫_ℂ = 0 := by
          rw [inner_smul_left, inner_smul_right, h12]
          simp
        have hpy := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
        simp only [← sq, norm_smul, norm_mul, (l2BasisVec_orthonormal.1 1),
          (l2BasisVec_orthonormal.1 2), mul_one, Complex.norm_ofNat] at hpy
        rw [h1, hpy]
        have hx01 : ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 ≤ ‖x‖ ^ 2 := by
          have hs := l2Nat_hasSum_norm_sq x
          have hfin := sum_le_hasSum ({0, 1} : Finset ℕ) (fun _ _ => sq_nonneg _) hs
          simpa using hfin
        nlinarith [sq_nonneg ‖x 0‖, sq_nonneg ‖x 1‖]
      nlinarith [norm_nonneg (rankTwoShiftOp x), norm_nonneg x]
    · rw [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      simp only [rankTwoShiftSigma, u, v, zero_add, Complex.ofReal_ofNat]
      have hsub : rankTwoShiftOp - (3 : ℂ) • rankOne ℂ (l2BasisVec 1) (l2BasisVec 0) =
          (2 : ℂ) • rankOne ℂ (l2BasisVec 2) (l2BasisVec 1) := by
        simp [rankTwoShiftOp]
      rw [hsub, norm_smul, InnerProductSpace.norm_rankOne, l2BasisVec_orthonormal.1 2,
        l2BasisVec_orthonormal.1 1]
      norm_num
    · have hsum : ∑ i ∈ Finset.range (k + 2),
          (rankTwoShiftSigma i : ℂ) • rankOne ℂ (v i) (u i) = rankTwoShiftOp := by
        have hsplit : Finset.range (k + 2) =
            {0, 1} ∪ (Finset.range (k + 2) \ {0, 1}) := by
          ext m
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_sdiff,
            Finset.mem_range]
          omega
        rw [hsplit, Finset.sum_union Finset.disjoint_sdiff]
        have htail : ∑ i ∈ Finset.range (k + 2) \ {0, 1},
            (rankTwoShiftSigma i : ℂ) • rankOne ℂ (v i) (u i) = 0 := by
          refine Finset.sum_eq_zero fun i hi => ?_
          have hne0 : i ≠ 0 := by simp at hi; exact hi.2.1
          have hne1 : i ≠ 1 := by simp at hi; exact hi.2.2
          obtain ⟨m, rfl⟩ : ∃ m, i = m + 2 := ⟨i - 2, by omega⟩
          simp [rankTwoShiftSigma]
        rw [htail, add_zero, Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]
        simp [rankTwoShiftSigma, rankTwoShiftOp, u, v]
      rw [hsum, sub_self, norm_zero]
      simp [rankTwoShiftSigma]
  have hall := singularValue_eq_of_schmidt rankTwoShiftOp_isCompact hnn hanti hu hv hact herr
  exact ⟨hall 0, hall 1, fun k => hall (k + 2)⟩

/-! ### Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `harmonicDiagOp` has exact `s_0 = 1`, `s_4 = 1/5`, and
`rankTwoShiftOp` is non-symmetric with exact singular values `3, 2, 0`. -/
example :
    singularValue harmonicDiagOp 0 = 1 ∧
      approximationNumber harmonicDiagOp 4 = (5 : ℝ)⁻¹ ∧
      ¬ rankTwoShiftOp.IsSymmetric ∧
      singularValue rankTwoShiftOp 0 = 3 ∧
      singularValue rankTwoShiftOp 1 = 2 ∧
      singularValue rankTwoShiftOp 2 = 0 :=
  ⟨by simpa using singularValue_harmonicDiagOp 0,
    by norm_num [approximationNumber_harmonicDiagOp 4],
    rankTwoShiftOp_not_isSymmetric,
    singularValue_rankTwoShiftOp.1,
    singularValue_rankTwoShiftOp.2.1,
    singularValue_rankTwoShiftOp.2.2 0⟩

end Foundations.LibOp
