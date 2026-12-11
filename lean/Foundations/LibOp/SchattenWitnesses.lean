/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
/-
Foundations of `Lib-Op` (`standalone formalization`, Milestone M2):
Flagship Infinite-Dimensional `ℓ²(ℕ)` Schatten, Trace, Cyclicity, Hölder & Rotfel'd Witnesses.

Certifies concrete infinite-dimensional witnesses on `L2Nat := lp (fun _ : ℕ => ℂ) 2`:
1. Standard `HilbertBasis ℕ ℂ L2Nat` (`l2NatHilbertBasis`) matching `l2BasisVec`.
2. **`harmonicDiagOp` (`d_n = (n + 1)⁻¹`):**
   - `IsHilbertSchmidt harmonicDiagOp` with exact `hsNorm harmonicDiagOp ^ 2 = π^2 / 6`,
   - `¬ IsTraceClass harmonicDiagOp` (harmonic divergence separates `S_1 ⊊ S_2`!).
3. **`invSqDiagOp := harmonicDiagOp ∘L harmonicDiagOp` (`d_n = (n + 1)⁻²`):**
   - `IsTraceClass invSqDiagOp` with exact singular values `s_k = ((k + 1)^2)⁻¹`,
   - exact `traceNorm invSqDiagOp = π^2 / 6` and exact `opTrace invSqDiagOp = (π^2 / 6 : ℂ)`.
4. **Non-commuting trace cyclicity** on `ℓ²(ℕ)`:
   `harmonicDiagOp ∘L rankTwoShiftOp ≠ rankTwoShiftOp ∘L harmonicDiagOp` yet
   `opTrace (harmonicDiagOp ∘L rankTwoShiftOp) = opTrace (rankTwoShiftOp ∘L harmonicDiagOp)`.
5. **Infinite-dimensional Noncommutative Hölder & Rotfel'd witnesses**:
   - sharp `S_2 · S_2 → S_1` equality `‖H ∘L H‖_1 = ‖H‖_2 * ‖H‖_2 = π^2 / 6`,
   - `(p, q, r) = (3, 6, 2)` Noncommutative Hölder on `harmonicDiagOp`,
   - `p = 3/4` Rotfel'd quasi-triangle inequality on `invSqDiagOp + rankTwoShiftOp`.
-/
import Foundations.LibOp.NoncommutativeHolder
import Foundations.LibOp.Rotfeld
import Foundations.LibOp.Witnesses
import Mathlib.NumberTheory.ZetaValues

set_option autoImplicit false

namespace Foundations.LibOp

open ContinuousLinearMap InnerProductSpace Filter Topology
open scoped InnerProduct

/-! ### Standard `HilbertBasis` on `L2Nat = ℓ²(ℕ)` & Basel Sum -/

/-- The standard orthonormal Hilbert basis `{e_n}` of `L2Nat = ℓ²(ℕ)`. -/
noncomputable def l2NatHilbertBasis : HilbertBasis ℕ ℂ L2Nat :=
  HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ L2Nat)

theorem l2NatHilbertBasis_apply (n : ℕ) : l2NatHilbertBasis n = l2BasisVec n := by
  have h := l2NatHilbertBasis.repr_self n
  simpa [l2NatHilbertBasis, l2BasisVec] using h

/-- Shifted Basel sum: `∑'_{n : ℕ} ((n + 1 : ℝ)⁻¹)^2 = π^2 / 6`. -/
theorem hasSum_inv_succ_sq :
    HasSum (fun n : ℕ => (((n : ℝ) + 1)⁻¹) ^ 2) (Real.pi ^ 2 / 6) := by
  have hzeta := hasSum_zeta_two
  have hshift := (hasSum_nat_add_iff' 1 (f := fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2)).mpr hzeta
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_pow two_ne_zero, div_zero, sub_zero] at hshift
  refine hshift.congr_fun fun n => ?_
  push_cast
  rw [one_div, inv_pow]

/-! ### `harmonicDiagOp` ∈ `S_2 \ S_1` with `‖harmonicDiagOp‖_2^2 = π^2 / 6` -/

/-- **`harmonicDiagOp` is Hilbert–Schmidt (`IsHilbertSchmidt`).** -/
theorem isHilbertSchmidt_harmonicDiagOp : IsHilbertSchmidt harmonicDiagOp := by
  refine ⟨harmonicDiagOp_isCompact, ?_⟩
  have hfun : (fun n : ℕ => singularValue harmonicDiagOp n ^ (2 : ℝ)) =
      fun n : ℕ => (((n : ℝ) + 1)⁻¹) ^ 2 := by
    ext n
    rw [singularValue_harmonicDiagOp n, Real.rpow_two]
  rw [hfun]
  exact hasSum_inv_succ_sq.summable

/-- **Exact Hilbert–Schmidt norm squared:** `‖harmonicDiagOp‖_2^2 = π^2 / 6`. -/
theorem hsNorm_sq_harmonicDiagOp :
    hsNorm harmonicDiagOp ^ 2 = Real.pi ^ 2 / 6 := by
  rw [hsNorm_sq_eq_tsum_singularValue]
  have hfun : (fun n : ℕ => singularValue harmonicDiagOp n ^ 2) =
      fun n : ℕ => (((n : ℝ) + 1)⁻¹) ^ 2 := by
    ext n; rw [singularValue_harmonicDiagOp n]
  rw [hfun]
  exact hasSum_inv_succ_sq.tsum_eq

/-- **`harmonicDiagOp` is NOT trace-class (`¬ IsTraceClass`), separating `S_1 ⊊ S_2`.** -/
theorem not_isTraceClass_harmonicDiagOp : ¬ IsTraceClass harmonicDiagOp := by
  intro htc
  have hsum : Summable (fun n : ℕ => ((n : ℝ) + 1)⁻¹) := by
    have h1 := htc.2
    have hfun : (fun n : ℕ => singularValue harmonicDiagOp n ^ (1 : ℝ)) =
        fun n : ℕ => ((n : ℝ) + 1)⁻¹ := by
      ext n; rw [singularValue_harmonicDiagOp n, Real.rpow_one]
    rwa [hfun] at h1
  have hnat : Summable (fun n : ℕ => (n : ℝ)⁻¹) := by
    rw [← summable_nat_add_iff 1]
    refine hsum.congr fun n => ?_
    push_cast; rfl
  exact Real.not_summable_natCast_inv hnat

/-! ### `invSqDiagOp` (`d_n = (n + 1)⁻²`) ∈ `S_1` with Exact `opTrace = π^2 / 6` -/

/-- The inverse-square diagonal operator `(T x)_n = ((n + 1)^2)⁻¹ x_n` on `ℓ²(ℕ)`, realized as
`harmonicDiagOp ∘L harmonicDiagOp`. -/
noncomputable def invSqDiagOp : L2Nat →L[ℂ] L2Nat :=
  harmonicDiagOp ∘L harmonicDiagOp

@[simp]
theorem invSqDiagOp_apply (x : L2Nat) (n : ℕ) :
    invSqDiagOp x n = ((((n : ℝ) + 1)⁻¹ ^ 2 : ℝ) : ℂ) * x n := by
  change (harmonicWeight n : ℂ) * ((harmonicWeight n : ℂ) * x n) = _
  unfold harmonicWeight
  push_cast
  ring

theorem invSqDiagOp_isCompact : IsCompactOperator invSqDiagOp := by
  rw [invSqDiagOp, ContinuousLinearMap.coe_comp]
  exact harmonicDiagOp_isCompact.clm_comp harmonicDiagOp

theorem invSqDiagOp_isPositive : invSqDiagOp.IsPositive := by
  have hsym : ∀ a b : L2Nat, ⟪harmonicDiagOp a, b⟫_ℂ = ⟪a, harmonicDiagOp b⟫_ℂ :=
    harmonicDiagOp_isSymmetric
  refine ⟨fun x y => ?_, fun x => ?_⟩
  · change ⟪harmonicDiagOp (harmonicDiagOp x), y⟫_ℂ = ⟪x, harmonicDiagOp (harmonicDiagOp y)⟫_ℂ
    rw [hsym, hsym]
  · change 0 ≤ RCLike.re ⟪harmonicDiagOp (harmonicDiagOp x), x⟫_ℂ
    rw [hsym, inner_self_eq_norm_sq (𝕜 := ℂ)]
    exact sq_nonneg _

private theorem l2Nat_norm_le_of_pointwise' {C : ℝ} (hC : 0 ≤ C) {x y : L2Nat}
    (h : ∀ n : ℕ, ‖y n‖ ≤ C * ‖x n‖) : ‖y‖ ≤ C * ‖x‖ := by
  have hsq_of : ∀ z : L2Nat, HasSum (fun n : ℕ => ‖z n‖ ^ 2) (‖z‖ ^ 2) := fun z => by
    have h1 := hilbertBasis_hasSum_norm_sq_inner l2NatHilbertBasis z
    refine h1.congr_fun fun n => ?_
    rw [l2NatHilbertBasis_apply, inner_l2BasisVec_left]
  have hx := hsq_of x
  have hy := hsq_of y
  have hsq : ‖y‖ ^ 2 ≤ (C * ‖x‖) ^ 2 := by
    rw [mul_pow, ← hy.tsum_eq, ← hx.tsum_eq, ← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun n => ?_) hy.summable (hx.summable.mul_left (C ^ 2))
    nlinarith [h n, norm_nonneg (y n), mul_nonneg hC (norm_nonneg (x n))]
  nlinarith [norm_nonneg y, mul_nonneg hC (norm_nonneg x)]

/-- **`invSqDiagOp` is trace-class (`IsTraceClass`).** -/
theorem isTraceClass_invSqDiagOp : IsTraceClass invSqDiagOp :=
  isHilbertSchmidt_harmonicDiagOp.comp_isTraceClass isHilbertSchmidt_harmonicDiagOp

/-- Exact singular values of `invSqDiagOp`: `s_k(invSqDiagOp) = ((k + 1)⁻¹)^2`. -/
theorem singularValue_invSqDiagOp (k : ℕ) :
    singularValue invSqDiagOp k = (((k : ℝ) + 1)⁻¹) ^ 2 := by
  let σ : ℕ → ℝ := fun n => (((n : ℝ) + 1)⁻¹) ^ 2
  have hσ_nn : ∀ n, 0 ≤ σ n := fun _ => sq_nonneg _
  have hσ_anti : Antitone σ := fun i j hij =>
    pow_le_pow_left₀ (harmonicWeight_nonneg j) (harmonicWeight_antitone hij) 2
  have hu : Orthonormal ℂ (fun i : {n : ℕ // σ n ≠ 0} => l2BasisVec i.1) :=
    l2BasisVec_orthonormal.comp _ Subtype.val_injective
  have hact : ∀ n, invSqDiagOp (l2BasisVec n) = (σ n : ℂ) • l2BasisVec n := fun n => by
    rw [invSqDiagOp, comp_apply, harmonicDiagOp_apply_basis, map_smul, harmonicDiagOp_apply_basis,
      smul_smul]
    congr 1
    dsimp only [σ, harmonicWeight]
    push_cast; ring
  have herr : ∀ N, ‖invSqDiagOp -
      ∑ i ∈ Finset.range N, (σ i : ℂ) • rankOne ℂ (l2BasisVec i) (l2BasisVec i)‖ ≤ σ N := by
    intro N
    refine ContinuousLinearMap.opNorm_le_bound _ (hσ_nn N) fun x => ?_
    refine l2Nat_norm_le_of_pointwise' (hσ_nn N) fun n => ?_
    have hP : ((∑ i ∈ Finset.range N, (σ i : ℂ) • rankOne ℂ (l2BasisVec i) (l2BasisVec i)) x) n =
        if n < N then (σ n : ℂ) * x n else 0 := by
      simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, rankOne_apply,
        inner_l2BasisVec_left, lp.coeFn_sum, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
      simp only [l2BasisVec, lp.single_apply, Pi.single_apply]
      split_ifs with hlt
      · rw [Finset.sum_eq_single n]
        · simp
        · intro k _ hkn; simp [hkn.symm]
        · intro hnot; exact absurd (Finset.mem_range.mpr hlt) hnot
      · refine Finset.sum_eq_zero fun k hk => ?_
        have hkn : n ≠ k := fun heq => hlt (heq ▸ Finset.mem_range.mp hk)
        simp [hkn]
    have hsub : ((invSqDiagOp -
        ∑ i ∈ Finset.range N, (σ i : ℂ) • rankOne ℂ (l2BasisVec i) (l2BasisVec i)) x) n =
        if n < N then 0 else (σ n : ℂ) * x n := by
      simp only [sub_apply, lp.coeFn_sub, Pi.sub_apply, invSqDiagOp_apply, hP]
      split_ifs with hlt
      · dsimp only [σ]; ring
      · dsimp only [σ]; ring
    rw [hsub]
    split_ifs with hlt
    · rw [norm_zero]; exact mul_nonneg (hσ_nn N) (norm_nonneg _)
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hσ_nn n)]
      exact mul_le_mul_of_nonneg_right (hσ_anti (Nat.le_of_not_lt hlt)) (norm_nonneg _)
  exact singularValue_eq_of_schmidt invSqDiagOp_isCompact hσ_nn hσ_anti hu hu hact herr k

/-- **Exact trace norm:** `traceNorm invSqDiagOp = π^2 / 6`. -/
theorem traceNorm_invSqDiagOp : traceNorm invSqDiagOp = Real.pi ^ 2 / 6 := by
  rw [traceNorm_eq_tsum_singularValue]
  have hfun : singularValue invSqDiagOp = fun n : ℕ => (((n : ℝ) + 1)⁻¹) ^ 2 := by
    ext n; exact singularValue_invSqDiagOp n
  rw [hfun]
  exact hasSum_inv_succ_sq.tsum_eq

/-- **Exact trace value:** `opTrace invSqDiagOp = (π^2 / 6 : ℂ)`. -/
theorem opTrace_invSqDiagOp :
    opTrace invSqDiagOp = ((Real.pi ^ 2 / 6 : ℝ) : ℂ) := by
  rw [opTrace_of_isPositive invSqDiagOp_isPositive isTraceClass_invSqDiagOp, traceNorm_invSqDiagOp]

/-! ### Non-Commuting Cyclicity, Noncommutative Hölder & Rotfel'd Witnesses on `ℓ²(ℕ)` -/

/-- `harmonicDiagOp` and `rankTwoShiftOp` genuinely do NOT commute on `ℓ²(ℕ)`. -/
theorem harmonicDiagOp_not_comm_rankTwoShiftOp :
    harmonicDiagOp ∘L rankTwoShiftOp ≠ rankTwoShiftOp ∘L harmonicDiagOp := by
  intro heq
  have h := congrArg (fun A : L2Nat →L[ℂ] L2Nat => (A (l2BasisVec 0)) 1) heq
  have h01 : ⟪l2BasisVec 1, l2BasisVec 0⟫_ℂ = 0 :=
    (orthonormal_iff_ite.mp l2BasisVec_orthonormal 1 0).trans (by simp)
  have hL : ((harmonicDiagOp ∘L rankTwoShiftOp) (l2BasisVec 0)) 1 = (3 / 2 : ℂ) := by
    have hS0 : rankTwoShiftOp (l2BasisVec 0) = (3 : ℂ) • l2BasisVec 1 := by
      simp [rankTwoShiftOp, rankOne_apply, h01, l2BasisVec_orthonormal.1 0]
    rw [comp_apply, hS0, map_smul, harmonicDiagOp_apply_basis, smul_smul]
    simp [harmonicWeight, l2BasisVec]
    ring
  have hR : ((rankTwoShiftOp ∘L harmonicDiagOp) (l2BasisVec 0)) 1 = (3 : ℂ) := by
    have hS0 : rankTwoShiftOp (l2BasisVec 0) = (3 : ℂ) • l2BasisVec 1 := by
      simp [rankTwoShiftOp, rankOne_apply, h01, l2BasisVec_orthonormal.1 0]
    rw [comp_apply, harmonicDiagOp_apply_basis, map_smul, hS0, smul_smul]
    simp [harmonicWeight, l2BasisVec]
  rw [hL, hR] at h
  norm_num at h

/-- **Non-commuting trace cyclicity witness on `ℓ²(ℕ)`:**
`opTrace (harmonicDiagOp ∘L rankTwoShiftOp) = opTrace (rankTwoShiftOp ∘L harmonicDiagOp)`. -/
theorem opTrace_harmonicDiagOp_comp_rankTwoShiftOp_comm :
    opTrace (harmonicDiagOp ∘L rankTwoShiftOp) = opTrace (rankTwoShiftOp ∘L harmonicDiagOp) :=
  opTrace_comp_comm (rankTwoShiftOp_hasRankLe.isSchatten zero_lt_one) harmonicDiagOp

/-- **Noncommutative Hölder `(p, q, r) = (3, 6, 2)` witness on `ℓ²(ℕ)`:**
`‖harmonicDiagOp ∘L harmonicDiagOp‖_2 ≤ ‖harmonicDiagOp‖_3 * ‖harmonicDiagOp‖_6`. -/
theorem holder_3_6_2_harmonicDiagOp :
    schattenNorm 2 (harmonicDiagOp ∘L harmonicDiagOp) ≤
      schattenNorm 3 harmonicDiagOp * schattenNorm 6 harmonicDiagOp :=
  schattenNorm_comp_holder (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (isHilbertSchmidt_harmonicDiagOp.mono (by norm_num) (by norm_num))
    (isHilbertSchmidt_harmonicDiagOp.mono (by norm_num) (by norm_num))

/-- `invSqDiagOp ∈ S_{3/4}` (`((k + 1)⁻²)^{3/4} = (k + 1)^{-3/2}` is summable). -/
theorem isSchatten_three_fourths_invSqDiagOp : IsSchatten (3 / 4) invSqDiagOp := by
  refine ⟨invSqDiagOp_isCompact, ?_⟩
  have hfun : (fun n : ℕ => singularValue invSqDiagOp n ^ (3 / 4 : ℝ)) =
      fun n : ℕ => ((n : ℝ) + 1) ^ (-(3 / 2 : ℝ)) := by
    ext n
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [singularValue_invSqDiagOp n, inv_pow, ← Real.rpow_natCast,
      ← Real.rpow_neg hpos.le, ← Real.rpow_mul hpos.le]
    norm_num
  rw [hfun]
  have hp : Summable (fun n : ℕ => (n : ℝ) ^ (-(3 / 2 : ℝ))) := by
    have h := Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3 / 2)
    refine h.congr fun n => ?_
    rw [Real.rpow_neg (Nat.cast_nonneg n)]
  rw [← summable_nat_add_iff 1] at hp
  refine hp.congr fun n => ?_
  push_cast; rfl

/-- **Rotfel'd `p = 3/4` quasi-triangle witness on `ℓ²(ℕ)`:**
`‖invSqDiagOp + rankTwoShiftOp‖_{3/4}^{3/4} ≤ ‖invSqDiagOp‖_{3/4}^{3/4} + ‖rankTwoShiftOp‖_{3/4}^{3/4}`. -/
theorem rotfeld_three_fourths_invSqDiagOp_add_rankTwoShiftOp :
    schattenNorm (3 / 4) (invSqDiagOp + rankTwoShiftOp) ^ (3 / 4 : ℝ) ≤
      schattenNorm (3 / 4) invSqDiagOp ^ (3 / 4 : ℝ) +
        schattenNorm (3 / 4) rankTwoShiftOp ^ (3 / 4 : ℝ) :=
  schattenNorm_rpow_add_le_of_le_one (by norm_num) (by norm_num)
    isSchatten_three_fourths_invSqDiagOp
    (rankTwoShiftOp_hasRankLe.isSchatten (by norm_num))

/-! ### Concrete Non-Vacuity Witness -/

/-- Flagship infinite-dimensional `ℓ²(ℕ)` non-vacuity witness certifying:
- `harmonicDiagOp ∈ S_2 \ S_1` with `‖harmonicDiagOp‖_2^2 = π^2 / 6`;
- `invSqDiagOp ∈ S_1` with exact `opTrace invSqDiagOp = (π^2 / 6 : ℂ)`;
- non-commuting trace cyclicity `opTrace (H ∘L S) = opTrace (S ∘L H)` with `H ∘L S ≠ S ∘L H`;
- Noncommutative Hölder `(3, 6, 2)` and Rotfel'd `p = 3/4` subadditivity. -/
example :
    IsHilbertSchmidt harmonicDiagOp ∧
      hsNorm harmonicDiagOp ^ 2 = Real.pi ^ 2 / 6 ∧
      ¬ IsTraceClass harmonicDiagOp ∧
      IsTraceClass invSqDiagOp ∧
      opTrace invSqDiagOp = ((Real.pi ^ 2 / 6 : ℝ) : ℂ) ∧
      harmonicDiagOp ∘L rankTwoShiftOp ≠ rankTwoShiftOp ∘L harmonicDiagOp ∧
      opTrace (harmonicDiagOp ∘L rankTwoShiftOp) = opTrace (rankTwoShiftOp ∘L harmonicDiagOp) ∧
      schattenNorm 2 (harmonicDiagOp ∘L harmonicDiagOp) ≤
        schattenNorm 3 harmonicDiagOp * schattenNorm 6 harmonicDiagOp ∧
      schattenNorm (3 / 4) (invSqDiagOp + rankTwoShiftOp) ^ (3 / 4 : ℝ) ≤
        schattenNorm (3 / 4) invSqDiagOp ^ (3 / 4 : ℝ) +
          schattenNorm (3 / 4) rankTwoShiftOp ^ (3 / 4 : ℝ) :=
  ⟨isHilbertSchmidt_harmonicDiagOp,
    hsNorm_sq_harmonicDiagOp,
    not_isTraceClass_harmonicDiagOp,
    isTraceClass_invSqDiagOp,
    opTrace_invSqDiagOp,
    harmonicDiagOp_not_comm_rankTwoShiftOp,
    opTrace_harmonicDiagOp_comp_rankTwoShiftOp_comm,
    holder_3_6_2_harmonicDiagOp,
    rotfeld_three_fourths_invSqDiagOp_add_rankTwoShiftOp⟩

end Foundations.LibOp
