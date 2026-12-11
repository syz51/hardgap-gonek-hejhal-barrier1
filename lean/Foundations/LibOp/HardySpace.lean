/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
/-
Foundations of `Lib-Op` (`standalone formalization`, Milestone M4):
Hardy Space `H²(𝔻)`, Circle Space `L²(𝕋)`, Unilateral/Bilateral Shifts, Orthogonal Riesz
Decomposition `L²(𝕋) = H²(𝔻) ⊕ H²₋`, and Szegő Reproducing Kernel on `𝔻`.

1. **Discrete-Fourier Hilbert models:**
   - `H2Disk := L2Nat = ℓ²(ℕ, ℂ)` and `L2Circle := ℓ²(ℤ, ℂ)`, linked to Mathlib's circle space
     `Lp ℂ 2 (@AddCircle.haarAddCircle 1 _)` via the canonical unitary `fourierCircleEquiv`.
   - Unilateral shift `shiftOp`, adjoint backward shift `backwardShiftOp`, and unitary bilateral
     shift `bilateralShiftOp` on `L2Circle`.
2. **Orthogonal Riesz decomposition `L²(𝕋) = H²(𝔻) ⊕ H²₋`:**
   - Isometric embeddings `h2Embed`, `antiEmbed : H2Disk →ₗᵢ[ℂ] L2Circle` and their adjoint
     projections `rieszProj`, `antiProj : L2Circle →L[ℂ] H2Disk`, forming complementary orthogonal
     projections `rieszProjOp + antiProjOp = 1` with `antiProj ∘L U = S* ∘L antiProj`.
3. **Szegő reproducing kernel on `𝔻`:**
   - `szegoKernel w hw` (`‖w‖ < 1`) with `⟪szegoKernel w hw, f⟫_ℂ = h2Eval f w`,
     `‖szegoKernel w hw‖^2 = (1 - ‖w‖^2)⁻¹`, `k_w(z) = (1 - w̄ z)⁻¹`, and
     `h2Eval (shiftOp f) w = w * h2Eval f w`.
-/
import Foundations.LibOp.SchattenWitnesses
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecificLimits.Normed

set_option autoImplicit false

namespace Foundations.LibOp

open ContinuousLinearMap InnerProductSpace Filter Topology MeasureTheory AddCircle
open scoped InnerProduct

/-! ### Part 1: `H²(𝔻)` (`ℓ²(ℕ)`) & `L²(𝕋)` (`ℓ²(ℤ)`) with Mathlib Circle Equivalence -/

/-- The disk Hardy space `H²(𝔻)` realized via Taylor/Fourier coefficients in `ℓ²(ℕ, ℂ)`. -/
abbrev H2Disk : Type := L2Nat

/-- The circle Hilbert space `L²(𝕋)` realized via bilateral Fourier coefficients in `ℓ²(ℤ, ℂ)`. -/
abbrev L2Circle : Type := lp (fun _ : ℤ => ℂ) 2

/-- The `n`-th standard orthonormal basis vector `e_n` of `L2Circle = ℓ²(ℤ, ℂ)`. -/
noncomputable def l2CircleBasisVec (n : ℤ) : L2Circle :=
  lp.single 2 n (1 : ℂ)

/-- Standard `ℤ`-indexed Hilbert basis on `L2Circle = ℓ²(ℤ, ℂ)`. -/
noncomputable def l2CircleHilbertBasis : HilbertBasis ℤ ℂ L2Circle :=
  HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ L2Circle)

theorem l2CircleHilbertBasis_apply (n : ℤ) : l2CircleHilbertBasis n = l2CircleBasisVec n := by
  have h := l2CircleHilbertBasis.repr_self n
  simpa [l2CircleHilbertBasis, l2CircleBasisVec] using h

theorem inner_l2CircleBasisVec_left (n : ℤ) (u : L2Circle) :
    ⟪l2CircleBasisVec n, u⟫_ℂ = u n := by
  simp [l2CircleBasisVec, lp.inner_single_left]

/-- Canonical `Fact (0 < (1 : ℝ))` instance for the unit-period circle `AddCircle (1 : ℝ)`. -/
instance fact_one_pos_libOp : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩

/-- The circle `L²` space `Lp ℂ 2 (@AddCircle.haarAddCircle 1 _)` on `ℝ / ℤ`. -/
abbrev CircleL2 : Type := Lp ℂ 2 (@AddCircle.haarAddCircle (1 : ℝ) _)

/-- Canonical unitary equivalence `L²(𝕋, haar) ≃ₗᵢ[ℂ] ℓ²(ℤ)` given by Mathlib's `fourierBasis`. -/
noncomputable def fourierCircleEquiv : CircleL2 ≃ₗᵢ[ℂ] L2Circle :=
  (@fourierBasis (1 : ℝ) _).repr

theorem fourierCircleEquiv_apply (f : CircleL2) (n : ℤ) :
    fourierCircleEquiv f n = fourierCoeff (f : AddCircle (1 : ℝ) → ℂ) n :=
  fourierBasis_repr f n

/-- Helper: `‖x‖^2 = ∑' n, ‖x n‖^2` on `lp (fun _ : ι => ℂ) 2`. -/
theorem lp2_hasSum_norm_sq {ι : Type*} (x : lp (fun _ : ι => ℂ) 2) :
    HasSum (fun i : ι => ‖x i‖ ^ 2) (‖x‖ ^ 2) := by
  have h := (lp.hasSum_inner (𝕜 := ℂ) x x).map Complex.reAddGroupHom Complex.continuous_re
  have hfun : (fun i : ι => Complex.reAddGroupHom ⟪x i, x i⟫_ℂ) = fun i => ‖x i‖ ^ 2 := by
    ext i
    change (⟪x i, x i⟫_ℂ).re = ‖x i‖ ^ 2
    simpa [-Complex.ofReal_pow] using (inner_self_eq_norm_sq (𝕜 := ℂ) (x i))
  have hlim : Complex.reAddGroupHom ⟪x, x⟫_ℂ = ‖x‖ ^ 2 := by
    change (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2
    simpa [-Complex.ofReal_pow] using (inner_self_eq_norm_sq (𝕜 := ℂ) x)
  rwa [Function.comp_def, hfun, hlim] at h

theorem lp2_norm_sq_eq_tsum {ι : Type*} (x : lp (fun _ : ι => ℂ) 2) :
    ‖x‖ ^ 2 = ∑' i : ι, ‖x i‖ ^ 2 :=
  (lp2_hasSum_norm_sq x).tsum_eq.symm

/-- `Memℓp` criterion for `p = 2` from square-summability of norms. -/
theorem memℓp_two_of_summable_norm_sq {ι : Type*} {f : ι → ℂ}
    (hf : Summable (fun i : ι => ‖f i‖ ^ 2)) : Memℓp f 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hf

/-! ### Part 2: Unilateral Shift `S`, Backward Shift `S*`, and Bilateral Shift `U` -/

private lemma memℓp_shift (x : H2Disk) :
    Memℓp (fun n : ℕ => match n with | 0 => (0 : ℂ) | k + 1 => x k) 2 := by
  refine memℓp_two_of_summable_norm_sq ?_
  have hx := (lp2_hasSum_norm_sq x).summable
  rw [← summable_nat_add_iff 1]
  simpa using hx

private noncomputable def shiftLinear : H2Disk →ₗ[ℂ] H2Disk where
  toFun x := ⟨fun n => match n with | 0 => 0 | k + 1 => x k, memℓp_shift x⟩
  map_add' x y := by
    ext n
    cases n with
    | zero => change (0 : ℂ) = 0 + 0; simp
    | succ k => rfl
  map_smul' c x := by
    ext n
    cases n with
    | zero => change (0 : ℂ) = c * 0; simp
    | succ k => rfl

/-- The unilateral shift `S : H²(𝔻) →L[ℂ] H²(𝔻)` (`(S x)_0 = 0`, `(S x)_{n+1} = x_n`),
representing multiplication by `z` on `H²(𝔻)`. -/
noncomputable def shiftOp : H2Disk →L[ℂ] H2Disk :=
  shiftLinear.mkContinuous 1 fun x => by
    have hsq : ‖shiftLinear x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [lp2_norm_sq_eq_tsum, lp2_norm_sq_eq_tsum]
      have hs := (lp2_hasSum_norm_sq (shiftLinear x)).summable
      rw [hs.tsum_eq_zero_add]
      have h0 : ‖(shiftLinear x) 0‖ ^ 2 = 0 := by simp [shiftLinear]
      have hrest : (fun n : ℕ => ‖(shiftLinear x) (n + 1)‖ ^ 2) = fun n => ‖x n‖ ^ 2 := rfl
      rw [h0, zero_add, hrest]
    nlinarith [norm_nonneg (shiftLinear x), norm_nonneg x]

@[simp]
theorem shiftOp_apply_zero (x : H2Disk) : shiftOp x 0 = 0 := rfl

@[simp]
theorem shiftOp_apply_succ (x : H2Disk) (n : ℕ) : shiftOp x (n + 1) = x n := rfl

/-- The unilateral shift is an isometry: `‖S x‖ = ‖x‖`. -/
theorem norm_shiftOp_apply (x : H2Disk) : ‖shiftOp x‖ = ‖x‖ := by
  have hsq : ‖shiftOp x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [lp2_norm_sq_eq_tsum, lp2_norm_sq_eq_tsum]
    have hs := (lp2_hasSum_norm_sq (shiftOp x)).summable
    rw [hs.tsum_eq_zero_add]
    simp
  nlinarith [norm_nonneg (shiftOp x), norm_nonneg x]

theorem norm_shiftOp : ‖shiftOp‖ = 1 := by
  apply le_antisymm
  · exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
      rw [norm_shiftOp_apply, one_mul]
  · have h := shiftOp.le_opNorm (l2BasisVec 0)
    rw [norm_shiftOp_apply, l2BasisVec_orthonormal.1 0, mul_one] at h
    exact h

private lemma memℓp_backwardShift (x : H2Disk) :
    Memℓp (fun n : ℕ => x (n + 1)) 2 := by
  refine memℓp_two_of_summable_norm_sq ?_
  exact (summable_nat_add_iff 1).mpr (lp2_hasSum_norm_sq x).summable

private noncomputable def backwardShiftLinear : H2Disk →ₗ[ℂ] H2Disk where
  toFun x := ⟨fun n => x (n + 1), memℓp_backwardShift x⟩
  map_add' _ _ := by ext n; rfl
  map_smul' _ _ := by ext n; rfl

/-- The backward shift `S* : H²(𝔻) →L[ℂ] H²(𝔻)` (`(S* x)_n = x_{n+1}`). -/
noncomputable def backwardShiftOp : H2Disk →L[ℂ] H2Disk :=
  backwardShiftLinear.mkContinuous 1 fun x => by
    have hsq : ‖backwardShiftLinear x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [lp2_norm_sq_eq_tsum, lp2_norm_sq_eq_tsum]
      have hs := (lp2_hasSum_norm_sq x).summable
      rw [hs.tsum_eq_zero_add]
      have h0 : 0 ≤ ‖x 0‖ ^ 2 := sq_nonneg _
      have hrest : (fun n : ℕ => ‖backwardShiftLinear x n‖ ^ 2) = fun n => ‖x (n + 1)‖ ^ 2 := rfl
      rw [hrest]
      linarith
    nlinarith [norm_nonneg (backwardShiftLinear x), norm_nonneg x]

@[simp]
theorem backwardShiftOp_apply (x : H2Disk) (n : ℕ) : backwardShiftOp x n = x (n + 1) := rfl

/-- Adjoint duality: `⟪S x, y⟫ = ⟪x, S* y⟫`. -/
theorem inner_shiftOp_left (x y : H2Disk) :
    ⟪shiftOp x, y⟫_ℂ = ⟪x, backwardShiftOp y⟫_ℂ := by
  have h1 := lp.hasSum_inner (𝕜 := ℂ) (shiftOp x) y
  have h2 := lp.hasSum_inner (𝕜 := ℂ) x (backwardShiftOp y)
  have hshift := (hasSum_nat_add_iff' 1 (f := fun n => ⟪(shiftOp x) n, y n⟫_ℂ)).mpr h1
  simp only [Finset.sum_range_one, shiftOp_apply_zero, inner_zero_left, sub_zero] at hshift
  have hcongr : (fun n : ℕ => ⟪(shiftOp x) (n + 1), y (n + 1)⟫_ℂ) =
      fun n => ⟪x n, (backwardShiftOp y) n⟫_ℂ := rfl
  rw [hcongr] at hshift
  exact hshift.unique h2

/-- The Hilbert-space adjoint of `shiftOp` is `backwardShiftOp`. -/
@[simp]
theorem adjoint_shiftOp : shiftOp† = backwardShiftOp := by
  ext x n
  rw [← inner_l2BasisVec_left, ContinuousLinearMap.adjoint_inner_right, inner_shiftOp_left,
    inner_l2BasisVec_left]

@[simp]
theorem adjoint_backwardShiftOp : backwardShiftOp† = shiftOp := by
  rw [← adjoint_shiftOp, ContinuousLinearMap.adjoint_adjoint]

/-- Left inverse identity: `S* ∘L S = 1`. -/
@[simp]
theorem backwardShiftOp_comp_shiftOp :
    backwardShiftOp ∘L shiftOp = ContinuousLinearMap.id ℂ H2Disk := by
  ext x n; rfl

/-- Defect projection identity: `S ∘L S* = 1 - rankOne e_0 e_0`. -/
theorem shiftOp_comp_backwardShiftOp :
    shiftOp ∘L backwardShiftOp =
      ContinuousLinearMap.id ℂ H2Disk - rankOne ℂ (l2BasisVec 0) (l2BasisVec 0) := by
  ext x n
  cases n with
  | zero =>
    change (0 : ℂ) = x 0 - (rankOne ℂ (l2BasisVec 0) (l2BasisVec 0) x) 0
    rw [rankOne_apply, inner_l2BasisVec_left, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    have h0 : l2BasisVec 0 0 = 1 := by simp [l2BasisVec, lp.single_apply]
    rw [h0, mul_one, sub_self]
  | succ k =>
    change x (k + 1) = x (k + 1) - (rankOne ℂ (l2BasisVec 0) (l2BasisVec 0) x) (k + 1)
    rw [rankOne_apply, inner_l2BasisVec_left, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    have hk : l2BasisVec 0 (k + 1) = 0 := by simp [l2BasisVec, lp.single_apply]
    rw [hk, mul_zero, sub_zero]

@[simp]
theorem shiftOp_l2BasisVec (n : ℕ) : shiftOp (l2BasisVec n) = l2BasisVec (n + 1) := by
  ext k
  cases k with
  | zero => simp [l2BasisVec, lp.single_apply]
  | succ m =>
    change l2BasisVec n m = l2BasisVec (n + 1) (m + 1)
    simp [l2BasisVec, lp.single_apply, Pi.single_apply]

theorem shiftOp_pow_l2BasisVec (k n : ℕ) :
    (shiftOp ^ k) (l2BasisVec n) = l2BasisVec (n + k) := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [pow_succ']
    change shiftOp ((shiftOp ^ m) (l2BasisVec n)) = l2BasisVec (n + (m + 1))
    rw [ih, shiftOp_l2BasisVec]
    congr 1

/-! ### Part 3: Bilateral Shift `U` and Orthogonal Riesz Decomposition `L²(𝕋) = H² ⊕ H²₋` -/

private lemma memℓp_bilateralShift (u : L2Circle) : Memℓp (fun n : ℤ => u (n - 1)) 2 := by
  refine memℓp_two_of_summable_norm_sq ?_
  exact (Equiv.subRight (1 : ℤ)).summable_iff.mpr (lp2_hasSum_norm_sq u).summable

private noncomputable def bilateralShiftLinear : L2Circle →ₗ[ℂ] L2Circle where
  toFun u := ⟨fun n => u (n - 1), memℓp_bilateralShift u⟩
  map_add' _ _ := by ext n; rfl
  map_smul' _ _ := by ext n; rfl

/-- The bilateral shift `U : L²(𝕋) →L[ℂ] L²(𝕋)` (`(U u)_n = u_{n-1}`). -/
noncomputable def bilateralShiftOp : L2Circle →L[ℂ] L2Circle :=
  bilateralShiftLinear.mkContinuous 1 fun u => by
    have hsq : ‖bilateralShiftLinear u‖ ^ 2 = ‖u‖ ^ 2 := by
      rw [lp2_norm_sq_eq_tsum, lp2_norm_sq_eq_tsum]
      exact (Equiv.subRight (1 : ℤ)).tsum_eq (fun n => ‖u n‖ ^ 2)
    nlinarith [norm_nonneg (bilateralShiftLinear u), norm_nonneg u]

@[simp]
theorem bilateralShiftOp_apply (u : L2Circle) (n : ℤ) : bilateralShiftOp u n = u (n - 1) := rfl

private lemma memℓp_bilateralShiftInv (u : L2Circle) : Memℓp (fun n : ℤ => u (n + 1)) 2 := by
  refine memℓp_two_of_summable_norm_sq ?_
  exact (Equiv.addRight (1 : ℤ)).summable_iff.mpr (lp2_hasSum_norm_sq u).summable

private noncomputable def bilateralShiftInvLinear : L2Circle →ₗ[ℂ] L2Circle where
  toFun u := ⟨fun n => u (n + 1), memℓp_bilateralShiftInv u⟩
  map_add' _ _ := by ext n; rfl
  map_smul' _ _ := by ext n; rfl

/-- The inverse bilateral shift `U⁻¹ = U†` (`(U† u)_n = u_{n+1}`). -/
noncomputable def bilateralShiftInvOp : L2Circle →L[ℂ] L2Circle :=
  bilateralShiftInvLinear.mkContinuous 1 fun u => by
    have hsq : ‖bilateralShiftInvLinear u‖ ^ 2 = ‖u‖ ^ 2 := by
      rw [lp2_norm_sq_eq_tsum, lp2_norm_sq_eq_tsum]
      exact (Equiv.addRight (1 : ℤ)).tsum_eq (fun n => ‖u n‖ ^ 2)
    nlinarith [norm_nonneg (bilateralShiftInvLinear u), norm_nonneg u]

@[simp]
theorem bilateralShiftInvOp_apply (u : L2Circle) (n : ℤ) :
    bilateralShiftInvOp u n = u (n + 1) := rfl

@[simp]
theorem adjoint_bilateralShiftOp : bilateralShiftOp† = bilateralShiftInvOp := by
  ext u n
  rw [← inner_l2CircleBasisVec_left, ContinuousLinearMap.adjoint_inner_right]
  have heq : bilateralShiftOp (l2CircleBasisVec n) = l2CircleBasisVec (n + 1) := by
    ext k
    change l2CircleBasisVec n (k - 1) = l2CircleBasisVec (n + 1) k
    simp only [l2CircleBasisVec, lp.single_apply, Pi.single_apply]
    split_ifs with h1 h2 h2
    · rfl
    · omega
    · omega
    · rfl
  rw [heq, inner_l2CircleBasisVec_left]
  rfl

@[simp]
theorem bilateralShiftInvOp_comp_bilateralShiftOp :
    bilateralShiftInvOp ∘L bilateralShiftOp = ContinuousLinearMap.id ℂ L2Circle := by
  ext u n; simp

@[simp]
theorem bilateralShiftOp_comp_bilateralShiftInvOp :
    bilateralShiftOp ∘L bilateralShiftInvOp = ContinuousLinearMap.id ℂ L2Circle := by
  ext u n; simp

private lemma memℓp_h2Embed (x : H2Disk) :
    Memℓp (fun n : ℤ => if 0 ≤ n then x n.toNat else 0) 2 := by
  refine memℓp_two_of_summable_norm_sq ?_
  have hx := (lp2_hasSum_norm_sq x).summable
  have hcomp : Summable (fun n : ℕ => ‖(if 0 ≤ (n : ℤ) then x (n : ℤ).toNat else 0)‖ ^ 2) := by
    simpa using hx
  refine (Function.Injective.summable_iff Nat.cast_injective ?_).mp hcomp
  intro z hz
  have hneg : ¬ (0 ≤ z) := fun h0 => hz ⟨z.toNat, Int.toNat_of_nonneg h0⟩
  simp [hneg]

private noncomputable def h2EmbedLinear : H2Disk →ₗ[ℂ] L2Circle where
  toFun x := ⟨fun n => if 0 ≤ n then x n.toNat else 0, memℓp_h2Embed x⟩
  map_add' x y := by
    ext n
    change (if 0 ≤ n then (x + y) n.toNat else 0) =
      (if 0 ≤ n then x n.toNat else 0) + (if 0 ≤ n then y n.toNat else 0)
    split_ifs <;> simp
  map_smul' c x := by
    ext n
    change (if 0 ≤ n then (c • x) n.toNat else 0) =
      c * (if 0 ≤ n then x n.toNat else 0)
    split_ifs <;> simp

/-- Isometric embedding `H²(𝔻) ↪ L²(𝕋)` identifying `H²(𝔻)` with `{u ∈ ℓ²(ℤ) : u_n = 0 for n < 0}`. -/
noncomputable def h2Embed : H2Disk →ₗᵢ[ℂ] L2Circle where
  toLinearMap := h2EmbedLinear
  norm_map' x := by
    have hsq : ‖h2EmbedLinear x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [lp2_norm_sq_eq_tsum, lp2_norm_sq_eq_tsum]
      have hts := Function.Injective.tsum_eq Nat.cast_injective
        (f := fun z : ℤ => ‖h2EmbedLinear x z‖ ^ 2)
        (fun z hz => by
          have h0 : 0 ≤ z := by
            by_contra hneg
            apply hz
            change ‖if 0 ≤ z then x z.toNat else 0‖ ^ 2 = 0
            simp [hneg]
          exact ⟨z.toNat, Int.toNat_of_nonneg h0⟩)
      rw [← hts]
      refine tsum_congr fun n => ?_
      change ‖if 0 ≤ (n : ℤ) then x (n : ℤ).toNat else 0‖ ^ 2 = ‖x n‖ ^ 2
      simp
    nlinarith [norm_nonneg (h2EmbedLinear x), norm_nonneg x]

@[simp]
theorem h2Embed_apply_natCast (x : H2Disk) (n : ℕ) : h2Embed x (n : ℤ) = x n := by
  change (if 0 ≤ (n : ℤ) then x (n : ℤ).toNat else 0) = x n
  simp

@[simp]
theorem h2Embed_apply_negSucc (x : H2Disk) (n : ℕ) :
    h2Embed x (-(n + 1 : ℤ)) = 0 := by
  change (if 0 ≤ -(n + 1 : ℤ) then x (-(n + 1 : ℤ)).toNat else 0) = 0
  split_ifs with h
  · omega
  · rfl

private lemma memℓp_antiEmbed (x : H2Disk) :
    Memℓp (fun n : ℤ => if n < 0 then x (-n - 1).toNat else 0) 2 := by
  refine memℓp_two_of_summable_norm_sq ?_
  have hx := (lp2_hasSum_norm_sq x).summable
  let ι : ℕ → ℤ := fun k => -(k + 1 : ℤ)
  have hinj : Function.Injective ι := fun a b h => by dsimp [ι] at h; omega
  have hcomp : Summable (fun k : ℕ => ‖(if ι k < 0 then x (-ι k - 1).toNat else 0)‖ ^ 2) := by
    refine hx.congr fun k => ?_
    have hlt : ι k < 0 := by dsimp [ι]; omega
    have hidx : (-ι k - 1).toNat = k := by dsimp [ι]; omega
    simp [hlt, hidx]
  refine (hinj.summable_iff ?_).mp hcomp
  intro z hz
  have hge : ¬ (z < 0) := fun hlt => hz ⟨(-z - 1).toNat, by dsimp [ι]; omega⟩
  simp [hge]

private noncomputable def antiEmbedLinear : H2Disk →ₗ[ℂ] L2Circle where
  toFun x := ⟨fun n => if n < 0 then x (-n - 1).toNat else 0, memℓp_antiEmbed x⟩
  map_add' x y := by
    ext n
    change (if n < 0 then (x + y) (-n - 1).toNat else 0) =
      (if n < 0 then x (-n - 1).toNat else 0) + (if n < 0 then y (-n - 1).toNat else 0)
    split_ifs
    · exact lp.coeFn_add x y ▸ rfl
    · simp
  map_smul' c x := by
    ext n
    change (if n < 0 then (c • x) (-n - 1).toNat else 0) =
      c * (if n < 0 then x (-n - 1).toNat else 0)
    split_ifs
    · exact lp.coeFn_smul c x ▸ rfl
    · simp

/-- Isometric anti-analytic embedding `J : H²(𝔻) ↪ L²(𝕋)` sending `e_k ↦ e_{-(k+1)}`. -/
noncomputable def antiEmbed : H2Disk →ₗᵢ[ℂ] L2Circle where
  toLinearMap := antiEmbedLinear
  norm_map' x := by
    have hsq : ‖antiEmbedLinear x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [lp2_norm_sq_eq_tsum, lp2_norm_sq_eq_tsum]
      let ι : ℕ → ℤ := fun k => -(k + 1 : ℤ)
      have hinj : Function.Injective ι := fun a b h => by dsimp [ι] at h; omega
      have hts := hinj.tsum_eq (f := fun z : ℤ => ‖antiEmbedLinear x z‖ ^ 2)
        (fun z hz => by
          have hlt : z < 0 := by
            by_contra hge
            apply hz
            change ‖if z < 0 then x (-z - 1).toNat else 0‖ ^ 2 = 0
            simp [hge]
          exact ⟨(-z - 1).toNat, by dsimp [ι]; omega⟩)
      rw [← hts]
      refine tsum_congr fun k => ?_
      change ‖if ι k < 0 then x (-ι k - 1).toNat else 0‖ ^ 2 = ‖x k‖ ^ 2
      have hlt : ι k < 0 := by dsimp [ι]; omega
      have hidx : (-ι k - 1).toNat = k := by dsimp [ι]; omega
      simp only [hlt, ↓reduceIte, hidx]
    nlinarith [norm_nonneg (antiEmbedLinear x), norm_nonneg x]

@[simp]
theorem antiEmbed_apply_negSucc (x : H2Disk) (n : ℕ) :
    antiEmbed x (-(n + 1 : ℤ)) = x n := by
  change (if (-(n + 1 : ℤ)) < 0 then x (-(-(n + 1 : ℤ)) - 1).toNat else 0) = x n
  have hlt : (-(n + 1 : ℤ)) < 0 := by omega
  have hidx : (-(-(n + 1 : ℤ)) - 1).toNat = n := by omega
  simp only [hlt, ↓reduceIte, hidx]

@[simp]
theorem antiEmbed_apply_natCast (x : H2Disk) (n : ℕ) : antiEmbed x (n : ℤ) = 0 := by
  change (if (n : ℤ) < 0 then x (-(n : ℤ) - 1).toNat else 0) = 0
  have hge : ¬ ((n : ℤ) < 0) := by omega
  simp only [hge, ↓reduceIte]

/-- The Riesz coordinate restriction `P₊ : L²(𝕋) →L[ℂ] H²(𝔻)` (`(P₊ u)_n = u_n`). -/
noncomputable def rieszProj : L2Circle →L[ℂ] H2Disk :=
  h2Embed.toContinuousLinearMap†

/-- The flipped anti-analytic projection `J P₋ : L²(𝕋) →L[ℂ] H²(𝔻)` (`(J P₋ u)_n = u_{-(n+1)}`). -/
noncomputable def antiProj : L2Circle →L[ℂ] H2Disk :=
  antiEmbed.toContinuousLinearMap†

@[simp]
theorem rieszProj_apply (u : L2Circle) (n : ℕ) : rieszProj u n = u (n : ℤ) := by
  rw [← inner_l2BasisVec_left, rieszProj, ContinuousLinearMap.adjoint_inner_right]
  have hvec : h2Embed.toContinuousLinearMap (l2BasisVec n) = l2CircleBasisVec (n : ℤ) := by
    ext z
    change (if 0 ≤ z then l2BasisVec n z.toNat else 0) = l2CircleBasisVec (n : ℤ) z
    simp only [l2BasisVec, l2CircleBasisVec, lp.single_apply, Pi.single_apply]
    split_ifs <;> first | rfl | omega
  rw [hvec, inner_l2CircleBasisVec_left]

@[simp]
theorem antiProj_apply (u : L2Circle) (n : ℕ) : antiProj u n = u (-(n + 1 : ℤ)) := by
  rw [← inner_l2BasisVec_left, antiProj, ContinuousLinearMap.adjoint_inner_right]
  have hvec : antiEmbed.toContinuousLinearMap (l2BasisVec n) = l2CircleBasisVec (-(n + 1 : ℤ)) := by
    ext z
    change (if z < 0 then l2BasisVec n (-z - 1).toNat else 0) = l2CircleBasisVec (-(n + 1 : ℤ)) z
    simp only [l2BasisVec, l2CircleBasisVec, lp.single_apply, Pi.single_apply]
    split_ifs <;> first | rfl | omega
  rw [hvec, inner_l2CircleBasisVec_left]

@[simp]
theorem rieszProj_comp_h2Embed :
    rieszProj ∘L h2Embed.toContinuousLinearMap = ContinuousLinearMap.id ℂ H2Disk := by
  ext x n; simp

@[simp]
theorem antiProj_comp_antiEmbed :
    antiProj ∘L antiEmbed.toContinuousLinearMap = ContinuousLinearMap.id ℂ H2Disk := by
  ext x n; simp

@[simp]
theorem antiProj_comp_h2Embed :
    antiProj ∘L h2Embed.toContinuousLinearMap = 0 := by
  ext x n; simp

@[simp]
theorem rieszProj_comp_antiEmbed :
    rieszProj ∘L antiEmbed.toContinuousLinearMap = 0 := by
  ext x n; simp

theorem norm_rieszProj_le : ‖rieszProj‖ ≤ 1 := by
  rw [rieszProj, ContinuousLinearMap.adjoint.norm_map]
  exact h2Embed.norm_toContinuousLinearMap_le

theorem norm_antiProj_le : ‖antiProj‖ ≤ 1 := by
  rw [antiProj, ContinuousLinearMap.adjoint.norm_map]
  exact antiEmbed.norm_toContinuousLinearMap_le

/-- The orthogonal Riesz projection `P₊ : L²(𝕋) →L[ℂ] L²(𝕋)` onto `H²(𝔻)`. -/
noncomputable def rieszProjOp : L2Circle →L[ℂ] L2Circle :=
  h2Embed.toContinuousLinearMap ∘L rieszProj

/-- The complementary orthogonal projection `I - P₊ : L²(𝕋) →L[ℂ] L²(𝕋)` onto `H²₋`. -/
noncomputable def antiProjOp : L2Circle →L[ℂ] L2Circle :=
  antiEmbed.toContinuousLinearMap ∘L antiProj

theorem rieszProjOp_add_antiProjOp :
    rieszProjOp + antiProjOp = ContinuousLinearMap.id ℂ L2Circle := by
  ext u z
  change (if 0 ≤ z then rieszProj u z.toNat else 0) +
      (if z < 0 then antiProj u (-z - 1).toNat else 0) = u z
  by_cases hz : 0 ≤ z
  · have hlt : ¬ (z < 0) := by omega
    simp only [hz, hlt, ↓reduceIte, add_zero, rieszProj_apply, Int.toNat_of_nonneg hz]
  · have hlt : z < 0 := by omega
    have hidx : -(((-z - 1).toNat : ℤ) + 1) = z := by omega
    simp only [hz, hlt, ↓reduceIte, zero_add, antiProj_apply, hidx]

theorem antiProjOp_eq_one_sub_rieszProjOp :
    antiProjOp = ContinuousLinearMap.id ℂ L2Circle - rieszProjOp := by
  rw [← rieszProjOp_add_antiProjOp]; abel

@[simp]
theorem adjoint_rieszProjOp : rieszProjOp† = rieszProjOp := by
  simp [rieszProjOp, rieszProj, ContinuousLinearMap.adjoint_comp]

@[simp]
theorem rieszProjOp_comp_self : rieszProjOp ∘L rieszProjOp = rieszProjOp := by
  unfold rieszProjOp
  rw [ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc rieszProj,
    rieszProj_comp_h2Embed, ContinuousLinearMap.id_comp]

theorem norm_rieszProjOp_le : ‖rieszProjOp‖ ≤ 1 := by
  calc
    ‖rieszProjOp‖ ≤ ‖h2Embed.toContinuousLinearMap‖ * ‖rieszProj‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * 1 := mul_le_mul h2Embed.norm_toContinuousLinearMap_le norm_rieszProj_le
        (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

theorem norm_antiProjOp_le : ‖antiProjOp‖ ≤ 1 := by
  calc
    ‖antiProjOp‖ ≤ ‖antiEmbed.toContinuousLinearMap‖ * ‖antiProj‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * 1 := mul_le_mul antiEmbed.norm_toContinuousLinearMap_le norm_antiProj_le
        (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-- Shift intertwining on `H²(𝔻) ↪ L²(𝕋)`: `U ∘ h2Embed = h2Embed ∘ S`. -/
theorem bilateralShiftOp_comp_h2Embed :
    bilateralShiftOp ∘L h2Embed.toContinuousLinearMap =
      h2Embed.toContinuousLinearMap ∘L shiftOp := by
  ext x z
  change (if 0 ≤ z - 1 then x (z - 1).toNat else 0) =
    if 0 ≤ z then shiftOp x z.toNat else 0
  by_cases hz : 0 ≤ z
  · cases hzn : z.toNat with
    | zero =>
      have hz0 : z = 0 := by omega
      subst hz0
      have h1 : ¬ ((0 : ℤ) ≤ 0 - 1) := by omega
      have h2 : (0 : ℤ) ≤ 0 := le_rfl
      simp only [h1, h2, ↓reduceIte, shiftOp_apply_zero]
    | succ k =>
      have hz1 : 0 ≤ z - 1 := by omega
      have hidx : (z - 1).toNat = k := by omega
      simp only [hz1, hz, ↓reduceIte, hidx, shiftOp_apply_succ]
  · have hz1 : ¬ (0 ≤ z - 1) := by omega
    simp only [hz1, hz, ↓reduceIte]

/-- Anti-analytic Hankel intertwining on `L²(𝕋) → H²(𝔻)`: `antiProj ∘ U = S* ∘ antiProj`. -/
theorem antiProj_comp_bilateralShiftOp :
    antiProj ∘L bilateralShiftOp = backwardShiftOp ∘L antiProj := by
  ext u n
  simp only [ContinuousLinearMap.comp_apply, antiProj_apply, bilateralShiftOp_apply,
    backwardShiftOp_apply]
  congr 1

/-! ### Part 4: Szegő Reproducing Kernel on the Unit Disk `𝔻` -/

private lemma memℓp_szego {w : ℂ} (hw : ‖w‖ < 1) :
    Memℓp (fun n : ℕ => (starRingEnd ℂ w) ^ n) 2 := by
  refine memℓp_two_of_summable_norm_sq ?_
  have hfun : (fun n : ℕ => ‖(starRingEnd ℂ w) ^ n‖ ^ 2) = fun n => (‖w‖ ^ 2) ^ n := by
    ext n; rw [norm_pow, Complex.norm_conj, ← pow_mul, mul_comm, pow_mul]
  rw [hfun]
  exact summable_geometric_of_lt_one (sq_nonneg _) (by nlinarith [norm_nonneg w])

/-- The Szegő reproducing kernel `k_w ∈ H²(𝔻)` at `w ∈ 𝔻` (`‖w‖ < 1`). -/
noncomputable def szegoKernel (w : ℂ) (hw : ‖w‖ < 1) : H2Disk :=
  ⟨fun n => (starRingEnd ℂ w) ^ n, memℓp_szego hw⟩

@[simp]
theorem szegoKernel_apply (w : ℂ) (hw : ‖w‖ < 1) (n : ℕ) :
    szegoKernel w hw n = (starRingEnd ℂ w) ^ n := rfl

/-- Analytic point evaluation `f(w) = ∑' n, f_n w^n` of `f ∈ H²(𝔻)` at `w ∈ ℂ`. -/
noncomputable def h2Eval (f : H2Disk) (w : ℂ) : ℂ :=
  ∑' n : ℕ, f n * w ^ n

/-- **Szegő Reproducing Formula on `H²(𝔻)`:** `⟪k_w, f⟫_ℂ = f(w)` for all `f ∈ H²(𝔻)`, `‖w‖ < 1`. -/
theorem inner_szegoKernel_eq_h2Eval (f : H2Disk) {w : ℂ} (hw : ‖w‖ < 1) :
    ⟪szegoKernel w hw, f⟫_ℂ = h2Eval f w := by
  have h := lp.hasSum_inner (𝕜 := ℂ) (szegoKernel w hw) f
  have hfun : (fun n : ℕ => ⟪szegoKernel w hw n, f n⟫_ℂ) = fun n => f n * w ^ n := by
    ext n
    simp only [szegoKernel_apply, RCLike.inner_apply, map_pow, starRingEnd_self_apply]
  rw [hfun] at h
  exact h.tsum_eq.symm

/-- Exact squared norm of the Szegő kernel: `‖k_w‖^2 = (1 - ‖w‖^2)⁻¹`. -/
theorem norm_sq_szegoKernel {w : ℂ} (hw : ‖w‖ < 1) :
    ‖szegoKernel w hw‖ ^ 2 = (1 - ‖w‖ ^ 2)⁻¹ := by
  rw [lp2_norm_sq_eq_tsum]
  have hfun : (fun n : ℕ => ‖szegoKernel w hw n‖ ^ 2) = fun n => (‖w‖ ^ 2) ^ n := by
    ext n; simp [norm_pow, ← pow_mul, mul_comm]
  rw [hfun]
  exact tsum_geometric_of_lt_one (sq_nonneg _) (by nlinarith [norm_nonneg w])

/-- Closed-form Szegő kernel evaluation: `k_w(z) = (1 - w̄ z)⁻¹` for `‖w‖ < 1`, `‖z‖ < 1`. -/
theorem h2Eval_szegoKernel {w z : ℂ} (hw : ‖w‖ < 1) (hz : ‖z‖ < 1) :
    h2Eval (szegoKernel w hw) z = (1 - starRingEnd ℂ w * z)⁻¹ := by
  unfold h2Eval
  have hfun : (fun n : ℕ => szegoKernel w hw n * z ^ n) = fun n => (starRingEnd ℂ w * z) ^ n := by
    ext n; simp [mul_pow]
  rw [hfun]
  have hlt : ‖starRingEnd ℂ w * z‖ < 1 := by
    rw [norm_mul, Complex.norm_conj]
    nlinarith [norm_nonneg w, norm_nonneg z]
  exact tsum_geometric_of_norm_lt_one hlt

/-- Sharp point-evaluation bound on `H²(𝔻)`: `‖f(w)‖ ≤ (1 - ‖w‖^2)^(-1/2) ‖f‖`. -/
theorem norm_h2Eval_le (f : H2Disk) {w : ℂ} (hw : ‖w‖ < 1) :
    ‖h2Eval f w‖ ≤ Real.sqrt (1 - ‖w‖ ^ 2)⁻¹ * ‖f‖ := by
  rw [← inner_szegoKernel_eq_h2Eval f hw]
  calc
    ‖⟪szegoKernel w hw, f⟫_ℂ‖ ≤ ‖szegoKernel w hw‖ * ‖f‖ := norm_inner_le_norm _ _
    _ = Real.sqrt (1 - ‖w‖ ^ 2)⁻¹ * ‖f‖ := by
      rw [← norm_sq_szegoKernel hw, Real.sqrt_sq (norm_nonneg _)]

/-- Evaluation of the unilateral shift: `(S f)(w) = w * f(w)` for `‖w‖ < 1`. -/
theorem h2Eval_shiftOp (f : H2Disk) {w : ℂ} (hw : ‖w‖ < 1) :
    h2Eval (shiftOp f) w = w * h2Eval f w := by
  rw [← inner_szegoKernel_eq_h2Eval (shiftOp f) hw, ← inner_szegoKernel_eq_h2Eval f hw]
  have h1 := lp.hasSum_inner (𝕜 := ℂ) (szegoKernel w hw) (shiftOp f)
  have h2 := (lp.hasSum_inner (𝕜 := ℂ) (szegoKernel w hw) f).mul_left w
  have hshift := (hasSum_nat_add_iff' 1
    (f := fun n => ⟪szegoKernel w hw n, (shiftOp f) n⟫_ℂ)).mpr h1
  simp only [Finset.sum_range_one, shiftOp_apply_zero, inner_zero_right, sub_zero] at hshift
  have hcongr : (fun n : ℕ => ⟪szegoKernel w hw (n + 1), (shiftOp f) (n + 1)⟫_ℂ) =
      fun n => w * ⟪szegoKernel w hw n, f n⟫_ℂ := by
    ext n
    simp only [szegoKernel_apply, shiftOp_apply_succ, RCLike.inner_apply, pow_succ, map_mul,
      map_pow, starRingEnd_self_apply]
    ring
  rw [hcongr] at hshift
  exact hshift.unique h2

@[simp]
theorem h2Eval_l2BasisVec (n : ℕ) (w : ℂ) : h2Eval (l2BasisVec n) w = w ^ n := by
  unfold h2Eval
  rw [tsum_eq_single n]
  · simp [l2BasisVec, lp.single_apply]
  · intro m hm
    simp [l2BasisVec, lp.single_apply, hm]

/-! ### Concrete Non-Vacuity Witness -/

/-- Witness: Szegő kernel norm `‖k_{1/2}‖^2 = 4/3`, shift isometry `‖S‖ = 1`, and Riesz
complementary projection decomposition `P₊ + P₋ = I`. -/
example :
    ‖shiftOp‖ = 1 ∧
      ‖szegoKernel (1 / 2 : ℂ) (by norm_num)‖ ^ 2 = 4 / 3 ∧
      rieszProjOp + antiProjOp = ContinuousLinearMap.id ℂ L2Circle := by
  refine ⟨norm_shiftOp, ?_, rieszProjOp_add_antiProjOp⟩
  rw [norm_sq_szegoKernel]; norm_num

end Foundations.LibOp
