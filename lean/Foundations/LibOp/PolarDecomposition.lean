/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
/-
Foundations of `Lib-Op` (`standalone formalization`, Milestone M1):
Operator Modulus `|T| = (T† ∘L T)^(1/2)` & Polar Decomposition `T = U ∘L |T|`.

For any bounded operator `T : H₁ →L[ℂ] H₂` between complex Hilbert spaces:
1. Defines `absOp T := CFC.sqrt (T† ∘L T) : H₁ →L[ℂ] H₁` and proves `0 ≤ absOp T`,
   `(absOp T).IsPositive`, `IsSelfAdjoint (absOp T)`, `absOp T ∘L absOp T = T† ∘L T`,
   `‖absOp T x‖ = ‖T x‖`, and `ker (absOp T) = ker T`.
2. Constructs the canonical partial isometry `polarPartialIsometry T : H₁ →L[ℂ] H₂`
   with initial space `polarInitialSpace T := (range (absOp T)).topologicalClosure = (ker T)ᗮ`,
   proving `U ∘L absOp T = T`, `U† ∘L T = absOp T`,
   `U† ∘L U = (polarInitialSpace T).starProjection`, `U ∘L U† ∘L U = U`,
   `‖U y‖ = ‖y‖` for `y ∈ polarInitialSpace T`, `U y = 0` for `y ∈ ker T`, and `‖U‖ ≤ 1`.
3. Deduces immediately that when `T` is compact, `absOp T = U† ∘L T` is compact.
-/
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

set_option autoImplicit false

namespace Foundations.LibOp

open ContinuousLinearMap InnerProductSpace
open scoped InnerProduct

section PolarDecomposition

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]

/-- The operator modulus `|T| := (T† ∘L T)^(1/2)` defined via the continuous functional calculus. -/
noncomputable def absOp (T : H₁ →L[ℂ] H₂) : H₁ →L[ℂ] H₁ :=
  CFC.sqrt (T† ∘L T)

/-- `T† ∘L T` is nonnegative in the Loewner / `StarOrderedRing` order. -/
theorem adjoint_comp_self_nonneg (T : H₁ →L[ℂ] H₂) : (0 : H₁ →L[ℂ] H₁) ≤ T† ∘L T :=
  ContinuousLinearMap.nonneg_iff_isPositive.mpr (ContinuousLinearMap.isPositive_adjoint_comp_self T)

/-- `0 ≤ |T|` in the Loewner order. -/
theorem absOp_nonneg (T : H₁ →L[ℂ] H₂) : (0 : H₁ →L[ℂ] H₁) ≤ absOp T :=
  CFC.sqrt_nonneg (T† ∘L T)

/-- `|T|` is a positive operator. -/
theorem absOp_isPositive (T : H₁ →L[ℂ] H₂) : (absOp T).IsPositive :=
  ContinuousLinearMap.nonneg_iff_isPositive.mp (absOp_nonneg T)

/-- `|T|` is symmetric. -/
theorem absOp_isSymmetric (T : H₁ →L[ℂ] H₂) : (absOp T).IsSymmetric :=
  (absOp_isPositive T).isSymmetric

/-- `|T|` is self-adjoint. -/
theorem absOp_isSelfAdjoint (T : H₁ →L[ℂ] H₂) : IsSelfAdjoint (absOp T) :=
  (absOp_isPositive T).isSelfAdjoint

/-- `|T|† = |T|`. -/
@[simp]
theorem adjoint_absOp (T : H₁ →L[ℂ] H₂) : (absOp T)† = absOp T :=
  (absOp_isSymmetric T).clm_adjoint_eq

/-- `|T| ∘L |T| = T† ∘L T`. -/
theorem absOp_comp_absOp (T : H₁ →L[ℂ] H₂) : absOp T ∘L absOp T = T† ∘L T := by
  change absOp T * absOp T = T† ∘L T
  exact CFC.sqrt_mul_sqrt_self (T† ∘L T) (adjoint_comp_self_nonneg T)

/-- Fundamental norm identity: `‖|T| x‖ = ‖T x‖` for every `x : H₁`. -/
theorem norm_absOp_apply (T : H₁ →L[ℂ] H₂) (x : H₁) : ‖absOp T x‖ = ‖T x‖ := by
  have hsq : ‖absOp T x‖ ^ 2 = ‖T x‖ ^ 2 := by
    rw [ContinuousLinearMap.apply_norm_sq_eq_inner_adjoint_left (absOp T) x,
      ContinuousLinearMap.apply_norm_sq_eq_inner_adjoint_left T x,
      adjoint_absOp, absOp_comp_absOp]
  nlinarith [norm_nonneg (absOp T x), norm_nonneg (T x)]

/-- `‖|T|‖ = ‖T‖`. -/
theorem norm_absOp (T : H₁ →L[ℂ] H₂) : ‖absOp T‖ = ‖T‖ := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun x => ?_
    rw [norm_absOp_apply]
    exact T.le_opNorm x
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (absOp T)) fun x => ?_
    rw [← norm_absOp_apply]
    exact (absOp T).le_opNorm x

/-- `ker |T| = ker T`. -/
theorem ker_absOp (T : H₁ →L[ℂ] H₂) :
    LinearMap.ker (absOp T).toLinearMap = LinearMap.ker T.toLinearMap := by
  ext x
  simp only [LinearMap.mem_ker, coe_coe]
  rw [← norm_eq_zero, norm_absOp_apply, norm_eq_zero]

/-- The initial space `closure (range |T|)` of the polar partial isometry of `T`. -/
noncomputable def polarInitialSpace (T : H₁ →L[ℂ] H₂) : Submodule ℂ H₁ :=
  (LinearMap.range (absOp T).toLinearMap).topologicalClosure

/-- `polarInitialSpace T` is closed, hence complete and admits an orthogonal projection. -/
instance polarInitialSpace_complete (T : H₁ →L[ℂ] H₂) : CompleteSpace (polarInitialSpace T) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

/-- `polarInitialSpace T = (ker T)ᗮ`. -/
theorem polarInitialSpace_eq_orthogonal_ker (T : H₁ →L[ℂ] H₂) :
    polarInitialSpace T = (LinearMap.ker T.toLinearMap)ᗮ := by
  rw [← ker_absOp, polarInitialSpace]
  have h := (absOp T).orthogonal_ker
  rw [adjoint_absOp] at h
  exact h.symm

/-- The orthogonal complement of `polarInitialSpace T` is `ker T`. -/
theorem orthogonal_polarInitialSpace (T : H₁ →L[ℂ] H₂) :
    (polarInitialSpace T)ᗮ = LinearMap.ker T.toLinearMap := by
  have hcl : IsClosed (LinearMap.ker T.toLinearMap : Set H₁) :=
    isClosed_eq T.continuous continuous_const
  have : CompleteSpace (LinearMap.ker T.toLinearMap) := hcl.completeSpace_coe
  rw [polarInitialSpace_eq_orthogonal_ker]
  exact Submodule.orthogonal_orthogonal (LinearMap.ker T.toLinearMap)

private noncomputable def absOpCodRestrict (T : H₁ →L[ℂ] H₂) :
    H₁ →ₗ[ℂ] polarInitialSpace T :=
  (absOp T).toLinearMap.codRestrict (polarInitialSpace T)
    (fun x => Submodule.le_topologicalClosure _ ⟨x, rfl⟩)

private lemma denseRange_absOpCodRestrict (T : H₁ →L[ℂ] H₂) :
    DenseRange (absOpCodRestrict T) := by
  rw [denseRange_iff_closure_range]
  ext ⟨y, hy⟩
  simp only [Set.mem_univ, iff_true]
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hy' : y ∈ closure (LinearMap.range (absOp T).toLinearMap : Set H₁) := hy
  obtain ⟨z, ⟨x, rfl⟩, hdist⟩ := Metric.mem_closure_iff.mp hy' ε hε
  exact ⟨absOpCodRestrict T x, ⟨x, rfl⟩, hdist⟩

private lemma norm_eq_absOpCodRestrict (T : H₁ →L[ℂ] H₂) (x : H₁) :
    ‖T.toLinearMap x‖ = ‖absOpCodRestrict T x‖ :=
  (norm_absOp_apply T x).symm

/-- The isometric map on `polarInitialSpace T` sending `|T| x ↦ T x`. -/
noncomputable def polarIsometryOnInitial (T : H₁ →L[ℂ] H₂) :
    polarInitialSpace T →ₗᵢ[ℂ] H₂ :=
  T.toLinearMap.extendOfIsometry (denseRange_absOpCodRestrict T) (norm_eq_absOpCodRestrict T)

/-- The canonical partial isometry `U : H₁ →L[ℂ] H₂` in the polar decomposition `T = U ∘L |T|`. -/
noncomputable def polarPartialIsometry (T : H₁ →L[ℂ] H₂) : H₁ →L[ℂ] H₂ :=
  (polarIsometryOnInitial T).toContinuousLinearMap ∘L (polarInitialSpace T).orthogonalProjectionOnto

/-- **Polar decomposition identity:** `U ∘L |T| = T`. -/
theorem polarPartialIsometry_comp_absOp (T : H₁ →L[ℂ] H₂) :
    polarPartialIsometry T ∘L absOp T = T := by
  ext x
  simp only [polarPartialIsometry, comp_apply, LinearIsometry.coe_toContinuousLinearMap]
  have hmem : absOp T x ∈ polarInitialSpace T := Submodule.le_topologicalClosure _ ⟨x, rfl⟩
  have hproj : (polarInitialSpace T).orthogonalProjectionOnto (absOp T x) = absOpCodRestrict T x :=
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨absOp T x, hmem⟩
  rw [hproj]
  exact LinearMap.extendOfIsometry_eq T.toLinearMap (denseRange_absOpCodRestrict T)
    (norm_eq_absOpCodRestrict T) x

/-- `U` is isometric on its initial space `polarInitialSpace T = (ker T)ᗮ`. -/
theorem norm_polarPartialIsometry_of_mem (T : H₁ →L[ℂ] H₂)
    {y : H₁} (hy : y ∈ polarInitialSpace T) :
    ‖polarPartialIsometry T y‖ = ‖y‖ := by
  simp only [polarPartialIsometry, comp_apply, LinearIsometry.coe_toContinuousLinearMap]
  have hproj : (polarInitialSpace T).orthogonalProjectionOnto y = ⟨y, hy⟩ :=
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨y, hy⟩
  rw [hproj, (polarIsometryOnInitial T).norm_map]
  rfl

/-- `U` vanishes on `ker T`. -/
theorem polarPartialIsometry_apply_of_mem_ker (T : H₁ →L[ℂ] H₂)
    {y : H₁} (hy : y ∈ LinearMap.ker T.toLinearMap) :
    polarPartialIsometry T y = 0 := by
  have horth : y ∈ (polarInitialSpace T)ᗮ := by
    rwa [orthogonal_polarInitialSpace]
  have hproj : (polarInitialSpace T).orthogonalProjectionOnto y = 0 :=
    (Submodule.orthogonalProjectionOnto_eq_zero_iff (K := polarInitialSpace T)).mpr horth
  simp [polarPartialIsometry, hproj]

/-- `U† ∘L U` is the orthogonal projection onto `polarInitialSpace T = (ker T)ᗮ`. -/
theorem adjoint_polarPartialIsometry_comp_self (T : H₁ →L[ℂ] H₂) :
    (polarPartialIsometry T)† ∘L polarPartialIsometry T = (polarInitialSpace T).starProjection := by
  ext x
  refine ext_inner_left ℂ fun w => ?_
  rw [comp_apply, adjoint_inner_right]
  have hinner : ∀ a b : H₁,
      ⟪polarPartialIsometry T a, polarPartialIsometry T b⟫_ℂ =
        ⟪(polarInitialSpace T).orthogonalProjectionOnto a,
         (polarInitialSpace T).orthogonalProjectionOnto b⟫_ℂ := fun a b => by
    simp only [polarPartialIsometry, comp_apply, LinearIsometry.coe_toContinuousLinearMap]
    exact (polarIsometryOnInitial T).inner_map_map _ _
  rw [hinner w x]
  change ⟪(polarInitialSpace T).starProjection w, (polarInitialSpace T).starProjection x⟫_ℂ =
    ⟪w, (polarInitialSpace T).starProjection x⟫_ℂ
  rw [((polarInitialSpace T).starProjection_isSymmetric).apply_clm,
    Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ x)]

/-- `U` is a partial isometry: `U ∘L U† ∘L U = U`. -/
theorem polarPartialIsometry_comp_adjoint_comp_self (T : H₁ →L[ℂ] H₂) :
    polarPartialIsometry T ∘L (polarPartialIsometry T)† ∘L polarPartialIsometry T =
      polarPartialIsometry T := by
  rw [adjoint_polarPartialIsometry_comp_self]
  ext x
  simp only [polarPartialIsometry, comp_apply, Submodule.starProjection_apply,
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]

/-- Operator norm bound `‖U‖ ≤ 1`. -/
theorem norm_polarPartialIsometry_le_one (T : H₁ →L[ℂ] H₂) :
    ‖polarPartialIsometry T‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul]
  simp only [polarPartialIsometry, comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    (polarIsometryOnInitial T).norm_map]
  exact Submodule.norm_orthogonalProjectionOnto_apply_le _ x

/-- **Adjoint polar recovery:** `U† ∘L T = |T|`. -/
theorem adjoint_polarPartialIsometry_comp (T : H₁ →L[ℂ] H₂) :
    (polarPartialIsometry T)† ∘L T = absOp T := by
  calc (polarPartialIsometry T)† ∘L T
      = (polarPartialIsometry T)† ∘L (polarPartialIsometry T ∘L absOp T) := by
          rw [polarPartialIsometry_comp_absOp]
    _ = ((polarPartialIsometry T)† ∘L polarPartialIsometry T) ∘L absOp T := by
          rw [ContinuousLinearMap.comp_assoc]
    _ = (polarInitialSpace T).starProjection ∘L absOp T := by
          rw [adjoint_polarPartialIsometry_comp_self]
    _ = absOp T := by
          ext x
          have hmem : absOp T x ∈ polarInitialSpace T := Submodule.le_topologicalClosure _ ⟨x, rfl⟩
          exact Submodule.starProjection_eq_self_iff.mpr hmem

/-- If `T` is compact, then its modulus `|T| = U† ∘L T` is also compact. -/
theorem isCompactOperator_absOp {T : H₁ →L[ℂ] H₂} (hK : IsCompactOperator T) :
    IsCompactOperator (absOp T) := by
  rw [← adjoint_polarPartialIsometry_comp T, ContinuousLinearMap.coe_comp]
  exact hK.clm_comp ((polarPartialIsometry T)†)

/-- **Bundled Polar Decomposition Theorem** for any bounded operator `T : H₁ →L[ℂ] H₂` between
complex Hilbert spaces: `T = U ∘L |T|` with partial isometry `U` having initial space `(ker T)ᗮ`. -/
theorem polar_decomposition (T : H₁ →L[ℂ] H₂) :
    ∃ U : H₁ →L[ℂ] H₂,
      U ∘L absOp T = T ∧
      U† ∘L T = absOp T ∧
      U† ∘L U = (polarInitialSpace T).starProjection ∧
      U ∘L U† ∘L U = U ∧
      (∀ y ∈ polarInitialSpace T, ‖U y‖ = ‖y‖) ∧
      (∀ y ∈ LinearMap.ker T.toLinearMap, U y = 0) ∧
      ‖U‖ ≤ 1 :=
  ⟨polarPartialIsometry T,
    polarPartialIsometry_comp_absOp T,
    adjoint_polarPartialIsometry_comp T,
    adjoint_polarPartialIsometry_comp_self T,
    polarPartialIsometry_comp_adjoint_comp_self T,
    fun _ hy => norm_polarPartialIsometry_of_mem T hy,
    fun _ hy => polarPartialIsometry_apply_of_mem_ker T hy,
    norm_polarPartialIsometry_le_one T⟩

end PolarDecomposition

/-! ### Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: on `ℂ`, the multiplication-by-`I` operator `I • id` has modulus `id`
and satisfies `polarPartialIsometry (I • id) ∘L absOp (I • id) = I • id`. -/
example :
    polarPartialIsometry (Complex.I • ContinuousLinearMap.id ℂ ℂ) ∘L
        absOp (Complex.I • ContinuousLinearMap.id ℂ ℂ) =
      Complex.I • ContinuousLinearMap.id ℂ ℂ ∧
      ‖absOp (Complex.I • ContinuousLinearMap.id ℂ ℂ)‖ = 1 :=
  ⟨polarPartialIsometry_comp_absOp _,
    by rw [norm_absOp, norm_smul, Complex.norm_I, one_mul]; simp⟩

end Foundations.LibOp
