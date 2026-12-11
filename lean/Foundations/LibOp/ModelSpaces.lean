/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
/-
Foundations of `Lib-Op` (`standalone formalization`, Milestone M4):
Inner Multipliers `M_Θ`, Model Spaces `K_Θ = H² ⊖ Θ H²`, Ahern–Clark Orthogonal Splitting,
Compressed Shift `S_Θ`, Reproducing Kernels `k_w^Θ`, and Monomial Witness `K_{z^N}`.

1. **Inner Multiplication Operators (`IsInnerOp`):**
   - Isometric operators `M : H²(𝔻) →L[ℂ] H²(𝔻)` commuting with `shiftOp`.
   - Multiplier symbol `innerSymbol M w = (M e_0)(w)`, exact multiplier law
     `(M f)(w) = Θ(w) f(w)`, adjoint action on Szegő kernels `M† k_w = Θ(w)̄ k_w`,
     and Schur bound `‖Θ(w)‖ ≤ 1` on `𝔻`.
2. **Model Spaces `K_Θ = (range M_Θ)ᗮ` & Ahern–Clark Orthogonal Splitting:**
   - Orthogonal projection `modelProj M = 1 - M ∘L M†`, backward-shift invariance
     `S*(K_Θ) ⊆ K_Θ`, compressed shift `compressedShift M = P_{K_Θ} S P_{K_Θ}`,
     and Ahern–Clark orthogonal decomposition
     `modelProj (M₁ ∘L M₂) = modelProj M₁ + M₁ ∘L modelProj M₂ ∘L M₁†`.
3. **Model-Space Reproducing Kernels `k_w^Θ = P_{K_Θ} k_w`:**
   - Exact closed-form evaluation `k_w^Θ(z) = (1 - Θ(w)̄ Θ(z)) / (1 - w̄ z)` and
     exact squared norm `‖k_w^Θ‖^2 = (1 - ‖Θ(w)‖^2) / (1 - ‖w‖^2)`.
4. **Monomial Model Space Witness `K_{z^N}`:**
   - `shiftPowInner N = S^N` with `HasRankLe (modelProj S^N) N` and
     `Module.finrank ℂ (modelSpace (S^N)) = N`.
-/
import Foundations.LibOp.HardySpace
import Mathlib.LinearAlgebra.Dimension.Finrank

set_option autoImplicit false

namespace Foundations.LibOp

open ContinuousLinearMap InnerProductSpace Filter Topology
open scoped InnerProduct

/-! ### Part 1: Inner Multiplication Operators `M_Θ` on `H²(𝔻)` -/

/-- An inner multiplication operator on `H²(𝔻)`: an isometry commuting with the unilateral shift `S`. -/
structure IsInnerOp (M : H2Disk →L[ℂ] H2Disk) : Prop where
  isometry : ∀ f : H2Disk, ‖M f‖ = ‖f‖
  comm_shift : M ∘L shiftOp = shiftOp ∘L M

theorem IsInnerOp.inner_map {M : H2Disk →L[ℂ] H2Disk} (hM : IsInnerOp M) (f g : H2Disk) :
    ⟪M f, M g⟫_ℂ = ⟪f, g⟫_ℂ := by
  let L : H2Disk →ₗᵢ[ℂ] H2Disk := ⟨M.toLinearMap, hM.isometry⟩
  exact L.inner_map_map f g

theorem IsInnerOp.adjoint_comp_self {M : H2Disk →L[ℂ] H2Disk} (hM : IsInnerOp M) :
    M† ∘L M = ContinuousLinearMap.id ℂ H2Disk := by
  ext f n
  rw [← inner_l2BasisVec_left, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right, hM.inner_map,
    ContinuousLinearMap.id_apply, inner_l2BasisVec_left]

theorem IsInnerOp.norm_le_one {M : H2Disk →L[ℂ] H2Disk} (hM : IsInnerOp M) : ‖M‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => by
    rw [hM.isometry, one_mul]

theorem IsInnerOp.comp {M₁ M₂ : H2Disk →L[ℂ] H2Disk}
    (h1 : IsInnerOp M₁) (h2 : IsInnerOp M₂) : IsInnerOp (M₁ ∘L M₂) where
  isometry f := by simp [h1.isometry, h2.isometry]
  comm_shift := by
    calc
      (M₁ ∘L M₂) ∘L shiftOp = M₁ ∘L (M₂ ∘L shiftOp) := ContinuousLinearMap.comp_assoc _ _ _
      _ = M₁ ∘L (shiftOp ∘L M₂) := by rw [h2.comm_shift]
      _ = (M₁ ∘L shiftOp) ∘L M₂ := (ContinuousLinearMap.comp_assoc _ _ _).symm
      _ = (shiftOp ∘L M₁) ∘L M₂ := by rw [h1.comm_shift]
      _ = shiftOp ∘L (M₁ ∘L M₂) := ContinuousLinearMap.comp_assoc _ _ _

theorem isInnerOp_id : IsInnerOp (ContinuousLinearMap.id ℂ H2Disk) where
  isometry _ := rfl
  comm_shift := by simp

theorem isInnerOp_shiftOp : IsInnerOp shiftOp where
  isometry := norm_shiftOp_apply
  comm_shift := rfl

theorem IsInnerOp.pow {M : H2Disk →L[ℂ] H2Disk} (hM : IsInnerOp M) (N : ℕ) :
    IsInnerOp (M ^ N) := by
  induction N with
  | zero => exact isInnerOp_id
  | succ k ih =>
    rw [pow_succ']
    exact hM.comp ih

/-- The analytic Schur-class symbol `Θ(w) = (M e_0)(w)` associated to an operator `M`. -/
noncomputable def innerSymbol (M : H2Disk →L[ℂ] H2Disk) (w : ℂ) : ℂ :=
  h2Eval (M (l2BasisVec 0)) w

theorem IsInnerOp.comm_shift_pow {M : H2Disk →L[ℂ] H2Disk} (hM : IsInnerOp M) (k : ℕ) :
    M ∘L (shiftOp ^ k) = (shiftOp ^ k) ∘L M := by
  induction k with
  | zero =>
    change M ∘L ContinuousLinearMap.id ℂ H2Disk = ContinuousLinearMap.id ℂ H2Disk ∘L M
    simp
  | succ n ih =>
    rw [pow_succ']
    change M * (shiftOp * shiftOp ^ n) = (shiftOp * shiftOp ^ n) * M
    have h1 : M * shiftOp = shiftOp * M := hM.comm_shift
    have h2 : M * shiftOp ^ n = shiftOp ^ n * M := ih
    rw [← mul_assoc, h1, mul_assoc, h2, ← mul_assoc]

theorem h2Eval_shiftOp_pow (f : H2Disk) (k : ℕ) {w : ℂ} (hw : ‖w‖ < 1) :
    h2Eval ((shiftOp ^ k) f) w = w ^ k * h2Eval f w := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [pow_succ']
    change h2Eval (shiftOp ((shiftOp ^ n) f)) w = w ^ (n + 1) * h2Eval f w
    rw [h2Eval_shiftOp _ hw, ih, pow_succ', mul_assoc]

/-- **Multiplier Action Formula:** For every inner operator `M`, `f ∈ H²(𝔻)`, and `‖w‖ < 1`,
`(M f)(w) = Θ_M(w) * f(w)`. -/
theorem IsInnerOp.h2Eval_apply {M : H2Disk →L[ℂ] H2Disk} (hM : IsInnerOp M)
    (f : H2Disk) {w : ℂ} (hw : ‖w‖ < 1) :
    h2Eval (M f) w = innerSymbol M w * h2Eval f w := by
  have hrep : HasSum (fun n : ℕ => f n • l2BasisVec n) f := by
    have h := l2NatHilbertBasis.hasSum_repr f
    refine h.congr_fun fun n => ?_
    rw [l2NatHilbertBasis_apply]
    rfl
  have hMrep : HasSum (fun n : ℕ => f n • M (l2BasisVec n)) (M f) := by
    have h := hrep.map M M.continuous
    refine h.congr_fun fun n => ?_
    exact (map_smul M (f n) (l2BasisVec n)).symm
  have h1 : HasSum (fun n : ℕ => f n * h2Eval (M (l2BasisVec n)) w) (h2Eval (M f) w) := by
    rw [← inner_szegoKernel_eq_h2Eval (M f) hw]
    have h := hMrep.map (innerSL ℂ (szegoKernel w hw)) (innerSL ℂ (szegoKernel w hw)).continuous
    refine h.congr_fun fun n => ?_
    have hev : (innerSL ℂ (szegoKernel w hw)) (f n • M (l2BasisVec n)) =
        ⟪szegoKernel w hw, f n • M (l2BasisVec n)⟫_ℂ := rfl
    rw [Function.comp_apply, hev, inner_smul_right, inner_szegoKernel_eq_h2Eval _ hw]
  have h2 : HasSum (fun n : ℕ => innerSymbol M w * (f n * w ^ n))
      (innerSymbol M w * h2Eval f w) := by
    rw [← inner_szegoKernel_eq_h2Eval f hw]
    have hf := lp.hasSum_inner (𝕜 := ℂ) (szegoKernel w hw) f
    have hfun : (fun n : ℕ => ⟪szegoKernel w hw n, f n⟫_ℂ) = fun n => f n * w ^ n := by
      ext n; simp [RCLike.inner_apply, map_pow]
    rw [hfun] at hf
    exact hf.mul_left (innerSymbol M w)
  have hterm : ∀ n : ℕ, f n * h2Eval (M (l2BasisVec n)) w = innerSymbol M w * (f n * w ^ n) := by
    intro n
    have hbn : l2BasisVec n = (shiftOp ^ n) (l2BasisVec 0) := by
      rw [shiftOp_pow_l2BasisVec, zero_add]
    rw [hbn]
    have hcomm : M ((shiftOp ^ n) (l2BasisVec 0)) = (shiftOp ^ n) (M (l2BasisVec 0)) :=
      congrArg (fun T : H2Disk →L[ℂ] H2Disk => T (l2BasisVec 0)) (hM.comm_shift_pow n)
    rw [hcomm, h2Eval_shiftOp_pow _ n hw]
    unfold innerSymbol
    ring
  simp_rw [hterm] at h1
  exact h1.unique h2

/-- **Adjoint Action on Szegő Kernels:** `M† k_w = Θ_M(w)̄ • k_w`. -/
theorem IsInnerOp.adjoint_szegoKernel {M : H2Disk →L[ℂ] H2Disk} (hM : IsInnerOp M)
    {w : ℂ} (hw : ‖w‖ < 1) :
    (M†) (szegoKernel w hw) = starRingEnd ℂ (innerSymbol M w) • szegoKernel w hw := by
  ext n
  rw [← inner_l2BasisVec_left, ← inner_l2BasisVec_left]
  rw [← inner_conj_symm, ContinuousLinearMap.adjoint_inner_left, inner_szegoKernel_eq_h2Eval _ hw,
    hM.h2Eval_apply _ hw, inner_smul_right, inner_l2BasisVec_left,
    szegoKernel_apply, h2Eval_l2BasisVec]
  simp only [map_mul, map_pow]

/-- **Schur Class Property:** Every inner symbol satisfies `‖Θ_M(w)‖ ≤ 1` for all `‖w‖ < 1`. -/
theorem IsInnerOp.norm_innerSymbol_le_one {M : H2Disk →L[ℂ] H2Disk} (hM : IsInnerOp M)
    {w : ℂ} (hw : ‖w‖ < 1) :
    ‖innerSymbol M w‖ ≤ 1 := by
  have hk_pos : 0 < ‖szegoKernel w hw‖ := by
    have hsq := norm_sq_szegoKernel hw
    have hpos : 0 < (1 - ‖w‖ ^ 2)⁻¹ := inv_pos.mpr (by nlinarith [norm_nonneg w])
    nlinarith [norm_nonneg (szegoKernel w hw)]
  have hle : ‖(M†) (szegoKernel w hw)‖ ≤ ‖szegoKernel w hw‖ := by
    calc
      ‖(M†) (szegoKernel w hw)‖ ≤ ‖M†‖ * ‖szegoKernel w hw‖ := (M†).le_opNorm _
      _ = ‖M‖ * ‖szegoKernel w hw‖ := by rw [ContinuousLinearMap.adjoint.norm_map]
      _ ≤ 1 * ‖szegoKernel w hw‖ := mul_le_mul_of_nonneg_right hM.norm_le_one (norm_nonneg _)
      _ = ‖szegoKernel w hw‖ := one_mul _
  rw [hM.adjoint_szegoKernel hw, norm_smul, Complex.norm_conj] at hle
  exact le_of_mul_le_mul_right (by simpa using hle) hk_pos

theorem IsInnerOp.innerSymbol_comp {M₁ M₂ : H2Disk →L[ℂ] H2Disk}
    (h1 : IsInnerOp M₁) {w : ℂ} (hw : ‖w‖ < 1) :
    innerSymbol (M₁ ∘L M₂) w = innerSymbol M₁ w * innerSymbol M₂ w := by
  unfold innerSymbol
  rw [ContinuousLinearMap.comp_apply, h1.h2Eval_apply _ hw]
  rfl

/-! ### Part 2: Model Spaces `K_Θ = (range M_Θ)ᗮ`, Ahern–Clark Splitting & Reproducing Kernels -/

/-- The model space `K_Θ = H²(𝔻) ⊖ Θ H²(𝔻) = (range M_Θ)ᗮ`. -/
noncomputable def modelSpace (M : H2Disk →L[ℂ] H2Disk) : Submodule ℂ H2Disk :=
  (LinearMap.range M.toLinearMap)ᗮ

instance modelSpace_complete (M : H2Disk →L[ℂ] H2Disk) : CompleteSpace (modelSpace M) :=
  (Submodule.isClosed_orthogonal _).completeSpace_coe

/-- The orthogonal projection `P_{K_Θ} = I - M_Θ M_Θ† : H²(𝔻) →L[ℂ] H²(𝔻)` onto `K_Θ`. -/
noncomputable def modelProj (M : H2Disk →L[ℂ] H2Disk) : H2Disk →L[ℂ] H2Disk :=
  ContinuousLinearMap.id ℂ H2Disk - M ∘L M†

@[simp]
theorem adjoint_modelProj (M : H2Disk →L[ℂ] H2Disk) : (modelProj M)† = modelProj M := by
  unfold modelProj
  rw [map_sub, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint]

theorem IsInnerOp.modelProj_comp_self {M : H2Disk →L[ℂ] H2Disk} (hM : IsInnerOp M) :
    modelProj M ∘L modelProj M = modelProj M := by
  change (1 - M * M†) * (1 - M * M†) = 1 - M * M†
  have h1 : M† * M = 1 := hM.adjoint_comp_self
  rw [sub_mul, one_mul, mul_sub, mul_one, mul_assoc M (M†) (M * M†),
    ← mul_assoc (M†) M (M†), h1, one_mul]
  abel

theorem IsInnerOp.modelProj_comp_inner {M : H2Disk →L[ℂ] H2Disk} (hM : IsInnerOp M) :
    modelProj M ∘L M = 0 := by
  change (1 - M * M†) * M = 0
  have h1 : M† * M = 1 := hM.adjoint_comp_self
  rw [sub_mul, one_mul, mul_assoc M (M†) M, h1, mul_one, sub_self]

theorem IsInnerOp.norm_modelProj_le {M : H2Disk →L[ℂ] H2Disk} (hM : IsInnerOp M) :
    ‖modelProj M‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  have hsq : ‖modelProj M x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    have horth : ⟪modelProj M x, M ((M†) x)⟫_ℂ = 0 := by
      have h0 : M† ∘L modelProj M = 0 := by
        have h := congrArg (fun T : H2Disk →L[ℂ] H2Disk => T†) hM.modelProj_comp_inner
        simpa [ContinuousLinearMap.adjoint_comp, adjoint_modelProj] using h
      rw [← ContinuousLinearMap.adjoint_inner_left]
      have hx0 : (M†) (modelProj M x) = 0 :=
        congrArg (fun T : H2Disk →L[ℂ] H2Disk => T x) h0
      rw [hx0, inner_zero_left]
    have hsplit : x = modelProj M x + M ((M†) x) := by
      simp [modelProj]
    have hpyth : ‖x‖ ^ 2 = ‖modelProj M x‖ ^ 2 + ‖M ((M†) x)‖ ^ 2 := by
      conv_lhs => rw [hsplit]
      simpa only [← sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
    nlinarith [sq_nonneg ‖M ((M†) x)‖]
  nlinarith [norm_nonneg (modelProj M x), norm_nonneg x]

theorem IsInnerOp.mem_modelSpace_iff_adjoint_eq_zero {M : H2Disk →L[ℂ] H2Disk}
    (f : H2Disk) : f ∈ modelSpace M ↔ (M†) f = 0 := by
  constructor
  · intro hf
    ext n
    rw [← inner_l2BasisVec_left, ContinuousLinearMap.adjoint_inner_right]
    exact (Submodule.mem_orthogonal _ _).mp hf (M (l2BasisVec n)) ⟨l2BasisVec n, rfl⟩
  · intro h0
    rw [modelSpace, Submodule.mem_orthogonal]
    rintro _ ⟨g, rfl⟩
    change ⟪M g, f⟫_ℂ = 0
    rw [← ContinuousLinearMap.adjoint_inner_right, h0, inner_zero_right]

theorem IsInnerOp.mem_modelSpace_iff_modelProj_eq_self {M : H2Disk →L[ℂ] H2Disk} (hM : IsInnerOp M)
    (f : H2Disk) : f ∈ modelSpace M ↔ modelProj M f = f := by
  rw [IsInnerOp.mem_modelSpace_iff_adjoint_eq_zero]
  constructor
  · intro h0; simp [modelProj, h0]
  · intro hp
    have hMM : M ((M†) f) = 0 := sub_eq_self.mp hp
    have hnorm : ‖(M†) f‖ = 0 := by rw [← hM.isometry, hMM, norm_zero]
    exact norm_eq_zero.mp hnorm

theorem IsInnerOp.modelProj_mem_modelSpace {M : H2Disk →L[ℂ] H2Disk} (hM : IsInnerOp M)
    (f : H2Disk) : modelProj M f ∈ modelSpace M := by
  rw [hM.mem_modelSpace_iff_modelProj_eq_self, ← ContinuousLinearMap.comp_apply,
    hM.modelProj_comp_self]

/-- **Backward-Shift Invariance of Model Spaces:** `f ∈ K_Θ → S* f ∈ K_Θ`. -/
theorem IsInnerOp.backwardShiftOp_mem_modelSpace {M : H2Disk →L[ℂ] H2Disk} (hM : IsInnerOp M)
    {f : H2Disk} (hf : f ∈ modelSpace M) : backwardShiftOp f ∈ modelSpace M := by
  rw [modelSpace, Submodule.mem_orthogonal] at hf ⊢
  rintro _ ⟨g, rfl⟩
  change ⟪M g, backwardShiftOp f⟫_ℂ = 0
  rw [← inner_shiftOp_left]
  have hcomm : shiftOp (M g) = M (shiftOp g) :=
    (congrArg (fun T : H2Disk →L[ℂ] H2Disk => T g) hM.comm_shift).symm
  rw [hcomm]
  exact hf (M (shiftOp g)) ⟨shiftOp g, rfl⟩

/-- **Ahern–Clark Orthogonal Projection Splitting:**
For factored inner operators `M₁ ∘L M₂`,
`P_{K_{M₁ M₂}} = P_{K_{M₁}} + M₁ P_{K_{M₂}} M₁†` with orthogonal summands. -/
theorem IsInnerOp.modelProj_comp_ahern_clark {M₁ M₂ : H2Disk →L[ℂ] H2Disk}
    (h1 : IsInnerOp M₁) :
    modelProj (M₁ ∘L M₂) = modelProj M₁ + M₁ ∘L modelProj M₂ ∘L M₁† ∧
      modelProj M₁ ∘L (M₁ ∘L modelProj M₂ ∘L M₁†) = 0 := by
  constructor
  · ext x n
    simp only [modelProj, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_apply,
      sub_apply, add_apply, ContinuousLinearMap.id_apply, map_sub]
    change (x - M₁ (M₂ ((M₂†) ((M₁†) x)))) n =
      (x - M₁ ((M₁†) x)) n + (M₁ ((M₁†) x) - M₁ (M₂ ((M₂†) ((M₁†) x)))) n
    simp only [lp.coeFn_sub, Pi.sub_apply]
    ring
  · calc
      modelProj M₁ ∘L (M₁ ∘L modelProj M₂ ∘L M₁†)
          = (modelProj M₁ ∘L M₁) ∘L (modelProj M₂ ∘L M₁†) := by
            simp only [ContinuousLinearMap.comp_assoc]
      _ = 0 := by rw [h1.modelProj_comp_inner, ContinuousLinearMap.zero_comp]

/-- The compressed shift `S_Θ = P_{K_Θ} S P_{K_Θ}` on `H²(𝔻)`. -/
noncomputable def compressedShift (M : H2Disk →L[ℂ] H2Disk) : H2Disk →L[ℂ] H2Disk :=
  modelProj M ∘L shiftOp ∘L modelProj M

theorem IsInnerOp.norm_compressedShift_le_one {M : H2Disk →L[ℂ] H2Disk} (hM : IsInnerOp M) :
    ‖compressedShift M‖ ≤ 1 := by
  unfold compressedShift
  calc
    ‖modelProj M ∘L shiftOp ∘L modelProj M‖
        ≤ ‖modelProj M‖ * ‖shiftOp ∘L modelProj M‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * (‖shiftOp‖ * ‖modelProj M‖) := by
      refine mul_le_mul hM.norm_modelProj_le (ContinuousLinearMap.opNorm_comp_le _ _)
        (norm_nonneg _) zero_le_one
    _ ≤ 1 * (1 * 1) := by
      rw [norm_shiftOp]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hM.norm_modelProj_le zero_le_one) zero_le_one
    _ = 1 := by norm_num

/-- The model-space reproducing kernel `k_w^Θ := P_{K_Θ} k_w ∈ K_Θ`. -/
noncomputable def modelKernel (M : H2Disk →L[ℂ] H2Disk) (w : ℂ) (hw : ‖w‖ < 1) : H2Disk :=
  modelProj M (szegoKernel w hw)

theorem IsInnerOp.modelKernel_mem_modelSpace {M : H2Disk →L[ℂ] H2Disk} (hM : IsInnerOp M)
    {w : ℂ} (hw : ‖w‖ < 1) : modelKernel M w hw ∈ modelSpace M :=
  hM.modelProj_mem_modelSpace _

/-- **Model-Space Reproducing Property:** `⟪k_w^Θ, f⟫_ℂ = f(w)` for all `f ∈ K_Θ`, `‖w‖ < 1`. -/
theorem IsInnerOp.inner_modelKernel_eq_h2Eval {M : H2Disk →L[ℂ] H2Disk} (hM : IsInnerOp M)
    {f : H2Disk} (hf : f ∈ modelSpace M) {w : ℂ} (hw : ‖w‖ < 1) :
    ⟪modelKernel M w hw, f⟫_ℂ = h2Eval f w := by
  unfold modelKernel
  rw [← ContinuousLinearMap.adjoint_inner_right, adjoint_modelProj,
    (hM.mem_modelSpace_iff_modelProj_eq_self f).mp hf, inner_szegoKernel_eq_h2Eval f hw]

/-- **Closed-Form Model-Space Reproducing Kernel:**
`k_w^Θ(z) = (1 - Θ(w)̄ Θ(z)) / (1 - w̄ z)` for all `‖w‖ < 1`, `‖z‖ < 1`. -/
theorem IsInnerOp.h2Eval_modelKernel {M : H2Disk →L[ℂ] H2Disk} (hM : IsInnerOp M)
    {w z : ℂ} (hw : ‖w‖ < 1) (hz : ‖z‖ < 1) :
    h2Eval (modelKernel M w hw) z =
      (1 - starRingEnd ℂ (innerSymbol M w) * innerSymbol M z) / (1 - starRingEnd ℂ w * z) := by
  rw [← inner_szegoKernel_eq_h2Eval _ hz]
  have hmk : modelKernel M w hw =
      szegoKernel w hw - starRingEnd ℂ (innerSymbol M w) • M (szegoKernel w hw) := by
    unfold modelKernel modelProj
    simp only [sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply,
      hM.adjoint_szegoKernel hw, map_smul]
  rw [hmk, inner_sub_right, inner_smul_right, inner_szegoKernel_eq_h2Eval _ hz,
    inner_szegoKernel_eq_h2Eval _ hz, hM.h2Eval_apply _ hz, h2Eval_szegoKernel hw hz, div_eq_mul_inv]
  ring

/-- Exact squared norm of the model-space kernel:
`‖k_w^Θ‖^2 = (1 - ‖Θ(w)‖^2) / (1 - ‖w‖^2)`. -/
theorem IsInnerOp.norm_sq_modelKernel {M : H2Disk →L[ℂ] H2Disk} (hM : IsInnerOp M)
    {w : ℂ} (hw : ‖w‖ < 1) :
    ‖modelKernel M w hw‖ ^ 2 = (1 - ‖innerSymbol M w‖ ^ 2) / (1 - ‖w‖ ^ 2) := by
  have hre : (⟪modelKernel M w hw, modelKernel M w hw⟫_ℂ).re = ‖modelKernel M w hw‖ ^ 2 := by
    change RCLike.re ⟪modelKernel M w hw, modelKernel M w hw⟫_ℂ = _
    exact inner_self_eq_norm_sq (𝕜 := ℂ) (modelKernel M w hw)
  rw [← hre, hM.inner_modelKernel_eq_h2Eval (hM.modelKernel_mem_modelSpace hw) hw,
    hM.h2Eval_modelKernel hw hw]
  have h1 : starRingEnd ℂ (innerSymbol M w) * innerSymbol M w = ((‖innerSymbol M w‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have h2 : starRingEnd ℂ w * w = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [h1, h2]
  have hrew : ((1 : ℂ) - ((‖innerSymbol M w‖ ^ 2 : ℝ) : ℂ)) / ((1 : ℂ) - ((‖w‖ ^ 2 : ℝ) : ℂ)) =
      (((1 - ‖innerSymbol M w‖ ^ 2) / (1 - ‖w‖ ^ 2) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hrew, Complex.ofReal_re]

/-! ### Part 3: Monomial Model Space Witness `K_{z^N}` -/

/-- The monomial inner operator `M_{z^N} = S^N` on `H²(𝔻)`. -/
noncomputable def shiftPowInner (N : ℕ) : H2Disk →L[ℂ] H2Disk :=
  shiftOp ^ N

theorem isInnerOp_shiftPowInner (N : ℕ) : IsInnerOp (shiftPowInner N) :=
  isInnerOp_shiftOp.pow N

theorem innerSymbol_shiftPowInner (N : ℕ) (w : ℂ) :
    innerSymbol (shiftPowInner N) w = w ^ N := by
  unfold innerSymbol shiftPowInner
  rw [shiftOp_pow_l2BasisVec, zero_add, h2Eval_l2BasisVec]

theorem modelProj_shiftPowInner_eq_sum (N : ℕ) :
    modelProj (shiftPowInner N) =
      ∑ k ∈ Finset.range N, rankOne ℂ (l2BasisVec k) (l2BasisVec k) := by
  induction N with
  | zero =>
    ext x n
    have h1 : shiftPowInner 0 = ContinuousLinearMap.id ℂ H2Disk := rfl
    rw [h1]
    simp [modelProj, ContinuousLinearMap.adjoint_id]
  | succ m ih =>
    have hsplit : shiftPowInner (m + 1) = shiftOp ∘L shiftPowInner m := by
      simp [shiftPowInner, pow_succ']; rfl
    rw [hsplit]
    have hac := (isInnerOp_shiftOp.modelProj_comp_ahern_clark (M₂ := shiftPowInner m)).1
    rw [hac, ih]
    have hm1 : modelProj shiftOp = rankOne ℂ (l2BasisVec 0) (l2BasisVec 0) := by
      unfold modelProj
      rw [adjoint_shiftOp, shiftOp_comp_backwardShiftOp]
      abel
    rw [hm1]
    have hconj : shiftOp ∘L (∑ k ∈ Finset.range m, rankOne ℂ (l2BasisVec k) (l2BasisVec k)) ∘L shiftOp† =
        ∑ k ∈ Finset.range m, rankOne ℂ (l2BasisVec (k + 1)) (l2BasisVec (k + 1)) := by
      ext f j
      simp only [ContinuousLinearMap.comp_apply, sum_apply, rankOne_apply, map_sum, map_smul,
        adjoint_shiftOp, shiftOp_l2BasisVec, inner_l2BasisVec_left, backwardShiftOp_apply]
    rw [hconj, Finset.sum_range_succ']
    abel

/-- `P_{K_{z^N}}` has rank `≤ N` (in fact exact rank `N`). -/
theorem hasRankLe_modelProj_shiftPowInner (N : ℕ) :
    HasRankLe (modelProj (shiftPowInner N)) N := by
  rw [modelProj_shiftPowInner_eq_sum]
  have h := hasRankLe_finset_sum_rankOne (Finset.range N) (fun _ => (1 : ℂ)) l2BasisVec l2BasisVec
  simpa using h

/-- Exact dimension of the polynomial model space `K_{z^N}`: `dim_ℂ K_{z^N} = N`. -/
theorem finrank_modelSpace_shiftPowInner (N : ℕ) :
    Module.finrank ℂ (modelSpace (shiftPowInner N)) = N := by
  have hmem : ∀ k : Fin N, l2BasisVec k.1 ∈ modelSpace (shiftPowInner N) := by
    intro k
    rw [(isInnerOp_shiftPowInner N).mem_modelSpace_iff_modelProj_eq_self,
      modelProj_shiftPowInner_eq_sum, sum_apply]
    rw [Finset.sum_eq_single k.1]
    · simp [rankOne_apply, l2BasisVec_orthonormal.1 k.1]
    · intro j _ hjk
      have : ⟪l2BasisVec j, l2BasisVec k.1⟫_ℂ = 0 := l2BasisVec_orthonormal.2 hjk
      simp [rankOne_apply, this]
    · intro hk
      exact absurd (Finset.mem_range.mpr k.2) hk
  let b : Fin N → modelSpace (shiftPowInner N) := fun k => ⟨l2BasisVec k.1, hmem k⟩
  have hli : LinearIndependent ℂ b := by
    have horth : Orthonormal ℂ b := by
      rw [orthonormal_iff_ite]
      intro i j
      change ⟪l2BasisVec i.1, l2BasisVec j.1⟫_ℂ = if i = j then 1 else 0
      rw [orthonormal_iff_ite.mp l2BasisVec_orthonormal i.1 j.1]
      simp [Fin.ext_iff]
    exact horth.linearIndependent
  have hspan : ⊤ ≤ Submodule.span ℂ (Set.range b) := by
    intro x _
    have hx := ((isInnerOp_shiftPowInner N).mem_modelSpace_iff_modelProj_eq_self x.1).mp x.2
    rw [modelProj_shiftPowInner_eq_sum, sum_apply] at hx
    have hxeq : x = ∑ k : Fin N, ⟪l2BasisVec k.1, x.1⟫_ℂ • b k := by
      apply Subtype.ext
      rw [Submodule.coe_sum]
      change x.1 = ∑ k : Fin N, ⟪l2BasisVec k.1, x.1⟫_ℂ • l2BasisVec k.1
      rw [Fin.sum_univ_eq_sum_range (fun k => ⟪l2BasisVec k, x.1⟫_ℂ • l2BasisVec k) N]
      exact hx.symm
    rw [hxeq]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  let B : Module.Basis (Fin N) ℂ (modelSpace (shiftPowInner N)) := Module.Basis.mk hli hspan
  rw [Module.finrank_eq_card_basis B, Fintype.card_fin]

/-! ### Concrete Non-Vacuity Witness -/

/-- Witness: Monomial model space `K_{z^3}` has exact dimension `3`, symbol `(1/2)^3 = 1/8`,
and exact kernel norm `‖k_{1/2}^{z^3}‖^2 = (1 - 1/64) / (1 - 1/4) = 21/16`. -/
example :
    Module.finrank ℂ (modelSpace (shiftPowInner 3)) = 3 ∧
      innerSymbol (shiftPowInner 3) (1 / 2 : ℂ) = (1 / 8 : ℂ) ∧
      ‖modelKernel (shiftPowInner 3) (1 / 2 : ℂ) (by norm_num)‖ ^ 2 = 21 / 16 := by
  refine ⟨finrank_modelSpace_shiftPowInner 3, ?_, ?_⟩
  · rw [innerSymbol_shiftPowInner]; norm_num
  · rw [(isInnerOp_shiftPowInner 3).norm_sq_modelKernel (by norm_num), innerSymbol_shiftPowInner]
    norm_num

end Foundations.LibOp
