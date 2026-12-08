/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import HardGapBarrier1.AdjointConservation.T2C_BlockPhaseVar
import Foundations.LibOp.BlaschkeModels

/-!
# Barrier 1 Section — `L²(ℝ/2ℤ)` Fejér Multiplier & Neumann Inversion (`T2C_NeumannL2`)

100% Mathlib-only `L²(AddCircle 2, ℂ)` operator theory for Theorem 2 of `this paper` (`standalone formalization`):
`Circle2L2`, `fourierEquiv2`, `EvenSubspace`/`OddSubspace`/`IsRealL2`, order-`2M` Fejér multiplier
`fejerOp` (`0 ≤ K_{2M} ≤ I`, `‖I - K_{2M}‖ ≤ 1`), multiplication operator `mulV1Op` (`‖M_{v₁}‖ ≤ v_max < 1`),
contraction `‖T‖ < 1`, exact Neumann inversion of `L* = I - T`, and `psiEx = (L*)⁻¹ 1`.
-/

set_option autoImplicit false

open scoped BigOperators InnerProduct ENNReal
open Complex MeasureTheory Set AddCircle ContinuousLinearMap Filter Topology
open Foundations.LibOp

namespace HardGapBarrier1.AdjointConservation

noncomputable section

/-! ## 1. `L²(AddCircle 2, ℂ)`, Fourier Equivalence & Even/Odd/Real Subspaces -/

/-- Circle Hilbert space `L²(ℝ / 2ℤ, ℂ)` with normalized Haar probability measure. -/
abbrev Circle2L2 : Type := Lp ℂ 2 haar2

/-- Bilateral sequence space `ℓ²(ℤ, ℂ)`. -/
abbrev L2Z : Type := lp (fun _ : ℤ => ℂ) 2

/-- Unitary Fourier equivalence `L²(ℝ / 2ℤ, ℂ) ≃ₗᵢ[ℂ] ℓ²(ℤ, ℂ)` via Mathlib's `fourierBasis`. -/
def fourierEquiv2 : Circle2L2 ≃ₗᵢ[ℂ] L2Z :=
  (@fourierBasis (2 : ℝ) _).repr

theorem fourierEquiv2_apply (f : Circle2L2) (k : ℤ) :
    fourierEquiv2 f k = fourierCoeff (f : AddCircle (2 : ℝ) → ℂ) k :=
  fourierBasis_repr f k

theorem norm_fourierEquiv2 (f : Circle2L2) : ‖fourierEquiv2 f‖ = ‖f‖ :=
  fourierEquiv2.norm_map f

/-- Constant-1 function in `L²(ℝ / 2ℤ, ℂ)` (the `k = 0` Fourier mode). -/
def constOneL2 : Circle2L2 :=
  @fourierLp (2 : ℝ) _ 2 _ 0

theorem fourierEquiv2_constOneL2 (k : ℤ) :
    fourierEquiv2 constOneL2 k = if k = 0 then 1 else 0 := by
  rw [fourierEquiv2_apply, constOneL2, fourierCoeff_congr_ae (coeFn_fourierLp 2 0),
    fourierCoeff_fourier]
  by_cases hk : k = 0
  · subst hk; simp
  · simp [hk]

theorem norm_constOneL2 : ‖constOneL2‖ = 1 := by
  rw [← norm_fourierEquiv2]
  have hsq : ‖fourierEquiv2 constOneL2‖ ^ 2 = 1 := by
    rw [lp2_norm_sq_eq_tsum]
    have hfun : (fun k : ℤ => ‖fourierEquiv2 constOneL2 k‖ ^ 2) = fun k => if k = 0 then 1 else 0 := by
      ext k; rw [fourierEquiv2_constOneL2]; split_ifs <;> simp
    rw [hfun, tsum_ite_eq]
  nlinarith [norm_nonneg (fourierEquiv2 constOneL2)]

/-- Even subspace `H_even ⊆ L²(ℝ/2ℤ, ℂ)`: Fourier coefficients satisfy `f̂(-k) = f̂(k)`. -/
def EvenSubspace : Submodule ℂ Circle2L2 where
  carrier := {f | ∀ k : ℤ, fourierEquiv2 f (-k) = fourierEquiv2 f k}
  add_mem' hf hg k := by simp [map_add, hf k, hg k]
  zero_mem' k := by simp
  smul_mem' c f hf k := by simp [map_smul, hf k]

/-- Odd subspace `H_odd ⊆ L²(ℝ/2ℤ, ℂ)`: Fourier coefficients satisfy `f̂(-k) = -f̂(k)`. -/
def OddSubspace : Submodule ℂ Circle2L2 where
  carrier := {f | ∀ k : ℤ, fourierEquiv2 f (-k) = -fourierEquiv2 f k}
  add_mem' hf hg k := by simp [map_add, hf k, hg k]; ring
  zero_mem' k := by simp
  smul_mem' c f hf k := by simp [map_smul, hf k]

/-- Real-valued predicate in Fourier coordinates: `conj (f̂(k)) = f̂(-k)` for all `k : ℤ`. -/
def IsRealL2 (f : Circle2L2) : Prop :=
  ∀ k : ℤ, starRingEnd ℂ (fourierEquiv2 f k) = fourierEquiv2 f (-k)

theorem isClosed_evenSubspace : IsClosed (EvenSubspace : Set Circle2L2) := by
  have heq : (EvenSubspace : Set Circle2L2) =
      ⋂ k : ℤ, {f : Circle2L2 | fourierEquiv2 f (-k) = fourierEquiv2 f k} := by ext f; simp [EvenSubspace]
  rw [heq]
  exact isClosed_iInter fun k => isClosed_eq
    ((lp.evalCLM ℂ (fun _ : ℤ => ℂ) 2 (-k)).continuous.comp fourierEquiv2.continuous)
    ((lp.evalCLM ℂ (fun _ : ℤ => ℂ) 2 k).continuous.comp fourierEquiv2.continuous)

theorem isClosed_oddSubspace : IsClosed (OddSubspace : Set Circle2L2) := by
  have heq : (OddSubspace : Set Circle2L2) =
      ⋂ k : ℤ, {f : Circle2L2 | fourierEquiv2 f (-k) = -fourierEquiv2 f k} := by ext f; simp [OddSubspace]
  rw [heq]
  exact isClosed_iInter fun k => isClosed_eq
    ((lp.evalCLM ℂ (fun _ : ℤ => ℂ) 2 (-k)).continuous.comp fourierEquiv2.continuous)
    (((lp.evalCLM ℂ (fun _ : ℤ => ℂ) 2 k).continuous.comp fourierEquiv2.continuous).neg)

theorem isClosed_isRealL2 : IsClosed {f : Circle2L2 | IsRealL2 f} := by
  have heq : {f : Circle2L2 | IsRealL2 f} =
      ⋂ k : ℤ, {f : Circle2L2 | starRingEnd ℂ (fourierEquiv2 f k) = fourierEquiv2 f (-k)} := by ext f; simp [IsRealL2]
  rw [heq]
  exact isClosed_iInter fun k => isClosed_eq
    (Complex.continuous_conj.comp ((lp.evalCLM ℂ (fun _ : ℤ => ℂ) 2 k).continuous.comp fourierEquiv2.continuous))
    ((lp.evalCLM ℂ (fun _ : ℤ => ℂ) 2 (-k)).continuous.comp fourierEquiv2.continuous)

theorem constOneL2_mem_evenSubspace : constOneL2 ∈ EvenSubspace := by
  intro k; simp [fourierEquiv2_constOneL2]

theorem constOneL2_isRealL2 : IsRealL2 constOneL2 := by
  intro k
  rw [fourierEquiv2_constOneL2, fourierEquiv2_constOneL2]
  by_cases hk : k = 0
  · subst hk; simp
  · have hnk : -k ≠ 0 := neg_ne_zero.mpr hk
    simp [hk, hnk]

theorem isRealL2_even_im_zero {f : Circle2L2} (he : f ∈ EvenSubspace) (hr : IsRealL2 f) (k : ℤ) :
    (fourierEquiv2 f k).im = 0 := by
  have h := hr k; rw [he k] at h; exact Complex.conj_eq_iff_im.mp h

/-! ## 2. Bounded Fourier Multipliers and Literal Order-`2M` Fejér Operator `K_{2M}` -/

private lemma memℓp_diagMul {w : ℤ → ℂ} {C : ℝ} (hw : ∀ k, ‖w k‖ ≤ C) (x : L2Z) :
    Memℓp (fun k : ℤ => w k * x k) 2 := by
  refine memℓp_two_of_summable_norm_sq ?_
  have hx := (lp2_hasSum_norm_sq x).summable
  refine (hx.mul_left (C ^ 2)).of_nonneg_of_le (fun _ => sq_nonneg _) fun k => ?_
  rw [norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hw k) 2) (sq_nonneg _)

private def diagMulOp (w : ℤ → ℂ) (C : ℝ) (hC : 0 ≤ C) (hw : ∀ k, ‖w k‖ ≤ C) : L2Z →L[ℂ] L2Z :=
  LinearMap.mkContinuous
    { toFun := fun x => ⟨fun k => w k * x k, memℓp_diagMul hw x⟩
      map_add' := fun x y => by ext k; exact mul_add (w k) (x k) (y k)
      map_smul' := fun c x => by ext k; change w k * (c * x k) = c * (w k * x k); ring }
    C
    (fun x => by
      change ‖(⟨fun k => w k * x k, memℓp_diagMul hw x⟩ : L2Z)‖ ≤ C * ‖x‖
      have hsq : ‖(⟨fun k => w k * x k, memℓp_diagMul hw x⟩ : L2Z)‖ ^ 2 ≤ (C * ‖x‖) ^ 2 := by
        rw [lp2_norm_sq_eq_tsum, mul_pow, lp2_norm_sq_eq_tsum, ← tsum_mul_left]
        have hx := (lp2_hasSum_norm_sq x).summable
        have hwx : Summable (fun k : ℤ => ‖w k * x k‖ ^ 2) :=
          (lp2_hasSum_norm_sq ⟨fun k => w k * x k, memℓp_diagMul hw x⟩).summable
        exact hwx.tsum_le_tsum (fun k => by
          rw [norm_mul, mul_pow]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hw k) 2) (sq_nonneg _))
          (hx.mul_left (C ^ 2))
      nlinarith [norm_nonneg (⟨fun k => w k * x k, memℓp_diagMul hw x⟩ : L2Z),
        mul_nonneg hC (norm_nonneg x)])

/-- Bounded Fourier multiplier on `L²(ℝ/2ℤ, ℂ)` with symbol `w : ℤ → ℂ` bounded by `C`. -/
def fourierMultOp (w : ℤ → ℂ) (C : ℝ) (hC : 0 ≤ C) (hw : ∀ k, ‖w k‖ ≤ C) :
    Circle2L2 →L[ℂ] Circle2L2 :=
  fourierEquiv2.symm.toLinearIsometry.toContinuousLinearMap ∘L diagMulOp w C hC hw ∘L
    fourierEquiv2.toLinearIsometry.toContinuousLinearMap

theorem fourierEquiv2_fourierMultOp (w : ℤ → ℂ) (C : ℝ) (hC : 0 ≤ C) (hw : ∀ k, ‖w k‖ ≤ C)
    (f : Circle2L2) (k : ℤ) :
    fourierEquiv2 (fourierMultOp w C hC hw f) k = w k * fourierEquiv2 f k := by
  simp [fourierMultOp, diagMulOp]

theorem norm_fourierMultOp_le (w : ℤ → ℂ) (C : ℝ) (hC : 0 ≤ C) (hw : ∀ k, ‖w k‖ ≤ C) :
    ‖fourierMultOp w C hC hw‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun f => ?_
  calc
    ‖fourierMultOp w C hC hw f‖ = ‖diagMulOp w C hC hw (fourierEquiv2 f)‖ := by
      change ‖fourierEquiv2.symm (diagMulOp w C hC hw (fourierEquiv2 f))‖ = _
      exact fourierEquiv2.symm.norm_map _
    _ ≤ ‖diagMulOp w C hC hw‖ * ‖fourierEquiv2 f‖ := (diagMulOp w C hC hw).le_opNorm _
    _ ≤ C * ‖fourierEquiv2 f‖ :=
      mul_le_mul_of_nonneg_right (LinearMap.mkContinuous_norm_le _ hC _) (norm_nonneg _)
    _ = C * ‖f‖ := by rw [norm_fourierEquiv2]

private lemma inner_fourierMultOp_real_eq {w : ℤ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hw_nn : ∀ k, 0 ≤ w k) (hw_le : ∀ k, w k ≤ C) (f : Circle2L2) :
    (inner ℂ f (fourierMultOp (fun k => (w k : ℂ)) C hC (fun k => by
      rw [Complex.norm_real, Real.norm_of_nonneg (hw_nn k)]; exact hw_le k) f)).re =
      ∑' k : ℤ, w k * ‖fourierEquiv2 f k‖ ^ 2 := by
  have hhs := (lp.hasSum_inner (𝕜 := ℂ) (fourierEquiv2 f)
    (fourierEquiv2 (fourierMultOp (fun k => (w k : ℂ)) C hC (fun k => by
      rw [Complex.norm_real, Real.norm_of_nonneg (hw_nn k)]; exact hw_le k) f))).map
    Complex.reAddGroupHom Complex.continuous_re
  rw [← fourierEquiv2.inner_map_map]
  change Complex.reAddGroupHom (inner ℂ (fourierEquiv2 f) _) = _
  rw [← hhs.tsum_eq]
  refine tsum_congr fun k => ?_
  change (inner ℂ (fourierEquiv2 f k) (fourierEquiv2 (fourierMultOp _ _ _ _ f) k)).re = _
  rw [fourierEquiv2_fourierMultOp]
  simp only [RCLike.inner_apply]
  rw [show (w k : ℂ) * fourierEquiv2 f k * starRingEnd ℂ (fourierEquiv2 f k) =
    (((w k * ‖fourierEquiv2 f k‖ ^ 2 : ℝ)) : ℂ) by
    rw [mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring,
    Complex.ofReal_re]

/-- Literal order-`2M` Fejér Fourier multiplier symbol `w_M(k) = max(0, 1 - |k| / (2 M))`. -/
def fejerWeight (M : ℝ) (k : ℤ) : ℝ :=
  max 0 (1 - |(k : ℝ)| / (2 * M))

lemma fejerWeight_nonneg (M : ℝ) (k : ℤ) : 0 ≤ fejerWeight M k := le_max_left _ _
lemma fejerWeight_le_one {M : ℝ} (hM : 0 < M) (k : ℤ) : fejerWeight M k ≤ 1 := by
  unfold fejerWeight; refine max_le zero_le_one ?_; have : 0 ≤ |(k : ℝ)| / (2 * M) := by positivity
  linarith
lemma fejerWeight_neg (M : ℝ) (k : ℤ) : fejerWeight M (-k) = fejerWeight M k := by simp [fejerWeight]
@[simp] lemma fejerWeight_zero (M : ℝ) : fejerWeight M 0 = 1 := by simp [fejerWeight]
lemma one_sub_fejerWeight_eq (M : ℝ) (k : ℤ) : 1 - fejerWeight M k = min 1 (|(k : ℝ)| / (2 * M)) := by
  unfold fejerWeight
  rcases le_total 0 (1 - |(k : ℝ)| / (2 * M)) with h | h
  · rw [max_eq_right h, min_eq_right (by linarith)]; ring
  · rw [max_eq_left h, min_eq_left (by linarith)]; ring
lemma one_sub_fejerWeight_nonneg {M : ℝ} (hM : 0 < M) (k : ℤ) : 0 ≤ 1 - fejerWeight M k :=
  sub_nonneg.mpr (fejerWeight_le_one hM k)
lemma one_sub_fejerWeight_le_one (M : ℝ) (k : ℤ) : 1 - fejerWeight M k ≤ 1 :=
  sub_le_self 1 (fejerWeight_nonneg M k)

/-- Literal order-`2M` Fejér operator `K_{2M} : L²(ℝ/2ℤ, ℂ) →L[ℂ] L²(ℝ/2ℤ, ℂ)`. -/
def fejerOp (M : ℝ) (hM : 0 < M) : Circle2L2 →L[ℂ] Circle2L2 :=
  fourierMultOp (fun k => (fejerWeight M k : ℂ)) 1 zero_le_one fun k => by
    rw [Complex.norm_real, Real.norm_of_nonneg (fejerWeight_nonneg M k)]
    exact fejerWeight_le_one hM k

theorem fourierEquiv2_fejerOp {M : ℝ} (hM : 0 < M) (f : Circle2L2) (k : ℤ) :
    fourierEquiv2 (fejerOp M hM f) k = (fejerWeight M k : ℂ) * fourierEquiv2 f k :=
  fourierEquiv2_fourierMultOp _ _ _ _ f k

theorem fourierEquiv2_one_sub_fejerOp {M : ℝ} (hM : 0 < M) (f : Circle2L2) (k : ℤ) :
    fourierEquiv2 ((1 - fejerOp M hM) f) k =
      ((1 - fejerWeight M k : ℝ) : ℂ) * fourierEquiv2 f k := by
  simp only [sub_apply, one_apply_eq_self, map_sub, lp.coeFn_sub, Pi.sub_apply, fourierEquiv2_fejerOp]
  push_cast; ring

/-- Positivity `0 ≤ K_{2M}` on `L²(ℝ/2ℤ, ℂ)`. -/
theorem fejerOp_nonneg {M : ℝ} (hM : 0 < M) (f : Circle2L2) :
    0 ≤ (inner ℂ f (fejerOp M hM f)).re := by
  rw [fejerOp, inner_fourierMultOp_real_eq zero_le_one (fejerWeight_nonneg M) (fejerWeight_le_one hM)]
  exact tsum_nonneg fun k => mul_nonneg (fejerWeight_nonneg M k) (sq_nonneg _)

/-- Upper bound `K_{2M} ≤ I` on `L²(ℝ/2ℤ, ℂ)`. -/
theorem fejerOp_le_one {M : ℝ} (hM : 0 < M) (f : Circle2L2) :
    (inner ℂ f (fejerOp M hM f)).re ≤ ‖f‖ ^ 2 := by
  rw [fejerOp, inner_fourierMultOp_real_eq zero_le_one (fejerWeight_nonneg M) (fejerWeight_le_one hM),
    ← norm_fourierEquiv2, lp2_norm_sq_eq_tsum]
  have hf := (lp2_hasSum_norm_sq (fourierEquiv2 f)).summable
  have hwf : Summable (fun k : ℤ => fejerWeight M k * ‖fourierEquiv2 f k‖ ^ 2) :=
    hf.of_nonneg_of_le (fun k => mul_nonneg (fejerWeight_nonneg M k) (sq_nonneg _)) fun k => by
      nlinarith [fejerWeight_le_one hM k, sq_nonneg ‖fourierEquiv2 f k‖]
  exact hwf.tsum_le_tsum (fun k => by nlinarith [fejerWeight_le_one hM k, sq_nonneg ‖fourierEquiv2 f k‖]) hf

/-- Exact operator-norm contraction `‖I - K_{2M}‖ ≤ 1` on `L²(ℝ/2ℤ, ℂ)`. -/
theorem norm_one_sub_fejerOp_le_one {M : ℝ} (hM : 0 < M) :
    ‖(1 : Circle2L2 →L[ℂ] Circle2L2) - fejerOp M hM‖ ≤ 1 := by
  have heq : (1 : Circle2L2 →L[ℂ] Circle2L2) - fejerOp M hM =
      fourierMultOp (fun k => ((1 - fejerWeight M k : ℝ) : ℂ)) 1 zero_le_one (fun k => by
        rw [Complex.norm_real, Real.norm_of_nonneg (one_sub_fejerWeight_nonneg hM k)]
        exact one_sub_fejerWeight_le_one M k) := by
    ext1 f; apply fourierEquiv2.injective; ext k
    rw [fourierEquiv2_one_sub_fejerOp, fourierEquiv2_fourierMultOp]
  rw [heq]
  exact norm_fourierMultOp_le _ _ _ _

theorem fejerOp_mem_evenSubspace {M : ℝ} (hM : 0 < M) {f : Circle2L2} (hf : f ∈ EvenSubspace) :
    fejerOp M hM f ∈ EvenSubspace := fun k => by rw [fourierEquiv2_fejerOp, fourierEquiv2_fejerOp, fejerWeight_neg, hf k]
theorem fejerOp_mem_oddSubspace {M : ℝ} (hM : 0 < M) {f : Circle2L2} (hf : f ∈ OddSubspace) :
    fejerOp M hM f ∈ OddSubspace := fun k => by rw [fourierEquiv2_fejerOp, fourierEquiv2_fejerOp, fejerWeight_neg, hf k, mul_neg]
theorem one_sub_fejerOp_mem_evenSubspace {M : ℝ} (hM : 0 < M) {f : Circle2L2} (hf : f ∈ EvenSubspace) :
    (1 - fejerOp M hM) f ∈ EvenSubspace := EvenSubspace.sub_mem hf (fejerOp_mem_evenSubspace hM hf)
theorem one_sub_fejerOp_mem_oddSubspace {M : ℝ} (hM : 0 < M) {f : Circle2L2} (hf : f ∈ OddSubspace) :
    (1 - fejerOp M hM) f ∈ OddSubspace := OddSubspace.sub_mem hf (fejerOp_mem_oddSubspace hM hf)
theorem one_sub_fejerOp_isRealL2 {M : ℝ} (hM : 0 < M) {f : Circle2L2} (hf : IsRealL2 f) :
    IsRealL2 ((1 - fejerOp M hM) f) := fun k => by
  rw [fourierEquiv2_one_sub_fejerOp, fourierEquiv2_one_sub_fejerOp, map_mul, Complex.conj_ofReal, hf k, fejerWeight_neg]

/-! ## 3. Multiplication Operators `mulOpCircle2`, `M_{v₁}` & Neumann Inversion of `L*` -/

private lemma memLp_mulOpCircle2 {φ : AddCircle (2 : ℝ) → ℂ} {C : ℝ}
    (hmeas : AEStronglyMeasurable φ haar2) (hbdd : ∀ t, ‖φ t‖ ≤ C) (f : Circle2L2) :
    MemLp (fun t => φ t * (f : AddCircle (2 : ℝ) → ℂ) t) 2 haar2 :=
  MemLp.of_le_mul (Lp.memLp f) (hmeas.mul (Lp.aestronglyMeasurable f)) (c := C)
    (Eventually.of_forall fun t => by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hbdd t) (norm_nonneg _))

private def mulOpCircle2Linear (φ : AddCircle (2 : ℝ) → ℂ) (C : ℝ)
    (hmeas : AEStronglyMeasurable φ haar2) (hbdd : ∀ t, ‖φ t‖ ≤ C) :
    Circle2L2 →ₗ[ℂ] Circle2L2 where
  toFun f := (memLp_mulOpCircle2 hmeas hbdd f).toLp _
  map_add' f g := by
    apply Lp.ext_iff.mpr
    filter_upwards [(memLp_mulOpCircle2 hmeas hbdd (f + g)).coeFn_toLp,
      (memLp_mulOpCircle2 hmeas hbdd f).coeFn_toLp,
      (memLp_mulOpCircle2 hmeas hbdd g).coeFn_toLp,
      Lp.coeFn_add f g,
      Lp.coeFn_add ((memLp_mulOpCircle2 hmeas hbdd f).toLp _) ((memLp_mulOpCircle2 hmeas hbdd g).toLp _)]
      with t h1 h2 h3 h4 h5
    simp only [Pi.add_apply] at h4 h5
    rw [h1, h5, h2, h3, h4, mul_add]
  map_smul' c f := by
    apply Lp.ext_iff.mpr
    filter_upwards [(memLp_mulOpCircle2 hmeas hbdd (c • f)).coeFn_toLp,
      (memLp_mulOpCircle2 hmeas hbdd f).coeFn_toLp,
      Lp.coeFn_smul c f,
      Lp.coeFn_smul c ((memLp_mulOpCircle2 hmeas hbdd f).toLp _)] with t h1 h2 h3 h4
    simp only [RingHom.id_apply, h1, h4, Pi.smul_apply, smul_eq_mul, h2, h3]; ring

private lemma norm_mulOpCircle2Linear_le (φ : AddCircle (2 : ℝ) → ℂ) (C : ℝ)
    (hmeas : AEStronglyMeasurable φ haar2) (hbdd : ∀ t, ‖φ t‖ ≤ C) (f : Circle2L2) :
    ‖mulOpCircle2Linear φ C hmeas hbdd f‖ ≤ C * ‖f‖ := by
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [(memLp_mulOpCircle2 hmeas hbdd f).coeFn_toLp] with t ht
  change ‖((memLp_mulOpCircle2 hmeas hbdd f).toLp _ : AddCircle (2 : ℝ) → ℂ) t‖ ≤
    C * ‖(f : AddCircle (2 : ℝ) → ℂ) t‖
  rw [ht, norm_mul]
  exact mul_le_mul_of_nonneg_right (hbdd t) (norm_nonneg _)

/-- Pointwise multiplication operator `M_φ` on `L²(ℝ/2ℤ, ℂ)` for bounded measurable `φ`. -/
def mulOpCircle2 (φ : AddCircle (2 : ℝ) → ℂ) (C : ℝ) (_hC : 0 ≤ C)
    (hmeas : AEStronglyMeasurable φ haar2) (hbdd : ∀ t, ‖φ t‖ ≤ C) :
    Circle2L2 →L[ℂ] Circle2L2 :=
  (mulOpCircle2Linear φ C hmeas hbdd).mkContinuous C (norm_mulOpCircle2Linear_le φ C hmeas hbdd)

theorem mulOpCircle2_coeFn (φ : AddCircle (2 : ℝ) → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hmeas : AEStronglyMeasurable φ haar2) (hbdd : ∀ t, ‖φ t‖ ≤ C) (f : Circle2L2) :
    (mulOpCircle2 φ C hC hmeas hbdd f : AddCircle (2 : ℝ) → ℂ) =ᵐ[haar2]
      fun t => φ t * (f : AddCircle (2 : ℝ) → ℂ) t :=
  (memLp_mulOpCircle2 hmeas hbdd f).coeFn_toLp

theorem norm_mulOpCircle2_le (φ : AddCircle (2 : ℝ) → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hmeas : AEStronglyMeasurable φ haar2) (hbdd : ∀ t, ‖φ t‖ ≤ C) :
    ‖mulOpCircle2 φ C hC hmeas hbdd‖ ≤ C :=
  LinearMap.mkContinuous_norm_le _ hC _

/-- Reflection `t ↦ -t` preserves `haar2` and flips Fourier indices `k ↦ -k`. -/
lemma fourierCoeff_comp_neg (g : AddCircle (2 : ℝ) → ℂ) (k : ℤ) :
    fourierCoeff (fun t : AddCircle (2 : ℝ) => g (-t)) k = fourierCoeff g (-k) := by
  simp only [fourierCoeff, smul_eq_mul, neg_neg]
  have hmp : MeasurePreserving (MeasurableEquiv.neg (AddCircle (2 : ℝ))) haar2 haar2 :=
    Measure.measurePreserving_neg haar2
  have := hmp.integral_comp (MeasurableEquiv.neg (AddCircle (2 : ℝ))).measurableEmbedding
    (fun t => fourier k t * g t)
  rw [← this]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  change fourier (-k) t * g (-t) = fourier k (-t) * g (-t)
  have hneg : fourier (-k) t = fourier k (-t) := by
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective t
    rw [← QuotientAddGroup.mk_neg]
    simp [fourier_coe_apply']
  rw [hneg]

theorem mulOpCircle2_mem_evenSubspace {φ : AddCircle (2 : ℝ) → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hmeas : AEStronglyMeasurable φ haar2) (hbdd : ∀ t, ‖φ t‖ ≤ C)
    (heven : ∀ t, φ (-t) = φ t) {f : Circle2L2} (hf : f ∈ EvenSubspace) :
    mulOpCircle2 φ C hC hmeas hbdd f ∈ EvenSubspace := by
  have hneg_ae : (fun t : AddCircle (2 : ℝ) => (f : AddCircle (2 : ℝ) → ℂ) (-t)) =ᵐ[haar2]
      (f : AddCircle (2 : ℝ) → ℂ) := by
    have hmem : MemLp (fun t : AddCircle (2 : ℝ) => (f : AddCircle (2 : ℝ) → ℂ) (-t)) 2 haar2 :=
      (Lp.memLp f).comp_measurePreserving (Measure.measurePreserving_neg haar2)
    have hEq : hmem.toLp _ = f := by
      apply fourierEquiv2.injective; ext k
      rw [fourierEquiv2_apply, fourierCoeff_congr_ae hmem.coeFn_toLp, fourierCoeff_comp_neg,
        ← fourierEquiv2_apply, hf k]
    exact hmem.coeFn_toLp.symm.trans (by rw [hEq])
  intro k
  rw [fourierEquiv2_apply, fourierEquiv2_apply,
    fourierCoeff_congr_ae (mulOpCircle2_coeFn φ C hC hmeas hbdd f), ← fourierCoeff_comp_neg]
  exact congrFun (fourierCoeff_congr_ae (by
    filter_upwards [hneg_ae] with t ht
    rw [heven t, ht])) k

theorem mulOpCircle2_mem_oddSubspace {φ : AddCircle (2 : ℝ) → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hmeas : AEStronglyMeasurable φ haar2) (hbdd : ∀ t, ‖φ t‖ ≤ C)
    (heven : ∀ t, φ (-t) = φ t) {f : Circle2L2} (hf : f ∈ OddSubspace) :
    mulOpCircle2 φ C hC hmeas hbdd f ∈ OddSubspace := by
  have hneg_ae : (fun t : AddCircle (2 : ℝ) => (f : AddCircle (2 : ℝ) → ℂ) (-t)) =ᵐ[haar2]
      fun t => -(f : AddCircle (2 : ℝ) → ℂ) t := by
    have hmem : MemLp (fun t : AddCircle (2 : ℝ) => (f : AddCircle (2 : ℝ) → ℂ) (-t)) 2 haar2 :=
      (Lp.memLp f).comp_measurePreserving (Measure.measurePreserving_neg haar2)
    have hEq : hmem.toLp _ = -f := by
      apply fourierEquiv2.injective; ext k
      rw [fourierEquiv2_apply, fourierCoeff_congr_ae hmem.coeFn_toLp, fourierCoeff_comp_neg,
        ← fourierEquiv2_apply, hf k, map_neg, lp.coeFn_neg, Pi.neg_apply]
    exact hmem.coeFn_toLp.symm.trans (by rw [hEq]; exact Lp.coeFn_neg f)
  intro k
  rw [fourierEquiv2_apply, fourierEquiv2_apply,
    fourierCoeff_congr_ae (mulOpCircle2_coeFn φ C hC hmeas hbdd f), ← fourierCoeff_comp_neg]
  have hneg_fc : fourierCoeff (fun t => -(φ t * (f : AddCircle (2 : ℝ) → ℂ) t)) k =
      -fourierCoeff (fun t => φ t * (f : AddCircle (2 : ℝ) → ℂ) t) k := by
    simp only [fourierCoeff, smul_eq_mul, mul_neg, integral_neg]
  rw [← hneg_fc]
  exact congrFun (fourierCoeff_congr_ae (by
    filter_upwards [hneg_ae] with t ht
    rw [heven t, ht, mul_neg])) k

theorem mulOpCircle2_isRealL2 {φ : AddCircle (2 : ℝ) → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hmeas : AEStronglyMeasurable (fun t => (φ t : ℂ)) haar2) (hbdd : ∀ t, ‖(φ t : ℂ)‖ ≤ C)
    {f : Circle2L2} (hf : IsRealL2 f) :
    IsRealL2 (mulOpCircle2 (fun t => (φ t : ℂ)) C hC hmeas hbdd f) := by
  have hconj_ae : (fun t : AddCircle (2 : ℝ) => starRingEnd ℂ ((f : AddCircle (2 : ℝ) → ℂ) t)) =ᵐ[haar2]
      (f : AddCircle (2 : ℝ) → ℂ) := by
    have hmem : MemLp (fun t : AddCircle (2 : ℝ) => starRingEnd ℂ ((f : AddCircle (2 : ℝ) → ℂ) t)) 2 haar2 :=
      Complex.conjCLE.toContinuousLinearMap.comp_memLp' (Lp.memLp f)
    have hEq : hmem.toLp _ = f := by
      apply fourierEquiv2.injective; ext k
      rw [fourierEquiv2_apply, fourierCoeff_congr_ae hmem.coeFn_toLp]
      have hc : fourierCoeff (fun t => starRingEnd ℂ ((f : AddCircle (2 : ℝ) → ℂ) t)) k =
          starRingEnd ℂ (fourierCoeff (f : AddCircle (2 : ℝ) → ℂ) (-k)) := by
        simp only [fourierCoeff, smul_eq_mul, neg_neg]
        have hf_int : Integrable (fun t : AddCircle (2 : ℝ) =>
            fourier k t * (f : AddCircle (2 : ℝ) → ℂ) t) haar2 :=
          ((Lp.memLp f).integrable one_le_two).bdd_mul (c := 1)
            (map_continuous (fourier k)).aestronglyMeasurable
            (Eventually.of_forall fun t => by simp)
        change ∫ t : AddCircle (2 : ℝ), fourier (-k) t * starRingEnd ℂ ((f : AddCircle (2 : ℝ) → ℂ) t) ∂haar2 =
          Complex.conjCLE.toContinuousLinearMap (∫ t : AddCircle (2 : ℝ), fourier k t * (f : AddCircle (2 : ℝ) → ℂ) t ∂haar2)
        rw [← Complex.conjCLE.toContinuousLinearMap.integral_comp_comm hf_int]
        refine integral_congr_ae (Eventually.of_forall fun t => ?_)
        change fourier (-k) t * starRingEnd ℂ ((f : AddCircle (2 : ℝ) → ℂ) t) =
          starRingEnd ℂ (fourier k t * (f : AddCircle (2 : ℝ) → ℂ) t)
        rw [map_mul]; congr 1
        obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective t
        simp [← Complex.exp_conj]
      rw [hc, ← fourierEquiv2_apply, hf (-k), neg_neg]
    exact hmem.coeFn_toLp.symm.trans (by rw [hEq])
  intro k
  rw [fourierEquiv2_apply, fourierEquiv2_apply,
    fourierCoeff_congr_ae (mulOpCircle2_coeFn _ C hC hmeas hbdd f)]
  have hmul_int : Integrable (fun t : AddCircle (2 : ℝ) =>
      (φ t : ℂ) * (f : AddCircle (2 : ℝ) → ℂ) t) haar2 :=
    ((Lp.memLp (mulOpCircle2 (fun t => (φ t : ℂ)) C hC hmeas hbdd f)).integrable one_le_two).congr
      (mulOpCircle2_coeFn (fun t => (φ t : ℂ)) C hC hmeas hbdd f)
  have hint : Integrable (fun t : AddCircle (2 : ℝ) =>
      fourier (-k) t * ((φ t : ℂ) * (f : AddCircle (2 : ℝ) → ℂ) t)) haar2 :=
    hmul_int.bdd_mul (c := 1) (map_continuous (fourier (-k))).aestronglyMeasurable
      (Eventually.of_forall fun t => by simp)
  simp only [fourierCoeff, smul_eq_mul, neg_neg]
  change Complex.conjCLE.toContinuousLinearMap
      (∫ t : AddCircle (2 : ℝ), fourier (-k) t * ((φ t : ℂ) * (f : AddCircle (2 : ℝ) → ℂ) t) ∂haar2) =
    ∫ t : AddCircle (2 : ℝ), fourier k t * ((φ t : ℂ) * (f : AddCircle (2 : ℝ) → ℂ) t) ∂haar2
  rw [← Complex.conjCLE.toContinuousLinearMap.integral_comp_comm hint]
  refine integral_congr_ae ?_
  filter_upwards [hconj_ae] with t ht
  change starRingEnd ℂ (fourier (-k) t * ((φ t : ℂ) * (f : AddCircle (2 : ℝ) → ℂ) t)) = _
  rw [map_mul, map_mul, Complex.conj_ofReal, ht]
  congr 1
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective t
  simp [← Complex.exp_conj]

/-- Multiplication operator `M_{v₁}` on `L²(ℝ/2ℤ, ℂ)` for `UncorrelatedBlockPhaseModel`. -/
def mulV1Op (m : UncorrelatedBlockPhaseModel) : Circle2L2 →L[ℂ] Circle2L2 :=
  mulOpCircle2 (fun t => (v1Circle m t : ℂ)) m.v1 m.v1_pos.le
    ((Complex.continuous_ofReal.comp (continuous_v1Circle m)).aestronglyMeasurable)
    (fun t => by
      rw [Complex.norm_real, Real.norm_of_nonneg (v1Circle_nonneg m t)]
      exact v1Circle_le_v1 m t)

theorem norm_mulV1Op_le_v1 (m : UncorrelatedBlockPhaseModel) : ‖mulV1Op m‖ ≤ m.v1 := norm_mulOpCircle2_le _ _ _ _ _
theorem norm_mulV1Op_le_vmax (m : UncorrelatedBlockPhaseModel) : ‖mulV1Op m‖ ≤ m.v_max := le_trans (norm_mulV1Op_le_v1 m) m.v1_le_vmax
theorem mulV1Op_mem_evenSubspace (m : UncorrelatedBlockPhaseModel) {f : Circle2L2} (hf : f ∈ EvenSubspace) : mulV1Op m f ∈ EvenSubspace :=
  mulOpCircle2_mem_evenSubspace _ _ _ (fun t => by simp [v1Circle_even]) hf
theorem mulV1Op_mem_oddSubspace (m : UncorrelatedBlockPhaseModel) {f : Circle2L2} (hf : f ∈ OddSubspace) : mulV1Op m f ∈ OddSubspace :=
  mulOpCircle2_mem_oddSubspace _ _ _ (fun t => by simp [v1Circle_even]) hf
theorem mulV1Op_isRealL2 (m : UncorrelatedBlockPhaseModel) {f : Circle2L2} (hf : IsRealL2 f) : IsRealL2 (mulV1Op m f) :=
  mulOpCircle2_isRealL2 _ _ _ hf

/-- Contraction operator `T = (I - K_{2M}) M_{v₁}` on `L²(ℝ/2ℤ, ℂ)`. -/
def adjointT (m : UncorrelatedBlockPhaseModel) (M : ℝ) (hM : 0 < M) :
    Circle2L2 →L[ℂ] Circle2L2 :=
  (1 - fejerOp M hM) ∘L mulV1Op m

/-- Adjoint conservation operator `L* = I - T = I - (I - K_{2M}) M_{v₁}` on `L²(ℝ/2ℤ, ℂ)`. -/
def adjointLStar (m : UncorrelatedBlockPhaseModel) (M : ℝ) (hM : 0 < M) :
    Circle2L2 →L[ℂ] Circle2L2 :=
  1 - adjointT m M hM

/-- Strict operator-norm contraction `‖T‖ ≤ m.v1 ≤ m.v_max < 1`. -/
theorem norm_adjointT_le_v1 (m : UncorrelatedBlockPhaseModel) {M : ℝ} (hM : 0 < M) :
    ‖adjointT m M hM‖ ≤ m.v1 := by
  calc
    ‖adjointT m M hM‖ ≤ ‖(1 : Circle2L2 →L[ℂ] Circle2L2) - fejerOp M hM‖ * ‖mulV1Op m‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * m.v1 :=
      mul_le_mul (norm_one_sub_fejerOp_le_one hM) (norm_mulV1Op_le_v1 m) (norm_nonneg _) zero_le_one
    _ = m.v1 := one_mul _

theorem norm_adjointT_le_vmax (m : UncorrelatedBlockPhaseModel) {M : ℝ} (hM : 0 < M) :
    ‖adjointT m M hM‖ ≤ m.v_max :=
  le_trans (norm_adjointT_le_v1 m hM) m.v1_le_vmax

theorem norm_adjointT_lt_one (m : UncorrelatedBlockPhaseModel) {M : ℝ} (hM : 0 < M) :
    ‖adjointT m M hM‖ < 1 :=
  lt_of_le_of_lt (norm_adjointT_le_vmax m hM) m.hv_max_lt_one

/-- Exact right-invertibility `L* ∘ (L*)⁻¹ = I` via `Foundations.LibOp.neumannInv`. -/
theorem adjointLStar_comp_neumannInv (m : UncorrelatedBlockPhaseModel) {M : ℝ} (hM : 0 < M) :
    adjointLStar m M hM ∘L neumannInv (adjointT m M hM) = 1 :=
  one_sub_comp_neumannInv (norm_adjointT_lt_one m hM)

/-- Exact left-invertibility `(L*)⁻¹ ∘ L* = I` via `Foundations.LibOp.neumannInv`. -/
theorem neumannInv_comp_adjointLStar (m : UncorrelatedBlockPhaseModel) {M : ℝ} (hM : 0 < M) :
    neumannInv (adjointT m M hM) ∘L adjointLStar m M hM = 1 :=
  neumannInv_comp_one_sub (norm_adjointT_lt_one m hM)

/-- Operator-norm bound `‖(L*)⁻¹‖ ≤ (1 - v_max)⁻¹` on `L²(ℝ/2ℤ, ℂ)`. -/
theorem norm_neumannInv_adjointT_le (m : UncorrelatedBlockPhaseModel) {M : ℝ} (hM : 0 < M) :
    ‖neumannInv (adjointT m M hM)‖ ≤ (1 - m.v_max)⁻¹ := by
  have hle := norm_adjointT_le_vmax m hM
  have hv_nn : 0 ≤ m.v_max := le_trans m.v1_pos.le m.v1_le_vmax
  have hgeom : Summable (fun n : ℕ => m.v_max ^ n) :=
    summable_geometric_of_lt_one hv_nn m.hv_max_lt_one
  have hpow_le : ∀ n : ℕ, ‖(adjointT m M hM) ^ n‖ ≤ m.v_max ^ n := fun n => by
    induction n with
    | zero => rw [pow_zero, pow_zero]; exact ContinuousLinearMap.norm_id_le
    | succ k ih =>
      rw [pow_succ', pow_succ']
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul hle ih (norm_nonneg _) hv_nn)
  have hnorm_sum : Summable (fun n : ℕ => ‖(adjointT m M hM) ^ n‖) :=
    hgeom.of_nonneg_of_le (fun _ => norm_nonneg _) hpow_le
  calc
    ‖neumannInv (adjointT m M hM)‖
        ≤ ∑' n : ℕ, ‖(adjointT m M hM) ^ n‖ := norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' n : ℕ, m.v_max ^ n := hnorm_sum.tsum_le_tsum hpow_le hgeom
    _ = (1 - m.v_max)⁻¹ := tsum_geometric_of_lt_one hv_nn m.hv_max_lt_one

/-- Exact adjoint-conservation solution `ψ_ex = (L*)⁻¹ 1 ∈ L²(ℝ/2ℤ, ℂ)`. -/
def psiEx (m : UncorrelatedBlockPhaseModel) (M : ℝ) (hM : 0 < M) : Circle2L2 :=
  neumannInv (adjointT m M hM) constOneL2

/-- Existence: `L* ψ_ex = 1` in `L²(ℝ/2ℤ, ℂ)`. -/
theorem adjointLStar_psiEx (m : UncorrelatedBlockPhaseModel) {M : ℝ} (hM : 0 < M) :
    adjointLStar m M hM (psiEx m M hM) = constOneL2 := by
  have h := congrArg (fun op : Circle2L2 →L[ℂ] Circle2L2 => op constOneL2)
    (adjointLStar_comp_neumannInv m hM)
  simpa [psiEx] using h

/-- Uniqueness: any `ψ ∈ L²(ℝ/2ℤ, ℂ)` solving `L* ψ = 1` equals `ψ_ex`. -/
theorem psiEx_unique (m : UncorrelatedBlockPhaseModel) {M : ℝ} (hM : 0 < M)
    {ψ : Circle2L2} (hψ : adjointLStar m M hM ψ = constOneL2) :
    ψ = psiEx m M hM := by
  have h := congrArg (fun op : Circle2L2 →L[ℂ] Circle2L2 => op ψ)
    (neumannInv_comp_adjointLStar m hM)
  simp only [ContinuousLinearMap.comp_apply, one_apply_eq_self] at h
  rw [← h, hψ]; rfl

/-- `ψ_ex` lies in the even subspace `H_even`. -/
theorem psiEx_mem_evenSubspace (m : UncorrelatedBlockPhaseModel) {M : ℝ} (hM : 0 < M) :
    psiEx m M hM ∈ EvenSubspace := by
  have hs := (summable_pow_of_norm_lt_one (norm_adjointT_lt_one m hM)).hasSum
  have hev := hs.map (ContinuousLinearMap.apply ℂ Circle2L2 constOneL2)
    (ContinuousLinearMap.apply ℂ Circle2L2 constOneL2).continuous
  have hterm : ∀ n : ℕ, ((adjointT m M hM) ^ n) constOneL2 ∈ EvenSubspace := by
    intro n
    induction n with
    | zero => simpa using constOneL2_mem_evenSubspace
    | succ k ih =>
      rw [pow_succ']
      exact one_sub_fejerOp_mem_evenSubspace hM (mulV1Op_mem_evenSubspace m ih)
  exact isClosed_evenSubspace.mem_of_tendsto hev
    (Eventually.of_forall fun s => EvenSubspace.sum_mem fun n _ => hterm n)

/-- `ψ_ex` is real-valued in `L²(ℝ/2ℤ, ℂ)`. -/
theorem psiEx_isRealL2 (m : UncorrelatedBlockPhaseModel) {M : ℝ} (hM : 0 < M) :
    IsRealL2 (psiEx m M hM) := by
  have hs := (summable_pow_of_norm_lt_one (norm_adjointT_lt_one m hM)).hasSum
  have hev := hs.map (ContinuousLinearMap.apply ℂ Circle2L2 constOneL2)
    (ContinuousLinearMap.apply ℂ Circle2L2 constOneL2).continuous
  have hterm : ∀ n : ℕ, IsRealL2 (((adjointT m M hM) ^ n) constOneL2) := by
    intro n
    induction n with
    | zero => simpa using constOneL2_isRealL2
    | succ k ih =>
      rw [pow_succ']
      exact one_sub_fejerOp_isRealL2 hM (mulV1Op_isRealL2 m ih)
  have hsum_real : ∀ s : Finset ℕ, IsRealL2 (∑ n ∈ s, ((adjointT m M hM) ^ n) constOneL2) := by
    intro s k
    simp only [map_sum, lp.coeFn_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun n _ => hterm n k
  exact isClosed_isRealL2.mem_of_tendsto hev (Eventually.of_forall hsum_real)

end

/-! ## 4. Concrete Non-Vacuity Witness -/

/-- Concrete witness: for any `UncorrelatedBlockPhaseModel` at `M = 2`, `‖T‖ < 1`, `L* ψ_ex = 1`,
and `ψ_ex ∈ EvenSubspace`. -/
example (m : UncorrelatedBlockPhaseModel) :
    ‖adjointT m 2 (by norm_num)‖ < 1 ∧
    adjointLStar m 2 (by norm_num) (psiEx m 2 (by norm_num)) = constOneL2 ∧
    psiEx m 2 (by norm_num) ∈ EvenSubspace :=
  ⟨norm_adjointT_lt_one m (by norm_num),
   adjointLStar_psiEx m (by norm_num),
   psiEx_mem_evenSubspace m (by norm_num)⟩

end HardGapBarrier1.AdjointConservation
