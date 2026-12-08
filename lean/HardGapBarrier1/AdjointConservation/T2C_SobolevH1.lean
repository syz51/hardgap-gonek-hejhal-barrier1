/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import HardGapBarrier1.AdjointConservation.T2C_NeumannL2

/-!
# Barrier 1 Section — Fourier Sobolev Space `H¹(ℝ/2ℤ)`, Commutator `D K_{2M} = K_{2M}^{odd} D` & Product Rule

100% Mathlib-only Sobolev/Fourier infrastructure on `L²(AddCircle 2, ℂ)` (`standalone formalization`):
1. `InH1` and weak derivative `weakDeriv` (`(Df)^(k) = i π k f̂(k)`), linearity, parity
   (`f ∈ EvenSubspace → Df ∈ OddSubspace`), and exact commutator `D K_{2M} = K_{2M}^{odd} D`.
2. Exact Fourier decay of `v1L2 m` and `v1DerivL2 m` via `fourierCoeffOn_of_hasDerivAt_Ioo`:
   `v1DerivL2 = D(v1L2)`, `‖(v₁')^(k)‖ ≤ π v₁(1) / |k|`, `‖(v₁)^(k)‖ ≤ v₁(1) / k²` (`k ≠ 0`).
3. Exact `H¹` product rule `D(M_{v₁} f) = M_{v₁'} f + M_{v₁} (Df)` for all `f ∈ H¹`.
-/

set_option autoImplicit false

open scoped BigOperators ENNReal
open Complex MeasureTheory Set AddCircle ContinuousLinearMap Filter Topology
open Foundations.LibOp

namespace HardGapBarrier1.AdjointConservation

noncomputable section

/-! ## 1. Fourier Sobolev Space `H¹(ℝ/2ℤ)` & Exact Commutator `D K_{2M} = K_{2M}^{odd} D` -/

/-- `f ∈ H¹(ℝ/2ℤ, ℂ)`: there exists `df ∈ L²(ℝ/2ℤ, ℂ)` with `(df)^(k) = i π k f̂(k)` for all `k : ℤ`. -/
def InH1 (f : Circle2L2) : Prop :=
  ∃ df : Circle2L2, ∀ k : ℤ,
    fourierEquiv2 df k = (Complex.I * (Real.pi : ℂ) * (k : ℂ)) * fourierEquiv2 f k

/-- Weak derivative `Df ∈ L²(ℝ/2ℤ, ℂ)` of `f ∈ H¹(ℝ/2ℤ, ℂ)`. -/
def weakDeriv (f : Circle2L2) (hf : InH1 f) : Circle2L2 :=
  Classical.choose hf

theorem fourierEquiv2_weakDeriv {f : Circle2L2} (hf : InH1 f) (k : ℤ) :
    fourierEquiv2 (weakDeriv f hf) k = (Complex.I * (Real.pi : ℂ) * (k : ℂ)) * fourierEquiv2 f k :=
  Classical.choose_spec hf k

theorem weakDeriv_eq_of_fourier {f g : Circle2L2} (hf : InH1 f)
    (hg : ∀ k : ℤ, fourierEquiv2 g k = (Complex.I * (Real.pi : ℂ) * (k : ℂ)) * fourierEquiv2 f k) :
    weakDeriv f hf = g := by
  apply fourierEquiv2.injective; ext k
  rw [fourierEquiv2_weakDeriv hf k, hg k]

theorem InH1.zero : InH1 (0 : Circle2L2) :=
  ⟨0, fun k => by simp⟩

theorem InH1.constOneL2 : InH1 constOneL2 :=
  ⟨0, fun k => by
    rw [map_zero, lp.coeFn_zero, Pi.zero_apply, fourierEquiv2_constOneL2]
    split_ifs with hk
    · subst hk; simp
    · simp⟩

theorem weakDeriv_constOneL2 : weakDeriv constOneL2 InH1.constOneL2 = 0 :=
  weakDeriv_eq_of_fourier InH1.constOneL2 fun k => by
    rw [map_zero, lp.coeFn_zero, Pi.zero_apply, fourierEquiv2_constOneL2]
    split_ifs with hk
    · subst hk; simp
    · simp

theorem InH1.add {f g : Circle2L2} (hf : InH1 f) (hg : InH1 g) : InH1 (f + g) :=
  ⟨weakDeriv f hf + weakDeriv g hg, fun k => by
    simp only [map_add, lp.coeFn_add, Pi.add_apply, fourierEquiv2_weakDeriv]; ring⟩

theorem weakDeriv_add {f g : Circle2L2} (hf : InH1 f) (hg : InH1 g) :
    weakDeriv (f + g) (hf.add hg) = weakDeriv f hf + weakDeriv g hg :=
  weakDeriv_eq_of_fourier (hf.add hg) fun k => by
    simp only [map_add, lp.coeFn_add, Pi.add_apply, fourierEquiv2_weakDeriv]; ring

theorem InH1.sub {f g : Circle2L2} (hf : InH1 f) (hg : InH1 g) : InH1 (f - g) :=
  ⟨weakDeriv f hf - weakDeriv g hg, fun k => by
    simp only [map_sub, lp.coeFn_sub, Pi.sub_apply, fourierEquiv2_weakDeriv]; ring⟩

theorem weakDeriv_sub {f g : Circle2L2} (hf : InH1 f) (hg : InH1 g) :
    weakDeriv (f - g) (hf.sub hg) = weakDeriv f hf - weakDeriv g hg :=
  weakDeriv_eq_of_fourier (hf.sub hg) fun k => by
    simp only [map_sub, lp.coeFn_sub, Pi.sub_apply, fourierEquiv2_weakDeriv]; ring

theorem InH1.smul {f : Circle2L2} (c : ℂ) (hf : InH1 f) : InH1 (c • f) :=
  ⟨c • weakDeriv f hf, fun k => by
    simp only [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, fourierEquiv2_weakDeriv]; ring⟩

theorem weakDeriv_smul {f : Circle2L2} (c : ℂ) (hf : InH1 f) :
    weakDeriv (c • f) (hf.smul c) = c • weakDeriv f hf :=
  weakDeriv_eq_of_fourier (hf.smul c) fun k => by
    simp only [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, fourierEquiv2_weakDeriv]; ring

/-- Weak derivative maps `H¹_even` into `L²_odd`. -/
theorem weakDeriv_mem_oddSubspace {f : Circle2L2} (he : f ∈ EvenSubspace) (hf : InH1 f) :
    weakDeriv f hf ∈ OddSubspace := fun k => by
  rw [fourierEquiv2_weakDeriv, fourierEquiv2_weakDeriv, he k]
  push_cast; ring

/-- Exact Fourier-multiplier preservation of `H¹` and commutator `D K_{2M} = K_{2M}^{odd} D`. -/
theorem InH1.apply_fejerOp {f : Circle2L2} (hf : InH1 f) {M : ℝ} (hM : 0 < M) :
    InH1 (fejerOp M hM f) :=
  ⟨fejerOp M hM (weakDeriv f hf), fun k => by
    rw [fourierEquiv2_fejerOp, fourierEquiv2_fejerOp, fourierEquiv2_weakDeriv]; ring⟩

theorem weakDeriv_fejerOp_comm {f : Circle2L2} (hf : InH1 f) {M : ℝ} (hM : 0 < M) :
    weakDeriv (fejerOp M hM f) (hf.apply_fejerOp hM) = fejerOp M hM (weakDeriv f hf) :=
  weakDeriv_eq_of_fourier (hf.apply_fejerOp hM) fun k => by
    rw [fourierEquiv2_fejerOp, fourierEquiv2_fejerOp, fourierEquiv2_weakDeriv]; ring

theorem InH1.apply_one_sub_fejerOp {f : Circle2L2} (hf : InH1 f) {M : ℝ} (hM : 0 < M) :
    InH1 ((1 - fejerOp M hM) f) :=
  hf.sub (hf.apply_fejerOp hM)

theorem weakDeriv_one_sub_fejerOp_comm {f : Circle2L2} (hf : InH1 f) {M : ℝ} (hM : 0 < M) :
    weakDeriv ((1 - fejerOp M hM) f) (hf.apply_one_sub_fejerOp hM) =
      (1 - fejerOp M hM) (weakDeriv f hf) :=
  weakDeriv_eq_of_fourier (hf.apply_one_sub_fejerOp hM) fun k => by
    rw [fourierEquiv2_one_sub_fejerOp, fourierEquiv2_one_sub_fejerOp, fourierEquiv2_weakDeriv]; ring

/-- `L²` contraction of `(I - K_{2M})` on `H¹`: `‖(I - K_{2M}) f‖_{L²} ≤ ‖Df‖_{L²} / (2 π M)`. -/
theorem norm_one_sub_fejerOp_le_weakDeriv {f : Circle2L2} (hf : InH1 f) {M : ℝ} (hM : 0 < M) :
    ‖(1 - fejerOp M hM) f‖ ≤ ‖weakDeriv f hf‖ / (2 * Real.pi * M) := by
  have hden : 0 < 2 * Real.pi * M := by positivity [Real.pi_pos]
  rw [← norm_fourierEquiv2, ← norm_fourierEquiv2]
  have hsq : ‖fourierEquiv2 ((1 - fejerOp M hM) f)‖ ^ 2 ≤
      (‖fourierEquiv2 (weakDeriv f hf)‖ / (2 * Real.pi * M)) ^ 2 := by
    rw [div_pow, lp2_norm_sq_eq_tsum, lp2_norm_sq_eq_tsum, ← tsum_div_const]
    have h1 := (lp2_hasSum_norm_sq (fourierEquiv2 ((1 - fejerOp M hM) f))).summable
    have h2 := (lp2_hasSum_norm_sq (fourierEquiv2 (weakDeriv f hf))).summable
    refine h1.tsum_le_tsum (fun k => ?_) (h2.div_const _)
    rw [fourierEquiv2_one_sub_fejerOp, fourierEquiv2_weakDeriv, one_sub_fejerWeight_eq]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hmin : min 1 (|(k : ℝ)| / (2 * M)) ≤ |(k : ℝ)| / (2 * M) := min_le_right _ _
    have hmin_nn : 0 ≤ min 1 (|(k : ℝ)| / (2 * M)) := le_min zero_le_one (by positivity)
    have hcoeff : ‖Complex.I * (Real.pi : ℂ) * (k : ℂ)‖ = Real.pi * |(k : ℝ)| := by
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_intCast]
    rw [hcoeff, mul_pow, mul_pow, mul_div_right_comm]
    have hle : (min 1 (|(k : ℝ)| / (2 * M))) ^ 2 ≤ (Real.pi * |(k : ℝ)|) ^ 2 / (2 * Real.pi * M) ^ 2 := by
      have heq : (Real.pi * |(k : ℝ)|) ^ 2 / (2 * Real.pi * M) ^ 2 = (|(k : ℝ)| / (2 * M)) ^ 2 := by
        field_simp [Real.pi_pos.ne', hM.ne']
      rw [heq]
      exact pow_le_pow_left₀ hmin_nn hmin 2
    exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
  have hlhs : 0 ≤ ‖fourierEquiv2 ((1 - fejerOp M hM) f)‖ := norm_nonneg _
  have hrhs : 0 ≤ ‖fourierEquiv2 (weakDeriv f hf)‖ / (2 * Real.pi * M) := by positivity
  nlinarith

/-! ## 2. Exact Fourier Decay of `v₁` and `v₁'` -/

/-- `v₁` as an element of `L²(ℝ/2ℤ, ℂ)`. -/
def v1L2 (m : UncorrelatedBlockPhaseModel) : Circle2L2 :=
  mulV1Op m constOneL2

/-- Multiplication operator `M_{v₁'}` on `L²(ℝ/2ℤ, ℂ)`. -/
def mulV1DerivOp (m : UncorrelatedBlockPhaseModel) : Circle2L2 →L[ℂ] Circle2L2 :=
  mulOpCircle2 (fun t => (v1DerivCircle m t : ℂ)) ((Real.pi ^ 2 / 2) * m.v1)
    (by positivity [m.v1_pos])
    ((Complex.continuous_ofReal.measurable.comp (measurable_v1DerivCircle m)).aestronglyMeasurable)
    (fun t => by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact abs_v1DerivCircle_le m t)

theorem norm_mulV1DerivOp_le (m : UncorrelatedBlockPhaseModel) :
    ‖mulV1DerivOp m‖ ≤ (Real.pi ^ 2 / 2) * m.v1 :=
  norm_mulOpCircle2_le _ _ _ _ _

/-- `v₁'` as an element of `L²(ℝ/2ℤ, ℂ)`. -/
def v1DerivL2 (m : UncorrelatedBlockPhaseModel) : Circle2L2 :=
  mulV1DerivOp m constOneL2

lemma v1L2_coeFn (m : UncorrelatedBlockPhaseModel) :
    (v1L2 m : AddCircle (2 : ℝ) → ℂ) =ᵐ[haar2] fun t => (v1Circle m t : ℂ) := by
  filter_upwards [mulOpCircle2_coeFn (fun t => (v1Circle m t : ℂ)) m.v1 m.v1_pos.le
      ((Complex.continuous_ofReal.comp (continuous_v1Circle m)).aestronglyMeasurable)
      (fun t => by rw [Complex.norm_real, Real.norm_of_nonneg (v1Circle_nonneg m t)]; exact v1Circle_le_v1 m t)
      constOneL2,
    coeFn_fourierLp (T := (2 : ℝ)) 2 0] with t ht h1
  change (mulOpCircle2 _ _ _ _ _ constOneL2 : AddCircle (2 : ℝ) → ℂ) t = _
  rw [ht]; change (v1Circle m t : ℂ) * ((@fourierLp (2 : ℝ) _ 2 _ 0 : AddCircle (2 : ℝ) → ℂ) t) = _
  rw [h1]; simp

lemma v1DerivL2_coeFn (m : UncorrelatedBlockPhaseModel) :
    (v1DerivL2 m : AddCircle (2 : ℝ) → ℂ) =ᵐ[haar2] fun t => (v1DerivCircle m t : ℂ) := by
  filter_upwards [mulOpCircle2_coeFn (fun t => (v1DerivCircle m t : ℂ)) ((Real.pi ^ 2 / 2) * m.v1)
      (by positivity [m.v1_pos])
      ((Complex.continuous_ofReal.measurable.comp (measurable_v1DerivCircle m)).aestronglyMeasurable)
      (fun t => by rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_v1DerivCircle_le m t)
      constOneL2,
    coeFn_fourierLp (T := (2 : ℝ)) 2 0] with t ht h1
  change (mulOpCircle2 _ _ _ _ _ constOneL2 : AddCircle (2 : ℝ) → ℂ) t = _
  rw [ht]; change (v1DerivCircle m t : ℂ) * ((@fourierLp (2 : ℝ) _ 2 _ 0 : AddCircle (2 : ℝ) → ℂ) t) = _
  rw [h1]; simp

lemma fourierCoeff_v1Circle_eq (m : UncorrelatedBlockPhaseModel) (k : ℤ) :
    fourierCoeff (fun t : AddCircle (2 : ℝ) => (v1Circle m t : ℂ)) k =
      fourierCoeffOn (by norm_num : (-1 : ℝ) < 1) (fun x => (blockPhaseVar m.ν x : ℂ)) k := by
  have h1 : (fun t : AddCircle (2 : ℝ) => (v1Circle m t : ℂ)) =
      AddCircle.liftIoc (2 : ℝ) (-1) (fun x => (blockPhaseVar m.ν x : ℂ)) := rfl
  rw [h1, fourierCoeff_liftIoc_eq (T := (2 : ℝ)) (a := (-1 : ℝ))]
  congr 1; norm_num

lemma fourierCoeff_v1DerivCircle_eq (m : UncorrelatedBlockPhaseModel) (k : ℤ) :
    fourierCoeff (fun t : AddCircle (2 : ℝ) => (v1DerivCircle m t : ℂ)) k =
      fourierCoeffOn (by norm_num : (-1 : ℝ) < 1) (fun x => (blockPhaseVarDeriv m.ν x : ℂ)) k := by
  have h1 : (fun t : AddCircle (2 : ℝ) => (v1DerivCircle m t : ℂ)) =
      AddCircle.liftIoc (2 : ℝ) (-1) (fun x => (blockPhaseVarDeriv m.ν x : ℂ)) := rfl
  rw [h1, fourierCoeff_liftIoc_eq (T := (2 : ℝ)) (a := (-1 : ℝ))]
  congr 1; norm_num

/-- Integration by parts: `(v₁')^(k) = i π k (v₁)^(k)` for all `k : ℤ`. -/
theorem fourierEquiv2_v1DerivL2 (m : UncorrelatedBlockPhaseModel) (k : ℤ) :
    fourierEquiv2 (v1DerivL2 m) k =
      (Complex.I * (Real.pi : ℂ) * (k : ℂ)) * fourierEquiv2 (v1L2 m) k := by
  have : IsProbabilityMeasure m.ν := m.hprob
  rw [fourierEquiv2_apply, fourierEquiv2_apply,
    fourierCoeff_congr_ae (v1DerivL2_coeFn m), fourierCoeff_congr_ae (v1L2_coeFn m),
    fourierCoeff_v1DerivCircle_eq, fourierCoeff_v1Circle_eq]
  have hcont : Continuous (fun x : ℝ => (blockPhaseVar m.ν x : ℂ)) :=
    Complex.continuous_ofReal.comp
      (continuous_iff_continuousAt.mpr fun a => (hasDerivAt_blockPhaseVar m a).continuousAt)
  have hcont' : Continuous (fun x : ℝ => (blockPhaseVarDeriv m.ν x : ℂ)) :=
    Complex.continuous_ofReal.comp
      (continuous_iff_continuousAt.mpr fun a => (hasDerivAt_blockPhaseVarDeriv m a).continuousAt)
  by_cases hk : k = 0
  · subst hk
    simp only [Int.cast_zero, mul_zero, zero_mul, fourierCoeffOn_eq_integral, neg_zero, fourier_zero,
      one_smul]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ => (blockPhaseVar m.ν x : ℂ))
      (f' := fun x : ℝ => (blockPhaseVarDeriv m.ν x : ℂ))
      (a := (-1 : ℝ)) (b := 1)
      (fun x _ => (hasDerivAt_blockPhaseVar m x).ofReal_comp)
      (hcont'.intervalIntegrable _ _)
    rw [hftc, blockPhaseVar_even m.ν 1, sub_self, smul_zero]
  · have hibp := fourierCoeffOn_of_hasDerivAt_Ioo (by norm_num : (-1 : ℝ) < 1) hk
      hcont.continuousOn
      (fun x _ => (hasDerivAt_blockPhaseVar m x).ofReal_comp)
      (hcont'.intervalIntegrable _ _)
    rw [blockPhaseVar_even m.ν 1, sub_self, mul_zero, zero_sub] at hibp
    have hden : (-2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero, hk]
    rw [hibp]
    have hsub : ((1 : ℝ) - (-1 : ℝ) : ℂ) = 2 := by norm_num
    push_cast at hsub ⊢
    field_simp [hden, Real.pi_ne_zero, Complex.I_ne_zero, Int.cast_ne_zero.mpr hk]
    ring

theorem v1L2_inH1 (m : UncorrelatedBlockPhaseModel) : InH1 (v1L2 m) :=
  ⟨v1DerivL2 m, fourierEquiv2_v1DerivL2 m⟩

theorem weakDeriv_v1L2 (m : UncorrelatedBlockPhaseModel) :
    weakDeriv (v1L2 m) (v1L2_inH1 m) = v1DerivL2 m :=
  weakDeriv_eq_of_fourier (v1L2_inH1 m) (fourierEquiv2_v1DerivL2 m)

/-- Second-order Fourier decay of `v₁'`: `‖(v₁')^(k)‖ ≤ π v₁(1) / |k|` for `k ≠ 0`. -/
theorem norm_fourierEquiv2_v1DerivL2_le (m : UncorrelatedBlockPhaseModel) {k : ℤ} (hk : k ≠ 0) :
    ‖fourierEquiv2 (v1DerivL2 m) k‖ ≤ Real.pi * m.v1 / |(k : ℝ)| := by
  have : IsProbabilityMeasure m.ν := m.hprob
  rw [fourierEquiv2_apply, fourierCoeff_congr_ae (v1DerivL2_coeFn m), fourierCoeff_v1DerivCircle_eq]
  have hcont' : Continuous (fun x : ℝ => (blockPhaseVarDeriv m.ν x : ℂ)) :=
    Complex.continuous_ofReal.comp
      (continuous_iff_continuousAt.mpr fun a => (hasDerivAt_blockPhaseVarDeriv m a).continuousAt)
  have hcont'' : Continuous (fun x : ℝ => (blockPhaseVarDeriv2 m.ν x : ℂ)) := by
    have : Continuous (blockPhaseVarDeriv2 m.ν) := by
      refine continuous_iff_continuousAt.mpr fun a => ?_
      have hdom : ∀ᵐ p : ℝ × ℝ ∂(m.ν.prod m.ν), ∀ x : ℝ,
          ‖4 * Real.pi ^ 2 * (p.2 - p.1) ^ 2 * Real.cos (2 * Real.pi * x * (p.2 - p.1))‖ ≤ Real.pi ^ 2 := by
        filter_upwards [ae_prod_mem_quarter m] with p hp x
        have hd : |p.2 - p.1| ≤ 1 / 2 := by
          rw [abs_le]; constructor <;> linarith [hp.1.1, hp.1.2, hp.2.1, hp.2.2]
        have hdsq : (p.2 - p.1) ^ 2 ≤ 1 / 4 := by
          have := pow_le_pow_left₀ (abs_nonneg _) hd 2; rw [sq_abs] at this; linarith
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
        have h1 : 4 * Real.pi ^ 2 * (p.2 - p.1) ^ 2 ≤ Real.pi ^ 2 := by nlinarith [sq_nonneg Real.pi]
        have h2 : 0 ≤ 4 * Real.pi ^ 2 * (p.2 - p.1) ^ 2 := by positivity
        nlinarith [Real.abs_cos_le_one (2 * Real.pi * x * (p.2 - p.1))]
      exact continuousAt_of_dominated
        (Eventually.of_forall fun x =>
          ((by fun_prop : Continuous fun p : ℝ × ℝ =>
            4 * Real.pi ^ 2 * (p.2 - p.1) ^ 2 * Real.cos (2 * Real.pi * x * (p.2 - p.1)))).aestronglyMeasurable)
        (Eventually.of_forall fun x => hdom.mono fun p hp => hp x)
        (integrable_const _)
        (Eventually.of_forall fun p => (by fun_prop : Continuous fun x : ℝ =>
          4 * Real.pi ^ 2 * (p.2 - p.1) ^ 2 * Real.cos (2 * Real.pi * x * (p.2 - p.1))).continuousAt)
    exact Complex.continuous_ofReal.comp this
  have hibp := fourierCoeffOn_of_hasDerivAt_Ioo (by norm_num : (-1 : ℝ) < 1) hk
    hcont'.continuousOn
    (fun x _ => (hasDerivAt_blockPhaseVarDeriv m x).ofReal_comp)
    (hcont''.intervalIntegrable _ _)
  rw [hibp, norm_mul]
  have hpref : ‖(1 : ℂ) / (-2 * (Real.pi : ℂ) * Complex.I * (k : ℂ))‖ = 1 / (2 * Real.pi * |(k : ℝ)|) := by
    rw [norm_div, norm_one, norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one,
      norm_neg, norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_intCast]
  have hbd1 : ‖fourier (-k) ((-1 : ℝ) : AddCircle ((1 : ℝ) - (-1 : ℝ))) *
      ((blockPhaseVarDeriv m.ν 1 : ℂ) - (blockPhaseVarDeriv m.ν (-1) : ℂ))‖ ≤ Real.pi ^ 2 * m.v1 := by
    have hfn : ‖fourier (-k) ((-1 : ℝ) : AddCircle ((1 : ℝ) - (-1 : ℝ)))‖ = 1 := by
      rw [fourier_apply]; exact Circle.norm_coe _
    rw [norm_mul, hfn, one_mul, blockPhaseVarDeriv_odd m.ν 1]
    have : ((blockPhaseVarDeriv m.ν 1 : ℂ) - ((-blockPhaseVarDeriv m.ν 1 : ℝ) : ℂ)) =
        (((2 * blockPhaseVarDeriv m.ν 1 : ℝ)) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h1 := abs_blockPhaseVarDeriv_le m (by norm_num : |(1 : ℝ)| ≤ 1)
    linarith
  have hbd2 : ‖(((1 : ℝ) - (-1 : ℝ) : ℝ) : ℂ) *
      fourierCoeffOn (by norm_num : (-1 : ℝ) < 1) (fun x => (blockPhaseVarDeriv2 m.ν x : ℂ)) k‖ ≤
      Real.pi ^ 2 * m.v1 := by
    rw [fourierCoeffOn_eq_integral, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    have hcoeff : ‖(1 / ((1 : ℝ) - (-1 : ℝ))) •
        ∫ x in (-1 : ℝ)..1, fourier (-k) (x : AddCircle ((1 : ℝ) - (-1 : ℝ))) •
          (blockPhaseVarDeriv2 m.ν x : ℂ)‖ ≤ (Real.pi ^ 2 / 2) * m.v1 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      have hint_le : ‖∫ x in (-1 : ℝ)..1,
          fourier (-k) (x : AddCircle ((1 : ℝ) - (-1 : ℝ))) • (blockPhaseVarDeriv2 m.ν x : ℂ)‖ ≤
          ((Real.pi ^ 2 / 2) * m.v1) * |(1 : ℝ) - (-1 : ℝ)| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun x _ => ?_
        have hfn : ‖fourier (-k) (x : AddCircle ((1 : ℝ) - (-1 : ℝ)))‖ = 1 := by
          rw [fourier_apply]; exact Circle.norm_coe _
        rw [norm_smul, hfn, one_mul, Complex.norm_real, Real.norm_eq_abs]
        exact abs_blockPhaseVarDeriv2_le m x
      norm_num at hint_le ⊢
      linarith
    norm_num at hcoeff ⊢
    linarith
  rw [hpref]
  have htri : ‖fourier (-k) ((-1 : ℝ) : AddCircle ((1 : ℝ) - (-1 : ℝ))) *
      ((blockPhaseVarDeriv m.ν 1 : ℂ) - (blockPhaseVarDeriv m.ν (-1) : ℂ)) -
      (((1 : ℝ) - (-1 : ℝ) : ℝ) : ℂ) *
      fourierCoeffOn (by norm_num : (-1 : ℝ) < 1) (fun x => (blockPhaseVarDeriv2 m.ν x : ℂ)) k‖ ≤
      2 * Real.pi ^ 2 * m.v1 := by
    calc
      _ ≤ ‖fourier (-k) ((-1 : ℝ) : AddCircle ((1 : ℝ) - (-1 : ℝ))) *
            ((blockPhaseVarDeriv m.ν 1 : ℂ) - (blockPhaseVarDeriv m.ν (-1) : ℂ))‖ +
          ‖(((1 : ℝ) - (-1 : ℝ) : ℝ) : ℂ) *
            fourierCoeffOn (by norm_num : (-1 : ℝ) < 1) (fun x => (blockPhaseVarDeriv2 m.ν x : ℂ)) k‖ :=
          norm_sub_le _ _
      _ ≤ Real.pi ^ 2 * m.v1 + Real.pi ^ 2 * m.v1 := add_le_add hbd1 hbd2
      _ = 2 * Real.pi ^ 2 * m.v1 := by ring
  have hk' : (0 : ℝ) < |(k : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hk)
  have hden_nn : 0 ≤ 1 / (2 * Real.pi * |(k : ℝ)|) := div_nonneg zero_le_one (by positivity [Real.pi_pos, hk'])
  rw [Complex.ofReal_sub] at htri
  refine (mul_le_mul_of_nonneg_left htri hden_nn).trans_eq ?_
  field_simp [Real.pi_pos.ne', hk'.ne']

/-- Second-order Fourier decay of `v₁`: `‖(v₁)^(k)‖ ≤ v₁(1) / k²` for `k ≠ 0`. -/
theorem norm_fourierEquiv2_v1L2_le (m : UncorrelatedBlockPhaseModel) {k : ℤ} (hk : k ≠ 0) :
    ‖fourierEquiv2 (v1L2 m) k‖ ≤ m.v1 / (k : ℝ) ^ 2 := by
  have h1 := norm_fourierEquiv2_v1DerivL2_le m hk
  rw [fourierEquiv2_v1DerivL2, norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_intCast] at h1
  have hk_pos : (0 : ℝ) < |(k : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hk)
  rw [← sq_abs (k : ℝ), le_div_iff₀ (sq_pos_of_pos hk_pos)]
  have h2 := (le_div_iff₀ hk_pos).mp h1
  nlinarith [Real.pi_pos]

/-! ## 3. Exact `H¹` Product Rule `D(M_{v₁} f) = M_{v₁'} f + M_{v₁} (Df)` -/

private lemma fourierCoeff_mul_fourier (φ : AddCircle (2 : ℝ) → ℂ) (n k : ℤ) :
    fourierCoeff (fun t : AddCircle (2 : ℝ) => φ t * fourier n t) k = fourierCoeff φ (k - n) := by
  simp only [fourierCoeff, smul_eq_mul]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  dsimp only
  have hmul : fourier (-k) t * (φ t * fourier n t) = (fourier (-k) t * fourier n t) * φ t := by ring
  rw [hmul, ← fourier_add]
  have hidx : -k + n = -(k - n) := by ring
  rw [hidx]

private lemma fourierEquiv2_mulOp_fourierLp (φ : AddCircle (2 : ℝ) → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hmeas : AEStronglyMeasurable φ haar2) (hbdd : ∀ t, ‖φ t‖ ≤ C) (n k : ℤ) :
    fourierEquiv2 (mulOpCircle2 φ C hC hmeas hbdd (@fourierLp (2 : ℝ) _ 2 _ n)) k =
      fourierCoeff φ (k - n) := by
  rw [fourierEquiv2_apply,
    fourierCoeff_congr_ae (mulOpCircle2_coeFn φ C hC hmeas hbdd _)]
  have hae : (fun t : AddCircle (2 : ℝ) => φ t * ((@fourierLp (2 : ℝ) _ 2 _ n : AddCircle (2 : ℝ) → ℂ) t)) =ᵐ[haar2]
      fun t => φ t * fourier n t := by
    filter_upwards [coeFn_fourierLp (T := (2 : ℝ)) 2 n] with t ht
    rw [ht]
  rw [fourierCoeff_congr_ae hae, fourierCoeff_mul_fourier]

private lemma fourierEquiv2_mulV1_deriv (m : UncorrelatedBlockPhaseModel) {f : Circle2L2} (hf : InH1 f)
    (k : ℤ) :
    fourierEquiv2 (mulV1DerivOp m f + mulV1Op m (weakDeriv f hf)) k =
      (Complex.I * (Real.pi : ℂ) * (k : ℂ)) * fourierEquiv2 (mulV1Op m f) k := by
  let e : ℤ → Circle2L2 := fun n => @fourierLp (2 : ℝ) _ 2 _ n
  have hbasis : ∀ n : ℤ,
      fourierEquiv2 (mulV1DerivOp m (e n) +
          mulV1Op m ((Complex.I * (Real.pi : ℂ) * (n : ℂ)) • e n)) k =
        (Complex.I * (Real.pi : ℂ) * (k : ℂ)) * fourierEquiv2 (mulV1Op m (e n)) k := by
    intro n
    simp only [map_add, map_smul, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, mulV1DerivOp, mulV1Op, e, fourierEquiv2_mulOp_fourierLp]
    have hkn := fourierEquiv2_v1DerivL2 m (k - n)
    rw [fourierEquiv2_apply, fourierEquiv2_apply,
      fourierCoeff_congr_ae (v1DerivL2_coeFn m), fourierCoeff_congr_ae (v1L2_coeFn m)] at hkn
    rw [hkn]; push_cast; ring
  have hsum_f : HasSum (fun n : ℤ => fourierEquiv2 f n • e n) f := by
    simpa [fourierEquiv2, e, coe_fourierBasis] using (@fourierBasis (2 : ℝ) _).hasSum_repr f
  have hsum_df : HasSum (fun n : ℤ => fourierEquiv2 (weakDeriv f hf) n • e n) (weakDeriv f hf) := by
    simpa [fourierEquiv2, e, coe_fourierBasis] using
      (@fourierBasis (2 : ℝ) _).hasSum_repr (weakDeriv f hf)
  let evalK : Circle2L2 →L[ℂ] ℂ :=
    (lp.evalCLM ℂ (fun _ : ℤ => ℂ) 2 k).comp fourierEquiv2.toLinearIsometry.toContinuousLinearMap
  have hL1 : HasSum (fun n : ℤ => fourierEquiv2 f n * evalK (mulV1DerivOp m (e n)))
      (evalK (mulV1DerivOp m f)) :=
    (hsum_f.map (evalK.comp (mulV1DerivOp m)) (evalK.comp (mulV1DerivOp m)).continuous).congr_fun
      fun n => by
        change fourierEquiv2 f n * evalK (mulV1DerivOp m (e n)) =
          evalK (mulV1DerivOp m (fourierEquiv2 f n • e n))
        rw [map_smul, map_smul, smul_eq_mul]
  have hL2 : HasSum (fun n : ℤ =>
        fourierEquiv2 f n * evalK (mulV1Op m ((Complex.I * (Real.pi : ℂ) * (n : ℂ)) • e n)))
      (evalK (mulV1Op m (weakDeriv f hf))) :=
    (hsum_df.map (evalK.comp (mulV1Op m)) (evalK.comp (mulV1Op m)).continuous).congr_fun fun n => by
      change fourierEquiv2 f n * evalK (mulV1Op m ((Complex.I * (Real.pi : ℂ) * (n : ℂ)) • e n)) =
        evalK (mulV1Op m (fourierEquiv2 (weakDeriv f hf) n • e n))
      rw [fourierEquiv2_weakDeriv hf n, map_smul, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      ring
  have hR : HasSum (fun n : ℤ =>
        fourierEquiv2 f n * ((Complex.I * (Real.pi : ℂ) * (k : ℂ)) * evalK (mulV1Op m (e n))))
      ((Complex.I * (Real.pi : ℂ) * (k : ℂ)) * evalK (mulV1Op m f)) :=
    ((hsum_f.map (evalK.comp (mulV1Op m)) (evalK.comp (mulV1Op m)).continuous).mul_left
      (Complex.I * (Real.pi : ℂ) * (k : ℂ))).congr_fun fun n => by
      change fourierEquiv2 f n * ((Complex.I * (Real.pi : ℂ) * (k : ℂ)) * evalK (mulV1Op m (e n))) =
        (Complex.I * (Real.pi : ℂ) * (k : ℂ)) * evalK (mulV1Op m (fourierEquiv2 f n • e n))
      rw [map_smul, map_smul, smul_eq_mul]; ring
  have hL : HasSum (fun n : ℤ =>
        fourierEquiv2 f n * ((Complex.I * (Real.pi : ℂ) * (k : ℂ)) * evalK (mulV1Op m (e n))))
      (evalK (mulV1DerivOp m f + mulV1Op m (weakDeriv f hf))) := by
    have hadd := hL1.add hL2
    rw [← map_add] at hadd
    refine hadd.congr_fun fun n => ?_
    have hb := hbasis n
    dsimp only
    rw [← mul_add, ← map_add]
    exact congrArg (fourierEquiv2 f n * ·) hb.symm
  exact hL.unique hR

/-- Exact `H¹` product rule `D(M_{v₁} f) = M_{v₁'} f + M_{v₁} (Df)` for all `f ∈ H¹(ℝ/2ℤ, ℂ)`. -/
theorem InH1.apply_mulV1Op (m : UncorrelatedBlockPhaseModel) {f : Circle2L2} (hf : InH1 f) :
    InH1 (mulV1Op m f) :=
  ⟨mulV1DerivOp m f + mulV1Op m (weakDeriv f hf), fourierEquiv2_mulV1_deriv m hf⟩

theorem weakDeriv_mulV1Op (m : UncorrelatedBlockPhaseModel) {f : Circle2L2} (hf : InH1 f) :
    weakDeriv (mulV1Op m f) (hf.apply_mulV1Op m) = mulV1DerivOp m f + mulV1Op m (weakDeriv f hf) :=
  weakDeriv_eq_of_fourier (hf.apply_mulV1Op m) (fourierEquiv2_mulV1_deriv m hf)

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: `constOneL2 ∈ H¹`, `v1L2 m ∈ H¹`, and `D K_{2M} = K_{2M}^{odd} D` on `v1L2 m`. -/
example (m : UncorrelatedBlockPhaseModel) :
    InH1 constOneL2 ∧
    InH1 (v1L2 m) ∧
    weakDeriv (fejerOp 2 (by norm_num) (v1L2 m)) ((v1L2_inH1 m).apply_fejerOp (by norm_num)) =
      fejerOp 2 (by norm_num) (weakDeriv (v1L2 m) (v1L2_inH1 m)) :=
  ⟨InH1.constOneL2, v1L2_inH1 m, weakDeriv_fejerOp_comm (v1L2_inH1 m) (by norm_num)⟩

end HardGapBarrier1.AdjointConservation
