/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import HardGapBarrier1.AdjointConservation.T2C_UniversalMargin
import HardGapBarrier1.AdjointConservation.T2C_AdjointDefs
import HardGapBarrier1.AdjointConservation.T2C_S09Sym4Bonus

/-!
# Barrier 1 Section — Full Pure-Mathlib Adjoint-Conservation `L¹` Lower Bound (`T2C_AdjointDischarge`)

100% Mathlib-only closure of Barrier 1 open gap (`standalone formalization`, `0 sorry`, `0` custom axioms,
`0` external-hypothesis assumptions): literal block-phase operator `blockPhaseOp = I - M_{v₁}(I - K_{2M})`, exact
`L²` & distributional adjoint identities, `l1_lower_psiStar`, `adjoint_l1_lower_above_M0`,
`adjoint_l1_lower_allM_small_vmax`, plus re-export of the `regularized-dual` `Sym4` (`v_max = 1`) bonus
(`T2C_S09Sym4Bonus`).
-/

set_option autoImplicit false

open scoped BigOperators ENNReal
open Complex MeasureTheory Set AddCircle ContinuousLinearMap Filter Topology intervalIntegral
open Foundations.LibOp

namespace HardGapBarrier1.AdjointConservation

noncomputable section

/-! ## 1. Literal Block-Phase Operator `L_M` & Exact `L²` Adjoint Identity -/

/-- Self-adjointness of `fejerOp M hM` on `L²(ℝ/2ℤ, ℂ)` via Parseval. -/
theorem inner_fejerOp_eq {M : ℝ} (hM : 0 < M) (f g : Circle2L2) :
    inner ℂ (fejerOp M hM f) g = inner ℂ f (fejerOp M hM g) := by
  rw [← fourierEquiv2.inner_map_map, ← fourierEquiv2.inner_map_map,
    lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun k => ?_
  rw [fourierEquiv2_fejerOp, fourierEquiv2_fejerOp, RCLike.inner_apply, RCLike.inner_apply,
    map_mul, Complex.conj_ofReal]
  ring

/-- Self-adjointness of `mulV1Op m` on `L²(ℝ/2ℤ, ℂ)`. -/
theorem inner_mulV1Op_eq (m : UncorrelatedBlockPhaseModel) (f g : Circle2L2) :
    inner ℂ (mulV1Op m f) g = inner ℂ f (mulV1Op m g) := by
  rw [L2.inner_def, L2.inner_def]
  have hf : (mulV1Op m f : AddCircle (2 : ℝ) → ℂ) =ᵐ[haar2]
      fun t => (v1Circle m t : ℂ) * (f : AddCircle (2 : ℝ) → ℂ) t :=
    mulOpCircle2_coeFn (fun t => (v1Circle m t : ℂ)) m.v1 m.v1_pos.le
      (Complex.continuous_ofReal.comp (continuous_v1Circle m)).aestronglyMeasurable
      (fun t => by rw [Complex.norm_real, Real.norm_of_nonneg (v1Circle_nonneg m t)]; exact v1Circle_le_v1 m t) f
  have hg : (mulV1Op m g : AddCircle (2 : ℝ) → ℂ) =ᵐ[haar2]
      fun t => (v1Circle m t : ℂ) * (g : AddCircle (2 : ℝ) → ℂ) t :=
    mulOpCircle2_coeFn (fun t => (v1Circle m t : ℂ)) m.v1 m.v1_pos.le
      (Complex.continuous_ofReal.comp (continuous_v1Circle m)).aestronglyMeasurable
      (fun t => by rw [Complex.norm_real, Real.norm_of_nonneg (v1Circle_nonneg m t)]; exact v1Circle_le_v1 m t) g
  refine integral_congr_ae ?_
  filter_upwards [hf, hg] with t hft hgt
  rw [hft, hgt, RCLike.inner_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  ring

/-- Exact `L²` adjoint identity `⟨L_M* ψ, f⟩ = ⟨ψ, L_M f⟩`. -/
theorem inner_adjointLStar_eq_blockPhaseOp (m : UncorrelatedBlockPhaseModel) {M : ℝ} (hM : 0 < M)
    (ψ f : Circle2L2) :
    inner ℂ (adjointLStar m M hM ψ) f = inner ℂ ψ (blockPhaseOp m M hM f) := by
  have h1 : inner ℂ (((1 : Circle2L2 →L[ℂ] Circle2L2) - fejerOp M hM) (mulV1Op m ψ)) f =
      inner ℂ ψ (mulV1Op m (((1 : Circle2L2 →L[ℂ] Circle2L2) - fejerOp M hM) f)) := by
    simp only [sub_apply, one_apply_eq_self, inner_sub_left]
    rw [inner_mulV1Op_eq, inner_fejerOp_eq, inner_mulV1Op_eq, map_sub, inner_sub_right]
  change inner ℂ (ψ - ((1 : Circle2L2 →L[ℂ] Circle2L2) - fejerOp M hM) (mulV1Op m ψ)) f =
    inner ℂ ψ (f - mulV1Op m (((1 : Circle2L2 →L[ℂ] Circle2L2) - fejerOp M hM) f))
  rw [inner_sub_left, inner_sub_right, h1]

/-! ## 2. Literal Block-Phase Density, Distributional Adjoint Identity & Duality Bound -/

lemma continuous_fejerKernelReal (M : ℝ) : Continuous (fejerKernelReal M) := by
  unfold fejerKernelReal
  exact continuous_finsetSum _ fun k _ =>
    continuous_const.mul (Complex.continuous_re.comp (map_continuous (fourier k)))

lemma fejerKernelReal_even (M : ℝ) (t : AddCircle (2 : ℝ)) :
    fejerKernelReal M (-t) = fejerKernelReal M t := by
  unfold fejerKernelReal
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective t
  rw [← QuotientAddGroup.mk_neg, fourier_coe_re, fourier_coe_re]
  rw [show Real.pi * (k : ℝ) * (-x) = -(Real.pi * (k : ℝ) * x) by ring, Real.cos_neg]

/-- Exact pairing of `fejerKernelReal M` against `v₁ ψ` equals `Re((K_{2M}(M_{v₁} ψ))(0))`. -/
lemma integral_fejerKernelReal_mul_v1_eq (m : UncorrelatedBlockPhaseModel) {M : ℝ} (hM : 0 < M)
    {ψ : AddCircle (2 : ℝ) → ℝ} (hψ_cont : Continuous ψ) {ψL2 : Circle2L2}
    (hψ_ae : (fun t => (ψ t : ℂ)) =ᵐ[haar2] (ψL2 : AddCircle (2 : ℝ) → ℂ)) :
    ∫ t : AddCircle (2 : ℝ), fejerKernelReal M t * (v1Circle m t * ψ t) ∂haar2 =
      (fourierEval (fejerOp M hM (mulV1Op m ψL2)) 0).re := by
  rw [fourierEval_fejerOp_eq_finset hM]
  set S : Finset ℤ := Finset.Icc (-((Nat.floor (2 * M) : ℕ) : ℤ)) ((Nat.floor (2 * M) : ℕ) : ℤ)
  unfold fejerKernelReal
  simp_rw [Finset.sum_mul]
  rw [integral_finsetSum
    (f := fun k t => fejerWeight M k * (fourier (T := (2 : ℝ)) k t).re * (v1Circle m t * ψ t)) _
    fun k _ => ((continuous_const.mul (Complex.continuous_re.comp (map_continuous (fourier k)))).mul
      ((continuous_v1Circle m).mul hψ_cont)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)]
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h0 : fourier (T := (2 : ℝ)) k (0 : AddCircle (2 : ℝ)) = 1 := by simp [fourier_apply]
  rw [h0, mul_one, Complex.re_ofReal_mul]
  have hmul : (mulV1Op m ψL2 : AddCircle (2 : ℝ) → ℂ) =ᵐ[haar2]
      fun t => ((v1Circle m t * ψ t : ℝ) : ℂ) := by
    have hm1 := mulOpCircle2_coeFn (fun t => (v1Circle m t : ℂ)) m.v1 m.v1_pos.le
      (Complex.continuous_ofReal.comp (continuous_v1Circle m)).aestronglyMeasurable
      (fun t => by rw [Complex.norm_real, Real.norm_of_nonneg (v1Circle_nonneg m t)]; exact v1Circle_le_v1 m t) ψL2
    filter_upwards [hm1, hψ_ae] with t ht1 ht2
    dsimp only [mulV1Op]
    rw [ht1, ← ht2]; push_cast; rfl
  have hfc_re : (fourierEquiv2 (mulV1Op m ψL2) k).re =
      ∫ t : AddCircle (2 : ℝ), (fourier (T := (2 : ℝ)) k t).re * (v1Circle m t * ψ t) ∂haar2 := by
    rw [fourierEquiv2_apply, fourierCoeff, ← Complex.reCLM_apply]
    have hae : (fun t => fourier (T := (2 : ℝ)) (-k) t • (mulV1Op m ψL2 : AddCircle (2 : ℝ) → ℂ) t) =ᵐ[haar2]
        fun t => fourier (T := (2 : ℝ)) (-k) t * ((v1Circle m t * ψ t : ℝ) : ℂ) := by
      filter_upwards [hmul] with t ht; rw [smul_eq_mul, ht]
    rw [integral_congr_ae hae, ← Complex.reCLM.integral_comp_comm
      (φ := fun t => fourier (T := (2 : ℝ)) (-k) t * ((v1Circle m t * ψ t : ℝ) : ℂ))
      (((map_continuous (fourier (-k))).mul (Complex.continuous_ofReal.comp ((continuous_v1Circle m).mul hψ_cont))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))]
    congr 1; ext t
    change (fourier (T := (2 : ℝ)) (-k) t * ((v1Circle m t * ψ t : ℝ) : ℂ)).re = _
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    congr 1
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective t
    rw [fourier_coe_re, fourier_coe_re, show Real.pi * ((-k : ℤ) : ℝ) * x = -(Real.pi * (k : ℝ) * x) by push_cast; ring,
      Real.cos_neg]
  rw [hfc_re, ← MeasureTheory.integral_const_mul]
  congr 1; ext t; ring

/-- Convert `∫_0^1 h(α) dα` to `∫_{AddCircle 2} h dhaar2` for even continuous `h : AddCircle 2 → ℝ`. -/
lemma integral_I01_eq_haar2_of_even {h : AddCircle (2 : ℝ) → ℝ} (hh : Continuous h)
    (heven : ∀ t, h (-t) = h t) :
    ∫ α in (0 : ℝ)..1, h (α : AddCircle (2 : ℝ)) = ∫ t : AddCircle (2 : ℝ), h t ∂haar2 := by
  rw [integral_haar2_eq_half_intervalIntegral hh]
  have hneg : ∫ α in (-1 : ℝ)..0, h (α : AddCircle (2 : ℝ)) = ∫ α in (0 : ℝ)..1, h (α : AddCircle (2 : ℝ)) := by
    have hcomp := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 1)
      (f := fun α : ℝ => h (α : AddCircle (2 : ℝ)))
    simp only [neg_zero] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun α _ => ?_
    rw [show ((-α : ℝ) : AddCircle (2 : ℝ)) = -(α : AddCircle (2 : ℝ)) by simp, heven]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (f := fun α : ℝ => h (α : AddCircle (2 : ℝ)))
    ((hh.comp QuotientAddGroup.continuous_mk).intervalIntegrable (-1 : ℝ) (0 : ℝ))
    ((hh.comp QuotientAddGroup.continuous_mk).intervalIntegrable (0 : ℝ) (1 : ℝ)), hneg]
  ring

/-- **Exact Distributional Adjoint Identity** for `F_y = L_M(δ₀/2 + f_u)` against `ψ*` (`L_M* ψ* = c₀`):
`(1/2) ψ*(0) + ∫_0^1 ψ*(α) F_y(α) dα = c₀ * (1/2 + ∫_0^1 f_u(α) dα)`. -/
theorem exact_adjoint_pairing_psiStar (m : UncorrelatedBlockPhaseModel) {M : ℝ} (hM : 0 < M)
    {f_u : AddCircle (2 : ℝ) → ℝ} {f_uL2 : Circle2L2}
    (hfu_cont : Continuous f_u) (hfu_even : ∀ t, f_u (-t) = f_u t)
    (hfu_evenL2 : f_uL2 ∈ EvenSubspace) (hfu_realL2 : IsRealL2 f_uL2)
    (hfu_ae : (fun t => (f_u t : ℂ)) =ᵐ[haar2] (f_uL2 : AddCircle (2 : ℝ) → ℂ)) :
    (1 / 2 : ℝ) * psiStarFun m M hM 0 +
      ∫ α in (0 : ℝ)..1, psiStarFun m M hM (α : AddCircle (2 : ℝ)) *
        blockPhaseDensity m M hM f_u f_uL2 (α : AddCircle (2 : ℝ)) =
      c0Val m M hM * ((1 / 2 : ℝ) + ∫ α in (0 : ℝ)..1, f_u (α : AddCircle (2 : ℝ))) := by
  have : IsProbabilityMeasure m.ν := m.hprob
  -- Summability of finite-support `fejerOp M hM f_uL2`
  set N : ℕ := Nat.floor (2 * M)
  have hs_Kf : Summable (fun k : ℤ => ‖fourierEquiv2 (fejerOp M hM f_uL2) k‖) := by
    refine summable_of_ne_finset_zero (s := Finset.Icc (-(N : ℤ)) (N : ℤ)) fun k hk => ?_
    rw [fourierEquiv2_fejerOp]
    simp only [Finset.mem_Icc, not_and_or, not_le] at hk
    have hfl : 2 * M < (N : ℝ) + 1 := Nat.lt_floor_add_one (2 * M)
    have hge : 2 * M ≤ |(k : ℝ)| := by
      rcases hk with h | h
      · have h1 : (N : ℝ) + 1 ≤ -(k : ℝ) := by exact_mod_cast (show (N : ℤ) + 1 ≤ -k by omega)
        rw [abs_of_neg (by linarith)]; linarith
      · have h1 : (N : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (show (N : ℤ) + 1 ≤ k by omega)
        rw [abs_of_pos (by linarith)]; linarith
    rw [fejerWeight_eq_zero_of_ge hM hge]; simp
  have hKf_cont : Continuous (fun t => (fourierEval (fejerOp M hM f_uL2) t).re) :=
    Complex.continuous_re.comp (continuous_fourierEval hs_Kf)
  have hKf_even : ∀ t, (fourierEval (fejerOp M hM f_uL2) (-t)).re = (fourierEval (fejerOp M hM f_uL2) t).re := by
    intro t
    rw [fourierEval_fejerOp_eq_finset hM, fourierEval_fejerOp_eq_finset hM, Complex.re_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have him : (fourierEquiv2 f_uL2 k).im = 0 := isRealL2_even_im_zero hfu_evenL2 hfu_realL2 k
    have hre1 : ((fejerWeight M k : ℂ) * fourierEquiv2 f_uL2 k * fourier (T := (2 : ℝ)) k (-t)).re =
        fejerWeight M k * (fourierEquiv2 f_uL2 k).re * (fourier (T := (2 : ℝ)) k (-t)).re := by
      rw [Complex.mul_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, him]; ring
    have hre2 : ((fejerWeight M k : ℂ) * fourierEquiv2 f_uL2 k * fourier (T := (2 : ℝ)) k t).re =
        fejerWeight M k * (fourierEquiv2 f_uL2 k).re * (fourier (T := (2 : ℝ)) k t).re := by
      rw [Complex.mul_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, him]; ring
    rw [hre1, hre2]
    congr 1
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective t
    rw [← QuotientAddGroup.mk_neg, fourier_coe_re, fourier_coe_re,
      show Real.pi * (k : ℝ) * (-x) = -(Real.pi * (k : ℝ) * x) by ring, Real.cos_neg]
  have hpsi_even : ∀ t, psiStarFun m M hM (-t) = psiStarFun m M hM t := by
    intro t
    unfold psiStarFun psiExFun etaFun
    congr 1; congr 1
    have hhs := eta_fourier_summable m hM
    have him := isRealL2_even_im_zero (eta_mem_evenSubspace m hM) (eta_isRealL2 m hM)
    have hst : ∀ u : AddCircle (2 : ℝ), Summable (fun k : ℤ => fourierEquiv2 (eta m M hM) k * fourier (T := (2 : ℝ)) k u) :=
      fun u => (hhs.congr fun k => by simp : Summable (fun k : ℤ => ‖fourierEquiv2 (eta m M hM) k * fourier (T := (2 : ℝ)) k u‖)).of_norm
    unfold fourierEval
    rw [← Complex.reCLM_apply, Complex.reCLM.map_tsum (hst (-t)),
      ← Complex.reCLM_apply, Complex.reCLM.map_tsum (hst t)]
    refine tsum_congr fun k => ?_
    change (fourierEquiv2 (eta m M hM) k * fourier (T := (2 : ℝ)) k (-t)).re =
      (fourierEquiv2 (eta m M hM) k * fourier (T := (2 : ℝ)) k t).re
    rw [Complex.mul_re, Complex.mul_re, him k, zero_mul, sub_zero, zero_mul, sub_zero]
    congr 1
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective t
    rw [← QuotientAddGroup.mk_neg, fourier_coe_re, fourier_coe_re,
      show Real.pi * (k : ℝ) * (-x) = -(Real.pi * (k : ℝ) * x) by ring, Real.cos_neg]
  have hconstOne_ae : (constOneL2 : AddCircle (2 : ℝ) → ℂ) =ᵐ[haar2] fun _ => (1 : ℂ) := by
    filter_upwards [coeFn_fourierLp (T := (2 : ℝ)) 2 0] with t ht
    change (fourierLp (T := (2 : ℝ)) 2 0 : AddCircle (2 : ℝ) → ℂ) t = 1
    rw [ht]; simp [fourier_apply]
  have hpsi_ae : (fun t => (psiStarFun m M hM t : ℂ)) =ᵐ[haar2]
      (psiStarL2 m M hM : AddCircle (2 : ℝ) → ℂ) := by
    unfold psiStarL2 psiStarFun psiExFun
    have hsm := Lp.coeFn_smul (c0Val m M hM : ℂ) (psiEx m M hM)
    have hadd := Lp.coeFn_add constOneL2 (eta m M hM)
    filter_upwards [hsm, hadd, hconstOne_ae, etaFun_ae_eq m hM] with t hts hta ht1 hte
    rw [hts, Pi.smul_apply, smul_eq_mul, psiEx_eq_one_add_eta m hM, hta, Pi.add_apply, ht1, ← hte]
    push_cast; rfl
  -- Split `blockPhaseDensity` into smooth `L_M f_u` part + atom `(1/2) v₁ K_{2M}^{ker}` part
  let smoothPart : AddCircle (2 : ℝ) → ℝ := fun t =>
    (1 - v1Circle m t) * f_u t + v1Circle m t * (fourierEval (fejerOp M hM f_uL2) t).re
  have hsm_cont : Continuous smoothPart :=
    ((continuous_const.sub (continuous_v1Circle m)).mul hfu_cont).add ((continuous_v1Circle m).mul hKf_cont)
  have hsm_even : ∀ t, smoothPart (-t) = smoothPart t := fun t => by
    dsimp only [smoothPart]; rw [v1Circle_even, hfu_even, hKf_even]
  have hsm_ae : (fun t => (smoothPart t : ℂ)) =ᵐ[haar2] (blockPhaseOp m M hM f_uL2 : AddCircle (2 : ℝ) → ℂ) := by
    have hKf_isReal : IsRealL2 (fejerOp M hM f_uL2) := fun k => by
      rw [fourierEquiv2_fejerOp, fourierEquiv2_fejerOp, map_mul, Complex.conj_ofReal,
        hfu_realL2 k, fejerWeight_neg]
    have hKf_real : ∀ t, (fourierEval (fejerOp M hM f_uL2) t).im = 0 :=
      fourierEval_im_zero_of_isRealL2 hKf_isReal hs_Kf
    have hmul1 := mulOpCircle2_coeFn (fun t => (v1Circle m t : ℂ)) m.v1 m.v1_pos.le
      (Complex.continuous_ofReal.comp (continuous_v1Circle m)).aestronglyMeasurable
      (fun t => by rw [Complex.norm_real, Real.norm_of_nonneg (v1Circle_nonneg m t)]; exact v1Circle_le_v1 m t)
      (f_uL2 - fejerOp M hM f_uL2)
    have hsub1 := Lp.coeFn_sub f_uL2 (mulV1Op m (f_uL2 - fejerOp M hM f_uL2))
    have hsub2 := Lp.coeFn_sub f_uL2 (fejerOp M hM f_uL2)
    filter_upwards [hsub1, hmul1, hsub2, hfu_ae, fourierEval_ae_eq hs_Kf] with t h1 h2 h3 h4 h5
    have hbp : (blockPhaseOp m M hM f_uL2 : AddCircle (2 : ℝ) → ℂ) t =
        (f_uL2 : AddCircle (2 : ℝ) → ℂ) t - (v1Circle m t : ℂ) *
          ((f_uL2 : AddCircle (2 : ℝ) → ℂ) t - (fejerOp M hM f_uL2 : AddCircle (2 : ℝ) → ℂ) t) := by
      unfold blockPhaseOp; simp only [sub_apply, one_apply_eq_self, comp_apply]
      rw [h1, Pi.sub_apply]
      dsimp only [mulV1Op]
      rw [h2, h3, Pi.sub_apply]
    rw [hbp, ← h4, ← h5]
    have hKf_eq : fourierEval (fejerOp M hM f_uL2) t = ((fourierEval (fejerOp M hM f_uL2) t).re : ℂ) := by
      apply Complex.ext; · rfl
      · simp [hKf_real t]
    rw [hKf_eq]; dsimp only [smoothPart]; push_cast; ring
  have hI_smooth : ∫ α in (0 : ℝ)..1, psiStarFun m M hM (α : AddCircle (2 : ℝ)) * smoothPart (α : AddCircle (2 : ℝ)) =
      c0Val m M hM * ∫ α in (0 : ℝ)..1, f_u (α : AddCircle (2 : ℝ)) := by
    rw [integral_I01_eq_haar2_of_even (h := fun t => psiStarFun m M hM t * smoothPart t)
        ((continuous_psiStarFun m hM).mul hsm_cont)
        (fun t => by rw [hpsi_even, hsm_even]),
      integral_I01_eq_haar2_of_even hfu_cont hfu_even]
    have hinner1 : (inner ℂ (psiStarL2 m M hM) (blockPhaseOp m M hM f_uL2)).re =
        ∫ t : AddCircle (2 : ℝ), psiStarFun m M hM t * smoothPart t ∂haar2 := by
      rw [L2.inner_def, ← Complex.reCLM_apply]
      have hae : (fun t => inner ℂ ((psiStarL2 m M hM : AddCircle (2 : ℝ) → ℂ) t)
            ((blockPhaseOp m M hM f_uL2 : AddCircle (2 : ℝ) → ℂ) t)) =ᵐ[haar2]
          fun t => ((psiStarFun m M hM t * smoothPart t : ℝ) : ℂ) := by
        filter_upwards [hpsi_ae, hsm_ae] with t ht1 ht2
        rw [← ht1, ← ht2, RCLike.inner_apply, Complex.conj_ofReal]; push_cast; ring
      rw [integral_congr_ae hae, ← Complex.reCLM.integral_comp_comm
        (φ := fun t => ((psiStarFun m M hM t * smoothPart t : ℝ) : ℂ))
        ((Complex.continuous_ofReal.comp ((continuous_psiStarFun m hM).mul hsm_cont)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))]
      rfl
    have hLstar : adjointLStar m M hM (psiStarL2 m M hM) = (c0Val m M hM : ℂ) • constOneL2 := by
      unfold psiStarL2; rw [map_smul, adjointLStar_psiEx m hM]
    have hinner2 : (inner ℂ (adjointLStar m M hM (psiStarL2 m M hM)) f_uL2).re =
        c0Val m M hM * ∫ t : AddCircle (2 : ℝ), f_u t ∂haar2 := by
      rw [hLstar, L2.inner_def, ← Complex.reCLM_apply]
      have hsm := Lp.coeFn_smul (c0Val m M hM : ℂ) constOneL2
      have hae : (fun t => inner ℂ ((((c0Val m M hM : ℂ) • constOneL2 : Circle2L2) : AddCircle (2 : ℝ) → ℂ) t)
            ((f_uL2 : AddCircle (2 : ℝ) → ℂ) t)) =ᵐ[haar2]
          fun t => ((c0Val m M hM * f_u t : ℝ) : ℂ) := by
        filter_upwards [hsm, hconstOne_ae, hfu_ae] with t hts ht1 htf
        rw [hts, Pi.smul_apply, smul_eq_mul, ht1, mul_one, ← htf, RCLike.inner_apply, Complex.conj_ofReal]
        push_cast; ring
      rw [integral_congr_ae hae, ← Complex.reCLM.integral_comp_comm
        (φ := fun t => ((c0Val m M hM * f_u t : ℝ) : ℂ))
        ((Complex.continuous_ofReal.comp (continuous_const.mul hfu_cont)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))]
      simpa using MeasureTheory.integral_const_mul (c0Val m M hM) f_u
    rw [← hinner1, ← inner_adjointLStar_eq_blockPhaseOp, hinner2]
  have hI_atom : ∫ α in (0 : ℝ)..1, psiStarFun m M hM (α : AddCircle (2 : ℝ)) *
        ((1 / 2 : ℝ) * v1Circle m (α : AddCircle (2 : ℝ)) * fejerKernelReal M (α : AddCircle (2 : ℝ))) =
      (1 / 2 : ℝ) * (c0Val m M hM - psiStarFun m M hM 0) := by
    have hcontA : Continuous (fun t : AddCircle (2 : ℝ) =>
        psiStarFun m M hM t * ((1 / 2 : ℝ) * v1Circle m t * fejerKernelReal M t)) :=
      (continuous_psiStarFun m hM).mul ((continuous_const.mul (continuous_v1Circle m)).mul (continuous_fejerKernelReal M))
    have hevenA : ∀ t, psiStarFun m M hM (-t) * ((1 / 2 : ℝ) * v1Circle m (-t) * fejerKernelReal M (-t)) =
        psiStarFun m M hM t * ((1 / 2 : ℝ) * v1Circle m t * fejerKernelReal M t) := fun t => by
      rw [hpsi_even, v1Circle_even, fejerKernelReal_even]
    rw [integral_I01_eq_haar2_of_even hcontA hevenA]
    have hrew : (fun t : AddCircle (2 : ℝ) => psiStarFun m M hM t * ((1 / 2 : ℝ) * v1Circle m t * fejerKernelReal M t)) =
        fun t => (1 / 2 : ℝ) * (fejerKernelReal M t * (v1Circle m t * psiStarFun m M hM t)) := by ext t; ring
    rw [hrew, MeasureTheory.integral_const_mul,
      integral_fejerKernelReal_mul_v1_eq m hM (continuous_psiStarFun m hM) hpsi_ae]
    congr 1
    -- `Re((K_{2M}(M_{v₁} ψ*))(0)) = c0Val - psiStarFun 0` because `ψ* = c₀ + (1 - K_{2M})(M_{v₁} ψ*)` and `(M_{v₁} ψ*)(0) = 0`!
    have hEq : fourierEval (fejerOp M hM (mulV1Op m (psiStarL2 m M hM))) 0 =
        ((c0Val m M hM - psiStarFun m M hM 0 : ℝ) : ℂ) := by
      have hT : mulV1Op m (psiStarL2 m M hM) - fejerOp M hM (mulV1Op m (psiStarL2 m M hM)) =
          (c0Val m M hM : ℂ) • eta m M hM := by
        unfold psiStarL2
        rw [map_smul, map_smul, ← smul_sub]
        congr 1
        have := eta_eq_adjointT_psiEx m hM
        rw [this]; unfold adjointT; simp
      have ⟨hf_sum, hf0⟩ := fourierEval_mulV1Op_eta_zero m hM
      have hmv_sum : Summable (fun k : ℤ => ‖fourierEquiv2 (mulV1Op m (psiStarL2 m M hM)) k‖) := by
        unfold psiStarL2; rw [psiEx_eq_one_add_eta m hM, smul_add, map_add, map_smul, map_smul]
        have hv1_sum : Summable (fun k : ℤ => ‖fourierEquiv2 (v1L2 m) k‖) := by
          have h0 : fourierEquiv2 (v1L2 m - fourierEquiv2 (v1L2 m) 0 • constOneL2) 0 = 0 := by
            rw [map_sub, map_smul, lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply,
              fourierEquiv2_constOneL2]
            simp
          have hs0 := (gagliardo_nirenberg_l1 ((v1L2_inH1 m).sub (InH1.constOneL2.smul _)) h0).1
          have hpt : Summable (fun k : ℤ => if k = (0 : ℤ) then ‖fourierEquiv2 (v1L2 m) 0‖ else 0) :=
            summable_of_ne_finset_zero (s := {0}) fun k hk => by simp at hk; simp [hk]
          refine (hs0.add hpt).of_nonneg_of_le (fun _ => norm_nonneg _) fun k => ?_
          by_cases hk : k = 0
          · subst hk; rw [h0]; simp
          · simp only [hk, ↓reduceIte, add_zero, map_sub, map_smul, lp.coeFn_sub, lp.coeFn_smul,
              Pi.sub_apply, Pi.smul_apply, fourierEquiv2_constOneL2, smul_zero, sub_zero, le_rfl]
        refine ((hv1_sum.mul_left ‖(c0Val m M hM : ℂ)‖).add (hf_sum.mul_left ‖(c0Val m M hM : ℂ)‖)).of_nonneg_of_le
          (fun _ => norm_nonneg _) fun k => ?_
        rw [map_add, map_smul, map_smul, lp.coeFn_add, lp.coeFn_smul, lp.coeFn_smul, Pi.add_apply,
          Pi.smul_apply, Pi.smul_apply]
        exact le_trans (norm_add_le _ _) (by rw [norm_smul, norm_smul]; exact le_rfl)
      have hmv_0 : fourierEval (mulV1Op m (psiStarL2 m M hM)) 0 = 0 := by
        have hcont1 := continuous_fourierEval hmv_sum
        have hcont2 : Continuous (fun t : AddCircle (2 : ℝ) => (v1Circle m t : ℂ) * (psiStarFun m M hM t : ℂ)) :=
          (Complex.continuous_ofReal.comp (continuous_v1Circle m)).mul
            (Complex.continuous_ofReal.comp (continuous_psiStarFun m hM))
        have hae : fourierEval (mulV1Op m (psiStarL2 m M hM)) =ᵐ[haar2]
            fun t => (v1Circle m t : ℂ) * (psiStarFun m M hM t : ℂ) := by
          have hm1 := mulOpCircle2_coeFn (fun t => (v1Circle m t : ℂ)) m.v1 m.v1_pos.le
            (Complex.continuous_ofReal.comp (continuous_v1Circle m)).aestronglyMeasurable
            (fun t => by rw [Complex.norm_real, Real.norm_of_nonneg (v1Circle_nonneg m t)]; exact v1Circle_le_v1 m t)
            (psiStarL2 m M hM)
          filter_upwards [fourierEval_ae_eq hmv_sum, hm1, hpsi_ae] with t h1 h2 h3
          rw [h1]
          dsimp only [mulV1Op]
          rw [h2, ← h3]
        have heq := (hcont1.ae_eq_iff_eq haar2 hcont2).mp hae
        rw [heq]
        have hv0 : v1Circle m 0 = 0 := by
          have h0 : ((0 : ℝ) : AddCircle (2 : ℝ)) = (0 : AddCircle (2 : ℝ)) := rfl
          rw [← h0, v1Circle_coe_eq m (by norm_num : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1)]
          exact blockPhaseVar_zero m.ν
        simp [hv0]
      have hKmv_sum : Summable (fun k : ℤ => ‖fourierEquiv2 (fejerOp M hM (mulV1Op m (psiStarL2 m M hM))) k‖) :=
        hmv_sum.of_nonneg_of_le (fun _ => norm_nonneg _) fun k => by
          rw [fourierEquiv2_fejerOp, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (fejerWeight_nonneg M k)]
          exact le_trans (mul_le_mul_of_nonneg_right (fejerWeight_le_one hM k) (norm_nonneg _)) (by rw [one_mul])
      have hfe_sub : fourierEval (mulV1Op m (psiStarL2 m M hM) - fejerOp M hM (mulV1Op m (psiStarL2 m M hM))) 0 =
          fourierEval (mulV1Op m (psiStarL2 m M hM)) 0 - fourierEval (fejerOp M hM (mulV1Op m (psiStarL2 m M hM))) 0 := by
        unfold fourierEval
        have hterm : ∀ k : ℤ,
            fourierEquiv2 (mulV1Op m (psiStarL2 m M hM) - fejerOp M hM (mulV1Op m (psiStarL2 m M hM))) k *
              fourier (T := (2 : ℝ)) k 0 =
            fourierEquiv2 (mulV1Op m (psiStarL2 m M hM)) k * fourier (T := (2 : ℝ)) k 0 -
            fourierEquiv2 (fejerOp M hM (mulV1Op m (psiStarL2 m M hM))) k * fourier (T := (2 : ℝ)) k 0 := fun k => by
          rw [map_sub, lp.coeFn_sub, Pi.sub_apply, sub_mul]
        simp_rw [hterm]
        have hs1_n : Summable (fun k : ℤ => ‖fourierEquiv2 (mulV1Op m (psiStarL2 m M hM)) k * fourier (T := (2 : ℝ)) k 0‖) :=
          hmv_sum.congr fun k => by simp
        have hs2_n : Summable (fun k : ℤ => ‖fourierEquiv2 (fejerOp M hM (mulV1Op m (psiStarL2 m M hM))) k * fourier (T := (2 : ℝ)) k 0‖) :=
          hKmv_sum.congr fun k => by simp
        exact hs1_n.of_norm.tsum_sub hs2_n.of_norm
      have hfe_eta : fourierEval ((c0Val m M hM : ℂ) • eta m M hM) 0 =
          ((psiStarFun m M hM 0 - c0Val m M hM : ℝ) : ℂ) := by
        unfold fourierEval
        have hterm : ∀ k : ℤ, fourierEquiv2 ((c0Val m M hM : ℂ) • eta m M hM) k * fourier (T := (2 : ℝ)) k 0 =
            (c0Val m M hM : ℂ) * (fourierEquiv2 (eta m M hM) k * fourier (T := (2 : ℝ)) k 0) := fun k => by
          rw [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]; ring
        simp_rw [hterm, tsum_mul_left]
        change (c0Val m M hM : ℂ) * fourierEval (eta m M hM) 0 = _
        rw [← etaFun_ofReal m hM 0]; unfold psiStarFun psiExFun; push_cast; ring
      rw [hT, hfe_eta, hmv_0, zero_sub] at hfe_sub
      have hneg := congr_arg Neg.neg hfe_sub
      simp only [neg_neg] at hneg
      rw [← hneg]; push_cast; ring
    rw [hEq, Complex.ofReal_re]
  -- Combine smooth + atom integrals
  have hsplit_int : ∫ α in (0 : ℝ)..1, psiStarFun m M hM (α : AddCircle (2 : ℝ)) *
        blockPhaseDensity m M hM f_u f_uL2 (α : AddCircle (2 : ℝ)) =
      (∫ α in (0 : ℝ)..1, psiStarFun m M hM (α : AddCircle (2 : ℝ)) * smoothPart (α : AddCircle (2 : ℝ))) +
      (∫ α in (0 : ℝ)..1, psiStarFun m M hM (α : AddCircle (2 : ℝ)) *
        ((1 / 2 : ℝ) * v1Circle m (α : AddCircle (2 : ℝ)) * fejerKernelReal M (α : AddCircle (2 : ℝ)))) := by
    have hfun : ∀ α : ℝ, psiStarFun m M hM (α : AddCircle (2 : ℝ)) *
          blockPhaseDensity m M hM f_u f_uL2 (α : AddCircle (2 : ℝ)) =
        psiStarFun m M hM (α : AddCircle (2 : ℝ)) * smoothPart (α : AddCircle (2 : ℝ)) +
        psiStarFun m M hM (α : AddCircle (2 : ℝ)) *
          ((1 / 2 : ℝ) * v1Circle m (α : AddCircle (2 : ℝ)) * fejerKernelReal M (α : AddCircle (2 : ℝ))) := fun α => by
      unfold blockPhaseDensity; dsimp only [smoothPart]; ring
    simp_rw [hfun]
    exact intervalIntegral.integral_add
      (((continuous_psiStarFun m hM).mul hsm_cont).comp QuotientAddGroup.continuous_mk |>.intervalIntegrable 0 1)
      ((((continuous_psiStarFun m hM).mul ((continuous_const.mul (continuous_v1Circle m)).mul
        (continuous_fejerKernelReal M))).comp QuotientAddGroup.continuous_mk).intervalIntegrable 0 1)
  rw [hsplit_int, hI_smooth, hI_atom]; ring

/-- **Master `L¹` Duality Inequality for `psiStarFun`:**
for any nonnegative even continuous `f_u` with total mass `1/2 + ∫_0^1 f_u ≥ 1`,
`c₀ - ⟨ψ*, F_CUE⟩ ≤ ∫_0^1 |F_y(α) - α| dα`. -/
theorem l1_lower_psiStar (m : UncorrelatedBlockPhaseModel) {M : ℝ} (hM : 0 < M)
    {f_u : AddCircle (2 : ℝ) → ℝ} {f_uL2 : Circle2L2}
    (hfu_cont : Continuous f_u) (hfu_even : ∀ t, f_u (-t) = f_u t)
    (hfu_evenL2 : f_uL2 ∈ EvenSubspace) (hfu_realL2 : IsRealL2 f_uL2)
    (hfu_ae : (fun t => (f_u t : ℂ)) =ᵐ[haar2] (f_uL2 : AddCircle (2 : ℝ) → ℂ))
    (hfu_mass : 1 ≤ (1 / 2 : ℝ) + ∫ α in (0 : ℝ)..1, f_u (α : AddCircle (2 : ℝ))) :
    c0Val m M hM - cuePairing (psiStarFun m M hM) ≤
      ∫ α in (0 : ℝ)..1, |blockPhaseDensity m M hM f_u f_uL2 (α : AddCircle (2 : ℝ)) - α| := by
  have hadj := exact_adjoint_pairing_psiStar m hM hfu_cont hfu_even hfu_evenL2 hfu_realL2 hfu_ae
  have hge : c0Val m M hM ≤
      (1 / 2 : ℝ) * psiStarFun m M hM 0 +
      ∫ α in (0 : ℝ)..1, psiStarFun m M hM (α : AddCircle (2 : ℝ)) *
        blockPhaseDensity m M hM f_u f_uL2 (α : AddCircle (2 : ℝ)) := by
    rw [hadj]
    have h1 := mul_le_mul_of_nonneg_left hfu_mass (c0Val_pos m hM).le
    linarith
  have hcont_Fy : Continuous (blockPhaseDensity m M hM f_u f_uL2) := by
    set N : ℕ := Nat.floor (2 * M)
    have hs_Kf : Summable (fun k : ℤ => ‖fourierEquiv2 (fejerOp M hM f_uL2) k‖) := by
      refine summable_of_ne_finset_zero (s := Finset.Icc (-(N : ℤ)) (N : ℤ)) fun k hk => ?_
      rw [fourierEquiv2_fejerOp]; simp only [Finset.mem_Icc, not_and_or, not_le] at hk
      have hfl : 2 * M < (N : ℝ) + 1 := Nat.lt_floor_add_one (2 * M)
      have hge' : 2 * M ≤ |(k : ℝ)| := by
        rcases hk with h | h
        · have h1 : (N : ℝ) + 1 ≤ -(k : ℝ) := by exact_mod_cast (show (N : ℤ) + 1 ≤ -k by omega)
          rw [abs_of_neg (by linarith)]; linarith
        · have h1 : (N : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (show (N : ℤ) + 1 ≤ k by omega)
          rw [abs_of_pos (by linarith)]; linarith
      rw [fejerWeight_eq_zero_of_ge hM hge']; simp
    unfold blockPhaseDensity
    exact ((continuous_const.sub (continuous_v1Circle m)).mul hfu_cont).add
      ((continuous_v1Circle m).mul ((Complex.continuous_re.comp (continuous_fourierEval hs_Kf)).add
        (continuous_const.mul (continuous_fejerKernelReal M))))
  have hsub_int : ∫ α in (0 : ℝ)..1, psiStarFun m M hM (α : AddCircle (2 : ℝ)) *
        (blockPhaseDensity m M hM f_u f_uL2 (α : AddCircle (2 : ℝ)) - α) =
      (∫ α in (0 : ℝ)..1, psiStarFun m M hM (α : AddCircle (2 : ℝ)) *
        blockPhaseDensity m M hM f_u f_uL2 (α : AddCircle (2 : ℝ))) -
      (∫ α in (0 : ℝ)..1, α * psiStarFun m M hM (α : AddCircle (2 : ℝ))) := by
    simp_rw [mul_sub]
    rw [intervalIntegral.integral_sub
      (f := fun α : ℝ => psiStarFun m M hM (α : AddCircle (2 : ℝ)) *
        blockPhaseDensity m M hM f_u f_uL2 (α : AddCircle (2 : ℝ)))
      (g := fun α : ℝ => psiStarFun m M hM (α : AddCircle (2 : ℝ)) * α)
      (((continuous_psiStarFun m hM).mul hcont_Fy).comp QuotientAddGroup.continuous_mk |>.intervalIntegrable 0 1)
      (((continuous_psiStarFun m hM).comp QuotientAddGroup.continuous_mk |>.mul continuous_id).intervalIntegrable 0 1)]
    congr 1; refine intervalIntegral.integral_congr fun α _ => mul_comm _ _
  have hmono : ∫ α in (0 : ℝ)..1, psiStarFun m M hM (α : AddCircle (2 : ℝ)) *
        (blockPhaseDensity m M hM f_u f_uL2 (α : AddCircle (2 : ℝ)) - α) ≤
      ∫ α in (0 : ℝ)..1, |blockPhaseDensity m M hM f_u f_uL2 (α : AddCircle (2 : ℝ)) - α| := by
    refine intervalIntegral.integral_mono_on zero_le_one
      ((((continuous_psiStarFun m hM).comp QuotientAddGroup.continuous_mk).mul
        ((hcont_Fy.comp QuotientAddGroup.continuous_mk).sub continuous_id)).intervalIntegrable 0 1)
      ((continuous_abs.comp ((hcont_Fy.comp QuotientAddGroup.continuous_mk).sub continuous_id)).intervalIntegrable 0 1)
      fun α _ => ?_
    calc psiStarFun m M hM (α : AddCircle (2 : ℝ)) *
          (blockPhaseDensity m M hM f_u f_uL2 (α : AddCircle (2 : ℝ)) - α)
        ≤ |psiStarFun m M hM (α : AddCircle (2 : ℝ)) *
            (blockPhaseDensity m M hM f_u f_uL2 (α : AddCircle (2 : ℝ)) - α)| := le_abs_self _
      _ = |psiStarFun m M hM (α : AddCircle (2 : ℝ))| *
            |blockPhaseDensity m M hM f_u f_uL2 (α : AddCircle (2 : ℝ)) - α| := abs_mul _ _
      _ ≤ 1 * |blockPhaseDensity m M hM f_u f_uL2 (α : AddCircle (2 : ℝ)) - α| :=
            mul_le_mul_of_nonneg_right (abs_psiStarFun_le_one m hM _) (abs_nonneg _)
      _ = _ := one_mul _
  unfold cuePairing; linarith

/-! ## 3. Full Pure-Mathlib Adjoint-Conservation Lower Bounds -/

/-- **Unconditional Large-`M` Adjoint-Conservation Lower Bound** (`0` external-hypothesis hypotheses):
for EVERY `UncorrelatedBlockPhaseModel`, EVERY `BlockPhaseFormFactor m F_Y`, and ALL `M ≥ M0_margin m.v_max`:
`(1 / 750) * m.v1 / M ≤ ∫_0^1 |F_Y M T₀ α - α| dα`. -/
theorem adjoint_l1_lower_above_M0 {m : UncorrelatedBlockPhaseModel} {F_Y : ℝ → ℝ → ℝ → ℝ}
    (hF : BlockPhaseFormFactor m F_Y) {M : ℝ} (hM : M0_margin m.v_max ≤ M) (T₀ : ℝ) :
    (1 / 750 : ℝ) * m.v1 / M ≤ ∫ α in (0 : ℝ)..1, |F_Y M T₀ α - α| := by
  have hM1 : 1 ≤ M := le_trans (one_le_M0_margin m.hv_max_lt_one) hM
  have hM_pos : 0 < M := by linarith
  have hcongr : ∫ α in (0 : ℝ)..1, |F_Y M T₀ α - α| =
      ∫ α in (0 : ℝ)..1, |blockPhaseDensity m M hM_pos (hF.f_u M T₀) (hF.f_uL2 M T₀) (α : AddCircle (2 : ℝ)) - α| :=
    intervalIntegral.integral_congr fun α hα => by
      rw [Set.uIcc_of_le zero_le_one] at hα; rw [hF.hFY_eq M T₀ hM1 α hα]
  rw [hcongr]
  exact le_trans (c0Val_sub_cuePairing_psiStarFun_ge m hM)
    (l1_lower_psiStar m hM_pos (hF.hcont M T₀ hM1) (hF.heven M T₀ hM1)
      (hF.hevenL2 M T₀ hM1) (hF.hrealL2 M T₀ hM1) (hF.hae M T₀ hM1) (hF.hmass M T₀ hM1))

/-- **Unconditional All-`M ≥ 1` Adjoint-Conservation Lower Bound (Small-`v_max` Regime):**
whenever `20 m.v_max / (1 - m.v_max)² ≤ 1 / 500`, `(1 / 750) * m.v1 / M ≤ ∫_0^1 |F_Y M T₀ α - α| dα`
for EVERY `M ≥ 1` and every `T₀ : ℝ`! -/
theorem adjoint_l1_lower_allM_small_vmax {m : UncorrelatedBlockPhaseModel} {F_Y : ℝ → ℝ → ℝ → ℝ}
    (hsmall : 20 * m.v_max / (1 - m.v_max) ^ 2 ≤ 1 / 500)
    (hF : BlockPhaseFormFactor m F_Y) {M : ℝ} (hM : 1 ≤ M) (T₀ : ℝ) :
    (1 / 750 : ℝ) * m.v1 / M ≤ ∫ α in (0 : ℝ)..1, |F_Y M T₀ α - α| := by
  have hM_pos : 0 < M := by linarith
  have hcongr : ∫ α in (0 : ℝ)..1, |F_Y M T₀ α - α| =
      ∫ α in (0 : ℝ)..1, |blockPhaseDensity m M hM_pos (hF.f_u M T₀) (hF.f_uL2 M T₀) (α : AddCircle (2 : ℝ)) - α| :=
    intervalIntegral.integral_congr fun α hα => by
      rw [Set.uIcc_of_le zero_le_one] at hα; rw [hF.hFY_eq M T₀ hM α hα]
  rw [hcongr]
  exact le_trans (c0Val_sub_cuePairing_psiStarFun_ge_allM_of_small_vmax m hsmall hM)
    (l1_lower_psiStar m hM_pos (hF.hcont M T₀ hM) (hF.heven M T₀ hM)
      (hF.hevenL2 M T₀ hM) (hF.hrealL2 M T₀ hM) (hF.hae M T₀ hM) (hF.hmass M T₀ hM))

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: `regularized-dual` `Sym4` (`v_max = 1`) dual witness has `1/2 ≤ ψ_1(0) ≤ 1` and
positive margin `≥ 1 / 100` already at `M = 1`, and `inner_adjointLStar_eq_blockPhaseOp` holds. -/
example (m : UncorrelatedBlockPhaseModel) :
    ((1 / 2 : ℝ) ≤ sym4_psiM 1 0 ∧ sym4_psiM 1 0 ≤ 1) ∧
    (1 / 100 : ℝ) / 1 ≤ (1 - 1 / (4 * 1) - 1 / (16 * 1 ^ 2)) - cuePairing (sym4_psiM 1) ∧
    inner ℂ (adjointLStar m 2 (by norm_num) constOneL2) constOneL2 =
      inner ℂ constOneL2 (blockPhaseOp m 2 (by norm_num) constOneL2) :=
  ⟨sym4_psiM_mem_Icc le_rfl 0, sym4_margin_allM le_rfl,
   inner_adjointLStar_eq_blockPhaseOp m (by norm_num) constOneL2 constOneL2⟩

end HardGapBarrier1.AdjointConservation
