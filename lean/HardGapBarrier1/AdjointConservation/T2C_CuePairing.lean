/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import HardGapBarrier1.AdjointConservation.T2C_UniformH1
import HardGapBarrier1.AdjointConservation.T2C_ACUEConstants

/-!
# Barrier 1 Section — Universal Convex-Decomposition Main Term (`T2C_UniversalMainTerm`)

100% Mathlib-only proof of the universal Fejér-CUE pair lower bound (`standalone formalization`):
for EVERY `UncorrelatedBlockPhaseModel` `m` (`supp(ν) ⊆ [-1/4, 1/4]`) and EVERY real `M ≥ 1`,
`-cuePairing ((I - K_{2M}) v₁) ≥ (cUnivACUE / M) * m.v1`, where `cUnivACUE > 1 / 250`.
Proved by exact odd/even mode pairing (`o = 2j + 1`, `e = 2j + 2`) on the convex kernel
`g_δ(α) = sin²(π δ α)` (`δ ∈ [0, 1/2]`): every pair `j ≥ 1` is nonnegative, and `j = 0`
alone yields `(cUnivACUE / M) * sin²(π δ)`.
-/

set_option autoImplicit false

open scoped BigOperators ENNReal
open Complex MeasureTheory Set AddCircle ContinuousLinearMap Filter Topology intervalIntegral
open Foundations.LibOp

namespace HardGapBarrier1.AdjointConservation

noncomputable section

/-! ## 1. CUE Pairing Functional & Fourier Expansion -/

/-- Exact pairing `⟨f, F_CUE⟩ = (1/2) f(0) + ∫_0^1 α f(α) dα` on even `2`-periodic functions. -/
def cuePairing (f : AddCircle (2 : ℝ) → ℝ) : ℝ :=
  (1 / 2 : ℝ) * f 0 + ∫ α in (0 : ℝ)..1, α * f (α : AddCircle (2 : ℝ))

/-- Exact CUE pairing weight of `cos(π n α)` for `n ≥ 1`. -/
def cueModeWeight (n : ℕ) : ℝ :=
  if Even n then (1 / 2 : ℝ) else (1 / 2 : ℝ) - 2 / (Real.pi ^ 2 * (n : ℝ) ^ 2)

lemma cuePairing_const_one : cuePairing (fun _ => (1 : ℝ)) = 1 := by
  unfold cuePairing
  simp only [mul_one, integral_id]
  norm_num

lemma cuePairing_add {f g : AddCircle (2 : ℝ) → ℝ} (hf : Continuous f) (hg : Continuous g) :
    cuePairing (fun t => f t + g t) = cuePairing f + cuePairing g := by
  unfold cuePairing
  have hf' : IntervalIntegrable (fun α : ℝ => α * f (α : AddCircle (2 : ℝ))) volume 0 1 :=
    (continuous_id.mul (hf.comp (QuotientAddGroup.continuous_mk))).intervalIntegrable 0 1
  have hg' : IntervalIntegrable (fun α : ℝ => α * g (α : AddCircle (2 : ℝ))) volume 0 1 :=
    (continuous_id.mul (hg.comp (QuotientAddGroup.continuous_mk))).intervalIntegrable 0 1
  have h1 : ∫ α in (0 : ℝ)..1, α * (f (α : AddCircle (2 : ℝ)) + g (α : AddCircle (2 : ℝ))) =
      (∫ α in (0 : ℝ)..1, α * f (α : AddCircle (2 : ℝ))) +
      (∫ α in (0 : ℝ)..1, α * g (α : AddCircle (2 : ℝ))) := by
    simp_rw [mul_add]; exact integral_add hf' hg'
  linarith

lemma cuePairing_sub {f g : AddCircle (2 : ℝ) → ℝ} (hf : Continuous f) (hg : Continuous g) :
    cuePairing (fun t => f t - g t) = cuePairing f - cuePairing g := by
  unfold cuePairing
  have hf' : IntervalIntegrable (fun α : ℝ => α * f (α : AddCircle (2 : ℝ))) volume 0 1 :=
    (continuous_id.mul (hf.comp (QuotientAddGroup.continuous_mk))).intervalIntegrable 0 1
  have hg' : IntervalIntegrable (fun α : ℝ => α * g (α : AddCircle (2 : ℝ))) volume 0 1 :=
    (continuous_id.mul (hg.comp (QuotientAddGroup.continuous_mk))).intervalIntegrable 0 1
  have h1 : ∫ α in (0 : ℝ)..1, α * (f (α : AddCircle (2 : ℝ)) - g (α : AddCircle (2 : ℝ))) =
      (∫ α in (0 : ℝ)..1, α * f (α : AddCircle (2 : ℝ))) -
      (∫ α in (0 : ℝ)..1, α * g (α : AddCircle (2 : ℝ))) := by
    simp_rw [mul_sub]; exact integral_sub hf' hg'
  linarith

lemma cuePairing_smul (c : ℝ) (f : AddCircle (2 : ℝ) → ℝ) :
    cuePairing (fun t => c * f t) = c * cuePairing f := by
  unfold cuePairing
  have h1 : ∫ α in (0 : ℝ)..1, α * (c * f (α : AddCircle (2 : ℝ))) =
      c * ∫ α in (0 : ℝ)..1, α * f (α : AddCircle (2 : ℝ)) := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1; ext α; ring
  rw [h1]; ring

lemma fourier_coe_re (k : ℤ) (α : ℝ) :
    (fourier (T := (2 : ℝ)) k (α : AddCircle (2 : ℝ))).re = Real.cos (Real.pi * (k : ℝ) * α) := by
  have hf : fourier (T := (2 : ℝ)) k (α : AddCircle (2 : ℝ)) =
      Complex.exp (((Real.pi * (k : ℝ) * α : ℝ) : ℂ) * Complex.I) := by
    rw [fourier_coe_apply]; congr 1; push_cast; ring
  rw [hf, Complex.exp_mul_I, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, Complex.cos_ofReal_re, Complex.sin_ofReal_im]
  ring

lemma integral_mul_cos_pi_nat {n : ℕ} (hn : 0 < n) :
    ∫ α in (0 : ℝ)..1, α * Real.cos (Real.pi * (n : ℝ) * α) =
      (Real.cos (Real.pi * (n : ℝ)) - 1) / (Real.pi * (n : ℝ)) ^ 2 := by
  set c : ℝ := Real.pi * (n : ℝ)
  have hc : c ≠ 0 := mul_ne_zero Real.pi_pos.ne' (Nat.cast_ne_zero.mpr hn.ne')
  let F : ℝ → ℝ := fun α => α * Real.sin (c * α) / c + Real.cos (c * α) / c ^ 2
  have hd : ∀ α ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (α * Real.cos (c * α)) α := by
    intro α _
    have hca : HasDerivAt (fun x => c * x) c α := by simpa using (hasDerivAt_id α).const_mul c
    have hd1 : HasDerivAt (fun x => x * Real.sin (c * x) / c)
        ((1 * Real.sin (c * α) + α * (Real.cos (c * α) * c)) / c) α :=
      ((hasDerivAt_id α).mul (hca.sin)).div_const c
    have hd2 : HasDerivAt (fun x => Real.cos (c * x) / c ^ 2)
        (-(Real.sin (c * α) * c) / c ^ 2) α := by
      simpa [neg_mul] using (hca.cos).div_const (c ^ 2)
    have hsum := hd1.add hd2
    have hval : (1 * Real.sin (c * α) + α * (Real.cos (c * α) * c)) / c +
        -(Real.sin (c * α) * c) / c ^ 2 = α * Real.cos (c * α) := by
      field_simp [hc]; ring
    rwa [hval] at hsum
  have hcont : Continuous (fun α : ℝ => α * Real.cos (c * α)) :=
    continuous_id.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  rw [integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable 0 1)]
  dsimp only [F]
  have hsin : Real.sin (c * 1) = 0 := by
    rw [mul_one]; simpa [mul_comm] using Real.sin_nat_mul_pi n
  rw [hsin, mul_zero, zero_div, zero_add, mul_one, mul_zero, Real.sin_zero, mul_zero, zero_div,
    zero_add, Real.cos_zero]
  ring

lemma cuePairing_fourier_nat {n : ℕ} (hn : 0 < n) :
    cuePairing (fun t => (fourier (T := (2 : ℝ)) (n : ℤ) t).re) = cueModeWeight n := by
  unfold cuePairing cueModeWeight; dsimp only
  have h0 : (fourier (T := (2 : ℝ)) (n : ℤ) (0 : AddCircle (2 : ℝ))).re = 1 := by
    simp [fourier_apply]
  rw [h0, mul_one]
  simp_rw [fourier_coe_re, Int.cast_natCast]
  rw [integral_mul_cos_pi_nat hn]
  have hcos : Real.cos (Real.pi * (n : ℝ)) = (-1 : ℝ) ^ n := by
    simpa [mul_comm] using Real.cos_nat_mul_pi n
  rw [hcos, mul_pow]
  by_cases he : Even n
  · simp only [he, ↓reduceIte, he.neg_one_pow]; ring
  · simp only [he, ↓reduceIte, (Nat.not_even_iff_odd.mp he).neg_one_pow]; ring

private lemma integral_mul_fourierEval_re_eq_tsum {fL2 : Circle2L2}
    (him : ∀ k : ℤ, (fourierEquiv2 fL2 k).im = 0)
    (hs : Summable (fun k : ℤ => ‖fourierEquiv2 fL2 k‖)) :
    ∫ α in (0 : ℝ)..1, α * (fourierEval fL2 (α : AddCircle (2 : ℝ))).re =
      ∑' k : ℤ, (fourierEquiv2 fL2 k).re *
        ∫ α in (0 : ℝ)..1, α * (fourier (T := (2 : ℝ)) k (α : AddCircle (2 : ℝ))).re := by
  have hs_term : ∀ t : AddCircle (2 : ℝ),
      Summable (fun k : ℤ => fourierEquiv2 fL2 k * fourier (T := (2 : ℝ)) k t) := fun t =>
    (hs.of_nonneg_of_le (fun _ => norm_nonneg _) fun k => by
      rw [norm_mul, show ‖fourier (T := (2 : ℝ)) k t‖ = 1 by rw [fourier_apply]; exact Circle.norm_coe _,
        mul_one]).of_norm
  have hre_eval : ∀ t : AddCircle (2 : ℝ),
      (fourierEval fL2 t).re = ∑' k : ℤ, (fourierEquiv2 fL2 k).re * (fourier (T := (2 : ℝ)) k t).re := by
    intro t; unfold fourierEval
    rw [← Complex.reCLM_apply, Complex.reCLM.map_tsum (hs_term t)]
    congr 1; ext k
    change (fourierEquiv2 fL2 k * fourier (T := (2 : ℝ)) k t).re = _
    rw [Complex.mul_re, him k, zero_mul, sub_zero]
  rw [intervalIntegral.integral_of_le zero_le_one]
  let g : ℤ → ℝ → ℝ := fun k α =>
    α * ((fourierEquiv2 fL2 k).re * (fourier (T := (2 : ℝ)) k (α : AddCircle (2 : ℝ))).re)
  have hfun : (fun α : ℝ => α * (fourierEval fL2 (α : AddCircle (2 : ℝ))).re) =
      fun α : ℝ => ∑' k : ℤ, g k α := by
    ext α; dsimp only [g]; rw [hre_eval, ← tsum_mul_left]
  rw [hfun]
  have hcont_g : ∀ k : ℤ, Continuous (g k) := fun k =>
    continuous_id.mul (continuous_const.mul
      (Complex.continuous_re.comp ((map_continuous (fourier k)).comp QuotientAddGroup.continuous_mk)))
  have hm : ∀ k : ℤ, AEStronglyMeasurable (g k) (volume.restrict (Set.Ioc 0 1)) := fun k =>
    (hcont_g k).aestronglyMeasurable
  have hne : ∑' k : ℤ, ∫⁻ α : ℝ, ‖g k α‖ₑ ∂(volume.restrict (Set.Ioc 0 1)) ≠ ⊤ := by
    have hle : ∀ k : ℤ, ∫⁻ α : ℝ, ‖g k α‖ₑ ∂(volume.restrict (Set.Ioc 0 1)) ≤
        ENNReal.ofReal ‖fourierEquiv2 fL2 k‖ := by
      intro k
      calc
        _ ≤ ∫⁻ _α : ℝ, ENNReal.ofReal ‖fourierEquiv2 fL2 k‖ ∂(volume.restrict (Set.Ioc 0 1)) := by
            refine setLIntegral_mono_ae aemeasurable_const (Eventually.of_forall fun α hα => ?_)
            dsimp only [g]
            rw [← ofReal_norm, Real.norm_eq_abs, abs_mul, abs_mul]
            refine ENNReal.ofReal_le_ofReal ?_
            have hα1 : |α| ≤ 1 := abs_le.mpr ⟨by linarith [hα.1], hα.2⟩
            have hre1 : |(fourierEquiv2 fL2 k).re| ≤ ‖fourierEquiv2 fL2 k‖ := Complex.abs_re_le_norm _
            have hf1 : |(fourier (T := (2 : ℝ)) k (α : AddCircle (2 : ℝ))).re| ≤ 1 := by
              rw [fourier_coe_re]; exact Real.abs_cos_le_one _
            have hp : |(fourierEquiv2 fL2 k).re| * |(fourier (T := (2 : ℝ)) k (α : AddCircle (2 : ℝ))).re| ≤
                ‖fourierEquiv2 fL2 k‖ :=
              le_trans (mul_le_mul hre1 hf1 (abs_nonneg _) (norm_nonneg _)) (by rw [mul_one])
            exact le_trans (mul_le_mul hα1 hp (by positivity) zero_le_one) (by rw [one_mul])
        _ = ENNReal.ofReal ‖fourierEquiv2 fL2 k‖ := by
            rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc]; simp
    have hts := tsum_le_tsum hle
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) hs] at hts
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hts
  rw [MeasureTheory.integral_tsum hm hne]
  congr 1; ext k
  dsimp only [g]
  rw [← intervalIntegral.integral_of_le zero_le_one, ← intervalIntegral.integral_const_mul]
  congr 1; ext α; ring

private lemma cuePairing_fourier_neg_nat (n : ℕ) :
    cuePairing (fun t => (fourier (T := (2 : ℝ)) (-((n : ℤ) + 1)) t).re) = cueModeWeight (n + 1) := by
  rw [← cuePairing_fourier_nat (Nat.succ_pos n)]
  unfold cuePairing; dsimp only
  refine congrArg₂ (· + ·) ?_ ?_
  · simp [fourier_apply]
  · refine intervalIntegral.integral_congr fun α _ => ?_
    rw [fourier_coe_re, fourier_coe_re]
    have : Real.pi * ((-((n : ℤ) + 1) : ℤ) : ℝ) * α = -(Real.pi * (((n + 1 : ℕ) : ℤ) : ℝ) * α) := by
      push_cast; ring
    rw [this, Real.cos_neg]

private lemma abs_integral_mul_fourier_re_le_one (k : ℤ) :
    |∫ α in (0 : ℝ)..1, α * (fourier (T := (2 : ℝ)) k (α : AddCircle (2 : ℝ))).re| ≤ 1 := by
  calc
    _ ≤ ∫ α in (0 : ℝ)..1, |α * (fourier (T := (2 : ℝ)) k (α : AddCircle (2 : ℝ))).re| :=
          intervalIntegral.abs_integral_le_integral_abs zero_le_one
    _ ≤ ∫ _α in (0 : ℝ)..1, (1 : ℝ) := by
          refine intervalIntegral.integral_mono_on zero_le_one
            ((continuous_abs.comp (continuous_id.mul (Complex.continuous_re.comp
              ((map_continuous (fourier k)).comp QuotientAddGroup.continuous_mk)))).intervalIntegrable 0 1)
            intervalIntegrable_const fun α hα => ?_
          rw [abs_mul, fourier_coe_re, abs_of_nonneg hα.1]
          exact le_trans (mul_le_mul hα.2 (Real.abs_cos_le_one _) (abs_nonneg _) zero_le_one) (by rw [one_mul])
    _ = 1 := by simp

private lemma tsum_int_split_even {c : ℤ → ℝ} (hc : Summable c)
    (he : ∀ n : ℕ, c (-((n : ℤ) + 1)) = c ((n + 1 : ℕ) : ℤ)) :
    ∑' k : ℤ, c k = c 0 + ∑' n : ℕ, 2 * c ((n + 1 : ℕ) : ℤ) := by
  have hnat : Summable (fun n : ℕ => c (n : ℤ)) := hc.comp_injective Int.ofNat_injective
  have hneg : Summable (fun n : ℕ => c (-((n : ℤ) + 1))) := hc.comp_injective fun a b h => by omega
  have hpos : Summable (fun n : ℕ => c ((n + 1 : ℕ) : ℤ)) := (summable_nat_add_iff 1).mpr hnat
  rw [tsum_of_nat_of_neg_add_one hnat hneg, hnat.tsum_eq_zero_add, Nat.cast_zero, add_assoc]
  refine congr_arg (c 0 + ·) ?_
  rw [tsum_congr he, ← hpos.tsum_add hpos]
  exact tsum_congr fun n => by ring

/-- Exact Fourier expansion of `cuePairing` for an even, real `fL2` with `ℓ¹`-summable modes. -/
theorem cuePairing_fourierEval_eq {fL2 : Circle2L2} (he : fL2 ∈ EvenSubspace) (hr : IsRealL2 fL2)
    (hs : Summable (fun k : ℤ => ‖fourierEquiv2 fL2 k‖)) :
    cuePairing (fun t => (fourierEval fL2 t).re) =
      (fourierEquiv2 fL2 0).re +
      ∑' n : ℕ, 2 * (fourierEquiv2 fL2 ((n + 1 : ℕ) : ℤ)).re * cueModeWeight (n + 1) := by
  have him : ∀ k : ℤ, (fourierEquiv2 fL2 k).im = 0 := isRealL2_even_im_zero he hr
  have hs_term : Summable (fun k : ℤ => fourierEquiv2 fL2 k * fourier (T := (2 : ℝ)) k 0) :=
    (hs.of_nonneg_of_le (fun _ => norm_nonneg _) fun k => by
      rw [norm_mul, show ‖fourier (T := (2 : ℝ)) k 0‖ = 1 by rw [fourier_apply]; exact Circle.norm_coe _,
        mul_one]).of_norm
  have hre0 : (fourierEval fL2 0).re = ∑' k : ℤ, (fourierEquiv2 fL2 k).re * (fourier (T := (2 : ℝ)) k 0).re := by
    unfold fourierEval
    rw [← Complex.reCLM_apply, Complex.reCLM.map_tsum hs_term]
    congr 1; ext k
    change (fourierEquiv2 fL2 k * fourier (T := (2 : ℝ)) k 0).re = _
    rw [Complex.mul_re, him k, zero_mul, sub_zero]
  have hswap := integral_mul_fourierEval_re_eq_tsum him hs
  unfold cuePairing; dsimp only
  rw [hre0, hswap, ← tsum_mul_left]
  have hs1 : Summable (fun k : ℤ => (1 / 2 : ℝ) * ((fourierEquiv2 fL2 k).re * (fourier (T := (2 : ℝ)) k 0).re)) :=
    (hs.mul_left (1 / 2 : ℝ)).of_norm_bounded fun k => by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
        show (fourier (T := (2 : ℝ)) k (0 : AddCircle (2 : ℝ))).re = 1 by simp [fourier_apply], abs_one, mul_one]
      exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by norm_num)
  have hs2 : Summable (fun k : ℤ => (fourierEquiv2 fL2 k).re *
      ∫ α in (0 : ℝ)..1, α * (fourier (T := (2 : ℝ)) k (α : AddCircle (2 : ℝ))).re) :=
    hs.of_norm_bounded fun k => by
      rw [Real.norm_eq_abs, abs_mul]
      exact le_trans (mul_le_mul (Complex.abs_re_le_norm _) (abs_integral_mul_fourier_re_le_one k)
        (abs_nonneg _) (norm_nonneg _)) (by rw [mul_one])
  rw [← hs1.tsum_add hs2]
  let c : ℤ → ℝ := fun k => (fourierEquiv2 fL2 k).re * cuePairing (fun t => (fourier (T := (2 : ℝ)) k t).re)
  have hterm : ∀ k : ℤ,
      (1 / 2 : ℝ) * ((fourierEquiv2 fL2 k).re * (fourier (T := (2 : ℝ)) k 0).re) +
      (fourierEquiv2 fL2 k).re * ∫ α in (0 : ℝ)..1, α * (fourier (T := (2 : ℝ)) k (α : AddCircle (2 : ℝ))).re =
      c k := fun k => by dsimp only [c, cuePairing]; ring
  rw [tsum_congr hterm]
  have hc_sum : Summable c := (hs1.add hs2).congr hterm
  have hc_even : ∀ n : ℕ, c (-((n : ℤ) + 1)) = c ((n + 1 : ℕ) : ℤ) := fun n => by
    dsimp only [c]
    have hev : fourierEquiv2 fL2 (-((n : ℤ) + 1)) = fourierEquiv2 fL2 ((n + 1 : ℕ) : ℤ) := by
      simpa [Nat.cast_add, Nat.cast_one] using he ((n + 1 : ℕ) : ℤ)
    rw [hev, cuePairing_fourier_neg_nat n, cuePairing_fourier_nat (Nat.succ_pos n)]
  rw [tsum_int_split_even hc_sum hc_even]
  refine congrArg₂ (· + ·) ?_ (tsum_congr fun n => ?_)
  · dsimp only [c]
    rw [show (fun t => (fourier (T := (2 : ℝ)) (0 : ℤ) t).re) = fun _ => (1 : ℝ) by ext t; simp [fourier_apply],
      cuePairing_const_one, mul_one]
  · dsimp only [c]
    rw [cuePairing_fourier_nat (Nat.succ_pos n), mul_assoc]

/-! ## 2. Cosine Modes of `g_δ(α) = sin²(π δ α)` & Universal Pairwise Positivity -/

/-- Exact cosine integral of `sin²(π δ α)` for `δ ∈ (0, 1/2)` and `n ≥ 1`. -/
lemma integral_sin_sq_mul_cos_eq {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) {n : ℕ} (hn : 0 < n) :
    ∫ α in (0 : ℝ)..1, Real.sin (Real.pi * δ * α) ^ 2 * Real.cos (Real.pi * (n : ℝ) * α) =
      (-1 : ℝ) ^ n * (δ * Real.sin (2 * Real.pi * δ)) / (Real.pi * ((n : ℝ) ^ 2 - 4 * δ ^ 2)) := by
  have htrig : ∀ α : ℝ, Real.sin (Real.pi * δ * α) ^ 2 * Real.cos (Real.pi * (n : ℝ) * α) =
      (1 / 2) * Real.cos (Real.pi * (n : ℝ) * α) -
      (1 / 4) * Real.cos ((Real.pi * ((n : ℝ) + 2 * δ)) * α) -
      (1 / 4) * Real.cos ((Real.pi * ((n : ℝ) - 2 * δ)) * α) := by
    intro α
    have h1 := Real.cos_two_mul (Real.pi * δ * α)
    have hsc := Real.sin_sq_add_cos_sq (Real.pi * δ * α)
    have hsin_sq : Real.sin (Real.pi * δ * α) ^ 2 = (1 - Real.cos (2 * (Real.pi * δ * α))) / 2 := by
      linarith
    have h2 := Real.cos_add (Real.pi * (n : ℝ) * α) (2 * (Real.pi * δ * α))
    have h3 := Real.cos_sub (Real.pi * (n : ℝ) * α) (2 * (Real.pi * δ * α))
    have ha : Real.pi * (n : ℝ) * α + 2 * (Real.pi * δ * α) = Real.pi * ((n : ℝ) + 2 * δ) * α := by ring
    have hb : Real.pi * (n : ℝ) * α - 2 * (Real.pi * δ * α) = Real.pi * ((n : ℝ) - 2 * δ) * α := by ring
    rw [ha] at h2; rw [hb] at h3
    rw [hsin_sq]; linarith
  have hcos_int : ∀ c : ℝ, c ≠ 0 → ∫ α in (0 : ℝ)..1, Real.cos (c * α) = Real.sin c / c := by
    intro c hc
    have hd : ∀ α ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun x => Real.sin (c * x) / c) (Real.cos (c * α)) α := by
      intro α _
      have h1 := (((hasDerivAt_id α).const_mul c).sin).div_const c
      simpa [mul_div_cancel_right₀ _ hc] using h1
    rw [integral_eq_sub_of_hasDerivAt hd ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1)]
    simp
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hc0 : Real.pi * (n : ℝ) ≠ 0 := mul_ne_zero Real.pi_pos.ne' (by linarith)
  have hc1 : Real.pi * ((n : ℝ) + 2 * δ) ≠ 0 := mul_ne_zero Real.pi_pos.ne' (by linarith)
  have hc2 : Real.pi * ((n : ℝ) - 2 * δ) ≠ 0 := mul_ne_zero Real.pi_pos.ne' (by linarith)
  simp_rw [htrig]
  have hci : ∀ (a c : ℝ), IntervalIntegrable (fun α : ℝ => a * Real.cos (c * α)) volume 0 1 := fun a c =>
    (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 1
  rw [integral_sub ((hci _ _).sub (hci _ _)) (hci _ _), integral_sub (hci _ _) (hci _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    hcos_int _ hc0, hcos_int _ hc1, hcos_int _ hc2]
  have hsin0 : Real.sin (Real.pi * (n : ℝ)) = 0 := by simpa [mul_comm] using Real.sin_nat_mul_pi n
  have hsin1 : Real.sin (Real.pi * ((n : ℝ) + 2 * δ)) = (-1 : ℝ) ^ n * Real.sin (2 * Real.pi * δ) := by
    rw [show Real.pi * ((n : ℝ) + 2 * δ) = (n : ℝ) * Real.pi + 2 * Real.pi * δ by ring,
      Real.sin_add, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi]; ring
  have hsin2 : Real.sin (Real.pi * ((n : ℝ) - 2 * δ)) = -((-1 : ℝ) ^ n * Real.sin (2 * Real.pi * δ)) := by
    rw [show Real.pi * ((n : ℝ) - 2 * δ) = (n : ℝ) * Real.pi - 2 * Real.pi * δ by ring,
      Real.sin_sub, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi]; ring
  rw [hsin0, hsin1, hsin2]
  have hden : (n : ℝ) ^ 2 - 4 * δ ^ 2 ≠ 0 := by nlinarith
  have hden1 : (n : ℝ) + 2 * δ ≠ 0 := by linarith
  have hden2 : (n : ℝ) - 2 * δ ≠ 0 := by linarith
  field_simp [Real.pi_pos.ne', hc0, hc1, hc2, hden, hden1, hden2]; ring

/-- Exact cosine integral of `sin²(π α / 2)` for `n ≥ 1`. -/
lemma integral_sin_sq_half_mul_cos_eq {n : ℕ} (hn : 0 < n) :
    ∫ α in (0 : ℝ)..1, Real.sin (Real.pi * (1 / 2 : ℝ) * α) ^ 2 * Real.cos (Real.pi * (n : ℝ) * α) =
      if n = 1 then -(1 / 4 : ℝ) else 0 := by
  have htrig : ∀ α : ℝ, Real.sin (Real.pi * (1 / 2 : ℝ) * α) ^ 2 * Real.cos (Real.pi * (n : ℝ) * α) =
      (1 / 2) * Real.cos (Real.pi * (n : ℝ) * α) -
      (1 / 4) * Real.cos ((Real.pi * ((n : ℝ) + 1)) * α) -
      (1 / 4) * Real.cos ((Real.pi * ((n : ℝ) - 1)) * α) := fun α => by
    have h1 := Real.cos_two_mul (Real.pi * (1 / 2 : ℝ) * α)
    have hsc := Real.sin_sq_add_cos_sq (Real.pi * (1 / 2 : ℝ) * α)
    have hsin_sq : Real.sin (Real.pi * (1 / 2 : ℝ) * α) ^ 2 =
        (1 - Real.cos (2 * (Real.pi * (1 / 2 : ℝ) * α))) / 2 := by linarith
    have h2 := Real.cos_add (Real.pi * (n : ℝ) * α) (2 * (Real.pi * (1 / 2 : ℝ) * α))
    have h3 := Real.cos_sub (Real.pi * (n : ℝ) * α) (2 * (Real.pi * (1 / 2 : ℝ) * α))
    have ha : Real.pi * (n : ℝ) * α + 2 * (Real.pi * (1 / 2 : ℝ) * α) = Real.pi * ((n : ℝ) + 1) * α := by ring
    have hb : Real.pi * (n : ℝ) * α - 2 * (Real.pi * (1 / 2 : ℝ) * α) = Real.pi * ((n : ℝ) - 1) * α := by ring
    rw [ha] at h2; rw [hb] at h3; rw [hsin_sq]; linarith
  have hcos_nat_zero : ∀ k : ℕ, 0 < k → ∫ α in (0 : ℝ)..1, Real.cos (Real.pi * (k : ℝ) * α) = 0 := by
    intro k hk
    set c : ℝ := Real.pi * (k : ℝ)
    have hc : c ≠ 0 := mul_ne_zero Real.pi_pos.ne' (Nat.cast_ne_zero.mpr hk.ne')
    have hd : ∀ α ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun x => Real.sin (c * x) / c) (Real.cos (c * α)) α := by
      intro α _; simpa [mul_div_cancel_right₀ _ hc] using (((hasDerivAt_id α).const_mul c).sin).div_const c
    rw [integral_eq_sub_of_hasDerivAt hd ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1)]
    simp [c, show Real.sin (Real.pi * (k : ℝ)) = 0 by simpa [mul_comm] using Real.sin_nat_mul_pi k]
  have hci : ∀ (a c : ℝ), IntervalIntegrable (fun α : ℝ => a * Real.cos (c * α)) volume 0 1 := fun a c =>
    (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 1
  simp_rw [htrig]
  rw [integral_sub ((hci _ _).sub (hci _ _)) (hci _ _), integral_sub (hci _ _) (hci _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    hcos_nat_zero n hn]
  have hnp1 : ∫ α in (0 : ℝ)..1, Real.cos (Real.pi * ((n : ℝ) + 1) * α) = 0 := by
    simpa [Nat.cast_add, Nat.cast_one] using hcos_nat_zero (n + 1) (Nat.succ_pos n)
  rw [hnp1]
  by_cases hn1 : n = 1
  · subst hn1; simp
  · have hm : 0 < n - 1 := by omega
    have hnm1 : ∫ α in (0 : ℝ)..1, Real.cos (Real.pi * ((n : ℝ) - 1) * α) = 0 := by
      simpa [Nat.cast_sub hn, Nat.cast_one] using hcos_nat_zero (n - 1) hm
    simp only [hn1, ↓reduceIte, hnm1]; ring

/-- Key algebraic positivity of every odd/even Fejér-CUE pair `(2j + 1, 2j + 2)` for `M ≥ 1`, `δ ∈ [0, 1/2)`. -/
lemma fejer_pair_nonneg {M : ℝ} (hM : 1 ≤ M) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1 / 2) (j : ℕ) :
    0 ≤ (1 - fejerWeight M ((2 * j + 1 : ℕ) : ℤ)) / ((2 * (j : ℝ) + 1) ^ 2 - 4 * δ ^ 2) *
          cueModeWeight (2 * j + 1) -
        (1 - fejerWeight M ((2 * j + 2 : ℕ) : ℤ)) / ((2 * (j : ℝ) + 2) ^ 2 - 4 * δ ^ 2) *
          cueModeWeight (2 * j + 2) := by
  have hM_pos : 0 < M := by linarith
  set o : ℝ := 2 * (j : ℝ) + 1
  set e : ℝ := 2 * (j : ℝ) + 2
  have ho_ge1 : 1 ≤ o := by dsimp only [o]; linarith [Nat.cast_nonneg (α := ℝ) j]
  have he_eq : e = o + 1 := by dsimp only [o, e]; ring
  have ho_pos : 0 < o := by linarith
  have he_pos : 0 < e := by linarith
  have hdo : 0 < o ^ 2 - 4 * δ ^ 2 := by nlinarith
  have hde : 0 < e ^ 2 - 4 * δ ^ 2 := by nlinarith
  have hwo_eq : 1 - fejerWeight M ((2 * j + 1 : ℕ) : ℤ) = min 1 (o / (2 * M)) := by
    rw [one_sub_fejerWeight_eq, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
    push_cast; rfl
  have hwe_eq : 1 - fejerWeight M ((2 * j + 2 : ℕ) : ℤ) = min 1 (e / (2 * M)) := by
    rw [one_sub_fejerWeight_eq, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
    push_cast; rfl
  -- Monotonicity: `w_o ≥ (o / e) * w_e`
  have hw_mono : (o / e) * (1 - fejerWeight M ((2 * j + 2 : ℕ) : ℤ)) ≤
      1 - fejerWeight M ((2 * j + 1 : ℕ) : ℤ) := by
    rw [hwo_eq, hwe_eq, le_min_iff]
    constructor
    · calc (o / e) * min 1 (e / (2 * M)) ≤ (o / e) * 1 :=
            mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
        _ ≤ 1 := by rw [mul_one, div_le_one he_pos]; linarith
    · calc (o / e) * min 1 (e / (2 * M)) ≤ (o / e) * (e / (2 * M)) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
        _ = o / (2 * M) := by field_simp [he_pos.ne', hM_pos.ne']
  have hwo_cm : cueModeWeight (2 * j + 1) = 1 / 2 - 2 / (Real.pi ^ 2 * o ^ 2) := by
    unfold cueModeWeight
    have hodd : ¬ Even (2 * j + 1) := by rw [Nat.not_even_iff_odd]; exact ⟨j, rfl⟩
    simp only [hodd, ↓reduceIte]; push_cast; rfl
  have hwe_cm : cueModeWeight (2 * j + 2) = 1 / 2 := by
    unfold cueModeWeight
    have hev : Even (2 * j + 2) := ⟨j + 1, by omega⟩
    simp only [hev, ↓reduceIte]
  have hpi2 : 9 < Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  have hcm_pos : 0 < cueModeWeight (2 * j + 1) := by
    rw [hwo_cm]
    have h1 : 2 / (Real.pi ^ 2 * o ^ 2) < 1 / 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    linarith
  have hP : 0 ≤ (o / (o ^ 2 - 4 * δ ^ 2)) * (1 / 2 - 2 / (Real.pi ^ 2 * o ^ 2)) -
      (e / (e ^ 2 - 4 * δ ^ 2)) * (1 / 2) := by
    have hnum : 0 ≤ Real.pi ^ 2 * o * (o * e + 4 * δ ^ 2) - 4 * (e ^ 2 - 4 * δ ^ 2) := by
      have h1 : 9 * (o * (o * e)) ≤ Real.pi ^ 2 * (o * (o * e + 4 * δ ^ 2)) := by
        have hpos1 : 0 ≤ o * (o * e) := by positivity
        have hpos2 : 0 ≤ o * (4 * δ ^ 2) := by positivity
        nlinarith
      have h2 : 4 * (e ^ 2 - 4 * δ ^ 2) ≤ 9 * (o * (o * e)) := by
        rw [he_eq]; nlinarith [sq_nonneg δ]
      linarith
    have hident : (o / (o ^ 2 - 4 * δ ^ 2)) * (1 / 2 - 2 / (Real.pi ^ 2 * o ^ 2)) -
          (e / (e ^ 2 - 4 * δ ^ 2)) * (1 / 2) =
        (Real.pi ^ 2 * o * (o * e + 4 * δ ^ 2) - 4 * (e ^ 2 - 4 * δ ^ 2)) /
          (2 * Real.pi ^ 2 * o * (o ^ 2 - 4 * δ ^ 2) * (e ^ 2 - 4 * δ ^ 2)) := by
      field_simp [Real.pi_pos.ne', ho_pos.ne', hdo.ne', hde.ne']
      rw [he_eq]; ring
    rw [hident]; exact div_nonneg hnum (by positivity)
  have hwe_nn : 0 ≤ (1 - fejerWeight M ((2 * j + 2 : ℕ) : ℤ)) / e :=
    div_nonneg (one_sub_fejerWeight_nonneg hM_pos _) he_pos.le
  have hstep1 : ((o / e) * (1 - fejerWeight M ((2 * j + 2 : ℕ) : ℤ))) / (o ^ 2 - 4 * δ ^ 2) *
        cueModeWeight (2 * j + 1) ≤
      (1 - fejerWeight M ((2 * j + 1 : ℕ) : ℤ)) / (o ^ 2 - 4 * δ ^ 2) *
        cueModeWeight (2 * j + 1) :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hw_mono hdo.le) hcm_pos.le
  have hfactor : ((o / e) * (1 - fejerWeight M ((2 * j + 2 : ℕ) : ℤ))) / (o ^ 2 - 4 * δ ^ 2) *
        cueModeWeight (2 * j + 1) -
      (1 - fejerWeight M ((2 * j + 2 : ℕ) : ℤ)) / (e ^ 2 - 4 * δ ^ 2) *
        cueModeWeight (2 * j + 2) =
      ((1 - fejerWeight M ((2 * j + 2 : ℕ) : ℤ)) / e) *
        ((o / (o ^ 2 - 4 * δ ^ 2)) * (1 / 2 - 2 / (Real.pi ^ 2 * o ^ 2)) -
          (e / (e ^ 2 - 4 * δ ^ 2)) * (1 / 2)) := by
    rw [hwo_cm, hwe_cm]; field_simp [he_pos.ne', hdo.ne', hde.ne', Real.pi_pos.ne', ho_pos.ne']
  have hnn2 : 0 ≤ ((1 - fejerWeight M ((2 * j + 2 : ℕ) : ℤ)) / e) *
      ((o / (o ^ 2 - 4 * δ ^ 2)) * (1 / 2 - 2 / (Real.pi ^ 2 * o ^ 2)) -
        (e / (e ^ 2 - 4 * δ ^ 2)) * (1 / 2)) := mul_nonneg hwe_nn hP
  linarith

/-- Explicit `j = 0` lower bound for `δ ∈ (0, 1/2)` and all `M ≥ 1`:
`pair_0(δ) ≥ (cUnivACUE / M) * sin²(π δ)`. -/
lemma fejer_pair_zero_lower {M : ℝ} (hM : 1 ≤ M) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    (cUnivACUE / M) * Real.sin (Real.pi * δ) ^ 2 ≤
      2 * (δ * Real.sin (2 * Real.pi * δ) / Real.pi) *
        ((1 - fejerWeight M 1) / (1 - 4 * δ ^ 2) * cueModeWeight 1 -
         (1 - fejerWeight M 2) / (4 - 4 * δ ^ 2) * cueModeWeight 2) := by
  have hM_pos : 0 < M := by linarith
  have h1m4 : 0 < 1 - 4 * δ ^ 2 := by nlinarith
  have h4m4 : 0 < 4 - 4 * δ ^ 2 := by nlinarith
  have hw1 : 1 - fejerWeight M 1 = 1 / (2 * M) := by
    rw [one_sub_fejerWeight_eq, Int.cast_one, abs_one]
    exact min_eq_right (by rw [div_le_one (by positivity)]; linarith)
  have hw2 : 1 - fejerWeight M 2 = 1 / M := by
    rw [one_sub_fejerWeight_eq]
    have h2 : |(2 : ℝ)| / (2 * M) = 1 / M := by rw [abs_of_pos (by norm_num : (0 : ℝ) < 2)]; field_simp [hM_pos.ne']
    rw [Int.cast_ofNat, h2, min_eq_right (by rw [div_le_one hM_pos]; exact hM)]
  have hcm1 : cueModeWeight 1 = 1 / 2 - 2 / Real.pi ^ 2 := by
    unfold cueModeWeight; simp
  have hcm2 : cueModeWeight 2 = 1 / 2 := by
    unfold cueModeWeight; simp
  -- Bracket lower bound: `(1/(2M))/(1-4δ²) * (1/2 - 2/π²) - (1/M)/(4-4δ²) * (1/2) ≥ (1/(2M*(1-4δ²))) * (1/4 - 2/π²)`
  have hbr : (1 / (2 * M * (1 - 4 * δ ^ 2))) * (1 / 4 - 2 / Real.pi ^ 2) ≤
      (1 - fejerWeight M 1) / (1 - 4 * δ ^ 2) * cueModeWeight 1 -
      (1 - fejerWeight M 2) / (4 - 4 * δ ^ 2) * cueModeWeight 2 := by
    rw [hw1, hw2, hcm1, hcm2]
    have h1m : 1 - δ ^ 2 ≠ 0 := by nlinarith
    have hdiff : ((1 / (2 * M)) / (1 - 4 * δ ^ 2) * (1 / 2 - 2 / Real.pi ^ 2) -
          (1 / M) / (4 - 4 * δ ^ 2) * (1 / 2)) -
        (1 / (2 * M * (1 - 4 * δ ^ 2))) * (1 / 4 - 2 / Real.pi ^ 2) =
        3 * δ ^ 2 / (2 * M * (1 - 4 * δ ^ 2) * (4 - 4 * δ ^ 2)) := by
      field_simp [hM_pos.ne', h1m4.ne', h4m4.ne', h1m, Real.pi_pos.ne']; ring
    have hnn : 0 ≤ 3 * δ ^ 2 / (2 * M * (1 - 4 * δ ^ 2) * (4 - 4 * δ ^ 2)) := by positivity
    linarith
  -- Jordan bound: `cos(π δ) ≥ 1 - 2 δ` and `sin(π δ) ≤ π δ`, so `δ sin(2πδ) / (π (1-4δ²)) ≥ sin²(πδ) / π²`
  have hsin_pos : 0 < Real.sin (Real.pi * δ) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  have hcos_ge : 1 - 2 * δ ≤ Real.cos (Real.pi * δ) := by
    have hJ := abs_le_half_abs_sin_pi (d := 1 / 2 - δ) (by rw [abs_of_pos (by linarith)]; linarith)
    rw [abs_of_pos (by linarith)] at hJ
    have hsin_eq : Real.sin (Real.pi * (1 / 2 - δ)) = Real.cos (Real.pi * δ) := by
      rw [show Real.pi * (1 / 2 - δ) = Real.pi / 2 - Real.pi * δ by ring, Real.sin_pi_div_two_sub]
    rw [hsin_eq, abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩)] at hJ
    linarith
  have hsin_le : Real.sin (Real.pi * δ) ≤ Real.pi * δ := Real.sin_le (by positivity)
  have hpref : (1 / Real.pi ^ 2) * Real.sin (Real.pi * δ) ^ 2 ≤
      δ * Real.sin (2 * Real.pi * δ) / (Real.pi * (1 - 4 * δ ^ 2)) := by
    have h2 : Real.sin (2 * Real.pi * δ) = 2 * Real.sin (Real.pi * δ) * Real.cos (Real.pi * δ) := by
      rw [show 2 * Real.pi * δ = 2 * (Real.pi * δ) by ring, Real.sin_two_mul]
    rw [h2, one_div_mul_eq_div, div_le_div_iff₀ (sq_pos_of_pos Real.pi_pos) (by positivity)]
    have h1 : 1 - 4 * δ ^ 2 ≤ 2 * (1 - 2 * δ) := by nlinarith
    have h2' : Real.sin (Real.pi * δ) * (1 - 4 * δ ^ 2) ≤ (Real.pi * δ) * (2 * Real.cos (Real.pi * δ)) :=
      mul_le_mul hsin_le (by linarith) h1m4.le (by positivity)
    have h3 := mul_le_mul_of_nonneg_left h2' (mul_nonneg Real.pi_pos.le hsin_pos.le)
    nlinarith
  have h2sin_nn : 0 ≤ 2 * (δ * Real.sin (2 * Real.pi * δ) / Real.pi) := by
    have hs2 : 0 ≤ Real.sin (2 * Real.pi * δ) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos])
    positivity
  have h4pi : 0 ≤ 1 / 4 - 2 / Real.pi ^ 2 := by
    have : 9 < Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
    rw [sub_nonneg, div_le_div_iff₀ (sq_pos_of_pos Real.pi_pos) (by norm_num)]; linarith
  calc
    (cUnivACUE / M) * Real.sin (Real.pi * δ) ^ 2
        = ((1 / Real.pi ^ 2) * Real.sin (Real.pi * δ) ^ 2) * ((1 / 4 - 2 / Real.pi ^ 2) / M) := by
          unfold cUnivACUE; ring
    _ ≤ (δ * Real.sin (2 * Real.pi * δ) / (Real.pi * (1 - 4 * δ ^ 2))) *
          ((1 / 4 - 2 / Real.pi ^ 2) / M) :=
          mul_le_mul_of_nonneg_right hpref (div_nonneg h4pi hM_pos.le)
    _ = 2 * (δ * Real.sin (2 * Real.pi * δ) / Real.pi) *
          ((1 / (2 * M * (1 - 4 * δ ^ 2))) * (1 / 4 - 2 / Real.pi ^ 2)) := by
          field_simp [Real.pi_pos.ne', hM_pos.ne', h1m4.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left hbr h2sin_nn


end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: `cuePairing 1 = 1` and `fejer_pair_zero_lower` holds at `M = 2, δ = 1/4`. -/
example :
    cuePairing (fun _ => (1 : ℝ)) = 1 ∧
    (cUnivACUE / 2) * Real.sin (Real.pi * (1 / 4 : ℝ)) ^ 2 ≤
      2 * ((1 / 4 : ℝ) * Real.sin (2 * Real.pi * (1 / 4 : ℝ)) / Real.pi) *
        ((1 - fejerWeight 2 1) / (1 - 4 * (1 / 4 : ℝ) ^ 2) * cueModeWeight 1 -
         (1 - fejerWeight 2 2) / (4 - 4 * (1 / 4 : ℝ) ^ 2) * cueModeWeight 2) :=
  ⟨cuePairing_const_one, fejer_pair_zero_lower (by norm_num) (by norm_num) (by norm_num)⟩

end HardGapBarrier1.AdjointConservation
