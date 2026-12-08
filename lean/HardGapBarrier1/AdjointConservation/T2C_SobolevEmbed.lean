/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import HardGapBarrier1.AdjointConservation.T2C_SobolevH1
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.NumberTheory.ZetaValues

/-!
# Barrier 1 Section — Sobolev Embedding `H¹ ↪ C⁰` & Sharp Gagliardo–Nirenberg (`T2C_SobolevEmbed`)

100% Mathlib-only Fourier Sobolev embedding on `L²(AddCircle 2, ℂ)` (`standalone formalization`):
1. Elementary MVT telescoping bound `∑_{k=1}^N (λ² + π² k²)⁻¹ ≤ 1 / (2 λ)` and bilateral
   `∑'_{k ≠ 0} (λ² + π² k²)⁻¹ ≤ 1 / λ` for all `λ > 0`.
2. Sharp Fourier Gagliardo–Nirenberg interpolation (`f̂(0) = 0`):
   `Summable (fun k => ‖f̂(k)‖)` and `∑'_k ‖f̂(k)‖ ≤ √2 * √‖f‖ * √‖Df‖`.
3. Continuous pointwise Fourier evaluation `fourierEval`, `continuous_fourierEval`,
   `norm_fourierEval_le`, and `fourierEval_ae_eq`.
-/

set_option autoImplicit false

open scoped BigOperators ENNReal
open Complex MeasureTheory Set AddCircle ContinuousLinearMap Filter Topology
open Foundations.LibOp

namespace HardGapBarrier1.AdjointConservation

noncomputable section

/-- Elementary MVT telescoping bound: `∑_{k=1}^N (λ² + π² k²)⁻¹ ≤ 1 / (2 λ)` for `λ > 0`. -/
lemma sum_inv_sq_add_pi_sq_le {lam : ℝ} (hlam : 0 < lam) (N : ℕ) :
    ∑ k ∈ Finset.range N, (1 : ℝ) / (lam ^ 2 + Real.pi ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2) ≤
      1 / (2 * lam) := by
  let F : ℝ → ℝ := fun x => Real.arctan (Real.pi * x / lam) / (Real.pi * lam)
  have hstep : ∀ k : ℕ, (1 : ℝ) / (lam ^ 2 + Real.pi ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2) ≤
      F ((k + 1 : ℕ) : ℝ) - F (k : ℝ) := by
    intro k
    have hderiv : ∀ x : ℝ, HasDerivAt F (1 / (lam ^ 2 + Real.pi ^ 2 * x ^ 2)) x := by
      intro x
      have hd1 : HasDerivAt (fun y => Real.pi * y / lam) (Real.pi / lam) x := by
        have hlin := ((hasDerivAt_id x).const_mul Real.pi).div_const lam
        convert hlin using 1
        · ext y; simp only [id]
        · ring
      have hd2 := hd1.arctan.div_const (Real.pi * lam)
      have hval : 1 / (1 + (Real.pi * x / lam) ^ 2) * (Real.pi / lam) / (Real.pi * lam) =
          1 / (lam ^ 2 + Real.pi ^ 2 * x ^ 2) := by
        field_simp [Real.pi_pos.ne', hlam.ne']
      rw [← hval]
      exact hd2
    have hab : (k : ℝ) < ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope F (fun x => 1 / (lam ^ 2 + Real.pi ^ 2 * x ^ 2))
      hab (fun x _ => (hderiv x).continuousAt.continuousWithinAt) (fun x _ => hderiv x)
    have hdiff : ((k + 1 : ℕ) : ℝ) - (k : ℝ) = 1 := by push_cast; ring
    rw [hdiff, div_one] at hslope
    rw [← hslope]
    refine one_div_le_one_div_of_le (by positivity) ?_
    have hc_le : c ^ 2 ≤ ((k + 1 : ℕ) : ℝ) ^ 2 :=
      pow_le_pow_left₀ (le_trans (Nat.cast_nonneg k) hc.1.le) hc.2.le 2
    nlinarith [sq_nonneg Real.pi]
  calc
    ∑ k ∈ Finset.range N, (1 : ℝ) / (lam ^ 2 + Real.pi ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2)
        ≤ ∑ k ∈ Finset.range N, (F ((k + 1 : ℕ) : ℝ) - F (k : ℝ)) :=
          Finset.sum_le_sum fun k _ => hstep k
    _ = F (N : ℝ) - F 0 := Finset.sum_range_sub (fun n : ℕ => F (n : ℝ)) N
    _ = Real.arctan (Real.pi * (N : ℝ) / lam) / (Real.pi * lam) := by simp [F]
    _ ≤ (Real.pi / 2) / (Real.pi * lam) :=
        div_le_div_of_nonneg_right (Real.arctan_lt_pi_div_two _).le (by positivity [Real.pi_pos])
    _ = 1 / (2 * lam) := by field_simp [Real.pi_pos.ne', hlam.ne']

/-- Bilateral `ℤ`-sum bound: `∑'_{k ≠ 0} (λ² + π² k²)⁻¹ ≤ 1 / λ` for `λ > 0`. -/
theorem tsum_int_inv_sq_add_pi_sq_le {lam : ℝ} (hlam : 0 < lam) :
    Summable (fun k : ℤ => if k = 0 then (0 : ℝ) else 1 / (lam ^ 2 + Real.pi ^ 2 * (k : ℝ) ^ 2)) ∧
    (∑' k : ℤ, if k = 0 then (0 : ℝ) else 1 / (lam ^ 2 + Real.pi ^ 2 * (k : ℝ) ^ 2)) ≤ 1 / lam := by
  have hpos_sum : Summable (fun n : ℕ => (1 : ℝ) / (lam ^ 2 + Real.pi ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2)) :=
    summable_of_sum_range_le (fun _ => by positivity) (sum_inv_sq_add_pi_sq_le hlam)
  have hpos_le : ∑' n : ℕ, (1 : ℝ) / (lam ^ 2 + Real.pi ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2) ≤ 1 / (2 * lam) :=
    hpos_sum.tsum_le_of_sum_range_le (sum_inv_sq_add_pi_sq_le hlam)
  let g : ℤ → ℝ := fun k => if k = 0 then 0 else 1 / (lam ^ 2 + Real.pi ^ 2 * (k : ℝ) ^ 2)
  have hnat : Summable (fun n : ℕ => g (n : ℤ)) := by
    rw [← summable_nat_add_iff 1]
    exact hpos_sum.congr fun n => by
      have hne : ((n + 1 : ℕ) : ℤ) ≠ 0 := by omega
      simp only [g, hne, ↓reduceIte, Int.cast_natCast]
  have hneg : Summable (fun n : ℕ => g (-(n + 1 : ℕ) : ℤ)) :=
    hpos_sum.congr fun n => by
      have hne : -((n + 1 : ℕ) : ℤ) ≠ 0 := by omega
      simp only [g, hne, ↓reduceIte, Int.cast_neg, Int.cast_natCast, neg_sq]
  have hneg0 : Summable (fun n : ℕ => g (-(n : ℤ))) := by
    rw [← summable_nat_add_iff 1]
    exact hneg.congr fun n => by congr 1
  have hsum_z : Summable g := summable_int_iff_summable_nat_and_neg.mpr ⟨hnat, hneg0⟩
  refine ⟨hsum_z, ?_⟩
  have hg0 : g 0 = 0 := by simp [g]
  have hp : (∑' n : ℕ, g ((n + 1 : ℕ) : ℤ)) =
      ∑' n : ℕ, (1 : ℝ) / (lam ^ 2 + Real.pi ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2) :=
    tsum_congr fun n => by
      have hne : ((n + 1 : ℕ) : ℤ) ≠ 0 := by omega
      simp only [g, hne, ↓reduceIte, Int.cast_natCast]
  have hn : (∑' n : ℕ, g (-(n + 1 : ℕ) : ℤ)) =
      ∑' n : ℕ, (1 : ℝ) / (lam ^ 2 + Real.pi ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2) :=
    tsum_congr fun n => by
      have hne : -((n + 1 : ℕ) : ℤ) ≠ 0 := by omega
      simp only [g, hne, ↓reduceIte, Int.cast_neg, Int.cast_natCast, neg_sq]
  have hsplit : (∑' k : ℤ, g k) = (∑' n : ℕ, g ((n + 1 : ℕ) : ℤ)) + (∑' n : ℕ, g (-(n + 1 : ℕ) : ℤ)) := by
    have h1 := tsum_of_nat_of_neg_add_one hnat (hneg.congr fun n => by congr 1)
    rw [h1, hnat.tsum_eq_zero_add]
    simp only [Nat.cast_zero, hg0, zero_add, Nat.cast_add, Nat.cast_one]
  rw [hsplit, hp, hn]
  have h2 : (1 : ℝ) / (2 * lam) + 1 / (2 * lam) = 1 / lam := by field_simp [hlam.ne']; ring
  linarith

/-- Sharp Fourier Gagliardo–Nirenberg interpolation (`f̂(0) = 0`):
`∑'_k ‖f̂(k)‖ ≤ √2 * √‖f‖ * √‖Df‖` and `Summable (fun k => ‖f̂(k)‖)`. -/
theorem gagliardo_nirenberg_l1 {f : Circle2L2} (hf : InH1 f) (hf0 : fourierEquiv2 f 0 = 0) :
    Summable (fun k : ℤ => ‖fourierEquiv2 f k‖) ∧
    (∑' k : ℤ, ‖fourierEquiv2 f k‖) ≤ Real.sqrt 2 * Real.sqrt ‖f‖ * Real.sqrt ‖weakDeriv f hf‖ := by
  by_cases hnorm : ‖f‖ = 0
  · have hf_zero : f = 0 := norm_eq_zero.mp hnorm
    subst hf_zero
    exact ⟨by simp, by simp⟩
  have hf_pos : 0 < ‖f‖ := lt_of_le_of_ne (norm_nonneg f) (Ne.symm hnorm)
  have hdf_pos : 0 < ‖weakDeriv f hf‖ := by
    by_contra hle
    have h0 : ‖weakDeriv f hf‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg _)
    have hd0 : weakDeriv f hf = 0 := norm_eq_zero.mp h0
    have hf_z : f = 0 := by
      apply fourierEquiv2.injective; ext k
      by_cases hk : k = 0
      · subst hk; simpa using hf0
      · have h := fourierEquiv2_weakDeriv hf k
        rw [hd0, map_zero, lp.coeFn_zero, Pi.zero_apply] at h
        have hne : (Complex.I * (Real.pi : ℂ) * (k : ℂ)) ≠ 0 := by
          simp [Complex.I_ne_zero, Real.pi_ne_zero, hk]
        exact by simpa using (mul_eq_zero.mp h.symm).resolve_left hne
    exact hnorm (by rw [hf_z, norm_zero])
  set lam : ℝ := ‖weakDeriv f hf‖ / ‖f‖
  have hlam : 0 < lam := div_pos hdf_pos hf_pos
  obtain ⟨hw_sum, hw_le⟩ := tsum_int_inv_sq_add_pi_sq_le hlam
  let w : ℤ → ℝ := fun k => if k = 0 then 0 else 1 / (lam ^ 2 + Real.pi ^ 2 * (k : ℝ) ^ 2)
  let b : ℤ → ℝ := fun k => (lam ^ 2 + Real.pi ^ 2 * (k : ℝ) ^ 2) * ‖fourierEquiv2 f k‖ ^ 2
  have hb_eq : ∀ k : ℤ, b k = lam ^ 2 * ‖fourierEquiv2 f k‖ ^ 2 + ‖fourierEquiv2 (weakDeriv f hf) k‖ ^ 2 := by
    intro k
    rw [fourierEquiv2_weakDeriv, norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_intCast, mul_pow, mul_pow,
      sq_abs]
    dsimp only [b]; ring
  have hf_sq := (lp2_hasSum_norm_sq (fourierEquiv2 f)).summable
  have hdf_sq := (lp2_hasSum_norm_sq (fourierEquiv2 (weakDeriv f hf))).summable
  have hb_sum : Summable b := ((hf_sq.mul_left (lam ^ 2)).add hdf_sq).congr fun k => (hb_eq k).symm
  have hb_tsum : ∑' k : ℤ, b k = 2 * ‖weakDeriv f hf‖ ^ 2 := by
    simp_rw [hb_eq]
    rw [Summable.tsum_add (hf_sq.mul_left _) hdf_sq, tsum_mul_left,
      ← lp2_norm_sq_eq_tsum, ← lp2_norm_sq_eq_tsum, norm_fourierEquiv2, norm_fourierEquiv2]
    dsimp only [lam]; field_simp [hf_pos.ne']; ring
  set s : ℝ := Real.sqrt (2 * lam) * ‖weakDeriv f hf‖
  have hs_pos : 0 < s := by positivity
  have hpt : ∀ k : ℤ, ‖fourierEquiv2 f k‖ ≤ (1 / 2 : ℝ) * (s * w k + b k / s) := by
    intro k
    by_cases hk : k = 0
    · subst hk; rw [hf0, norm_zero]; positivity
    · have hden_pos : 0 < lam ^ 2 + Real.pi ^ 2 * (k : ℝ) ^ 2 := by positivity
      have hw_k : w k = 1 / (lam ^ 2 + Real.pi ^ 2 * (k : ℝ) ^ 2) := by simp [w, hk]
      have hsq : 0 ≤ (Real.sqrt (s * w k) - Real.sqrt (b k / s)) ^ 2 := sq_nonneg _
      have hprod : Real.sqrt (s * w k) * Real.sqrt (b k / s) = ‖fourierEquiv2 f k‖ := by
        rw [← Real.sqrt_mul (by positivity)]
        have heq : (s * w k) * (b k / s) = ‖fourierEquiv2 f k‖ ^ 2 := by
          rw [hw_k]; dsimp only [b]; field_simp [hs_pos.ne', hden_pos.ne']
        rw [heq, Real.sqrt_sq (norm_nonneg _)]
      have hsq1 : Real.sqrt (s * w k) ^ 2 = s * w k := Real.sq_sqrt (by positivity)
      have hsq2 : Real.sqrt (b k / s) ^ 2 = b k / s := Real.sq_sqrt (by positivity)
      nlinarith
  have hmaj_sum : Summable (fun k : ℤ => (1 / 2 : ℝ) * (s * w k + b k / s)) :=
    ((hw_sum.mul_left s).add (hb_sum.div_const s)).mul_left _
  have hsum_norm : Summable (fun k : ℤ => ‖fourierEquiv2 f k‖) :=
    hmaj_sum.of_nonneg_of_le (fun _ => norm_nonneg _) hpt
  refine ⟨hsum_norm, ?_⟩
  calc
    ∑' k : ℤ, ‖fourierEquiv2 f k‖
        ≤ ∑' k : ℤ, (1 / 2 : ℝ) * (s * w k + b k / s) := hsum_norm.tsum_le_tsum hpt hmaj_sum
    _ = (1 / 2 : ℝ) * (s * (∑' k : ℤ, w k) + (∑' k : ℤ, b k) / s) := by
        rw [tsum_mul_left, Summable.tsum_add (hw_sum.mul_left _) (hb_sum.div_const _),
          tsum_mul_left, tsum_div_const]
    _ ≤ (1 / 2 : ℝ) * (s * (1 / lam) + (2 * ‖weakDeriv f hf‖ ^ 2) / s) := by
        rw [hb_tsum]; gcongr
    _ = Real.sqrt 2 * Real.sqrt ‖f‖ * Real.sqrt ‖weakDeriv f hf‖ := by
        have hs2 : Real.sqrt (2 * lam) = Real.sqrt 2 * Real.sqrt ‖weakDeriv f hf‖ / Real.sqrt ‖f‖ := by
          rw [Real.sqrt_mul (by norm_num), Real.sqrt_div hdf_pos.le, mul_div_assoc]
        have h1 : s * (1 / lam) = Real.sqrt 2 * Real.sqrt ‖f‖ * Real.sqrt ‖weakDeriv f hf‖ := by
          dsimp only [s]; rw [hs2]; dsimp only [lam]
          have hsf := Real.sq_sqrt hf_pos.le
          have hsd := Real.sq_sqrt hdf_pos.le
          have hsf_ne : Real.sqrt ‖f‖ ≠ 0 := (Real.sqrt_pos.mpr hf_pos).ne'
          have hsd_ne : Real.sqrt ‖weakDeriv f hf‖ ≠ 0 := (Real.sqrt_pos.mpr hdf_pos).ne'
          field_simp [hf_pos.ne', hdf_pos.ne', hsf_ne, hsd_ne]
          nlinarith [hsf, hsd]
        have h2 : (2 * ‖weakDeriv f hf‖ ^ 2) / s = Real.sqrt 2 * Real.sqrt ‖f‖ * Real.sqrt ‖weakDeriv f hf‖ := by
          dsimp only [s]; rw [hs2]
          have hsf := Real.sq_sqrt hf_pos.le
          have hsd := Real.sq_sqrt hdf_pos.le
          have hs2sq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
          have hsf_ne : Real.sqrt ‖f‖ ≠ 0 := (Real.sqrt_pos.mpr hf_pos).ne'
          have hsd_ne : Real.sqrt ‖weakDeriv f hf‖ ≠ 0 := (Real.sqrt_pos.mpr hdf_pos).ne'
          have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
          field_simp [hf_pos.ne', hdf_pos.ne', hsf_ne, hsd_ne, hs2_ne]
          nlinarith [hsf, hsd, hs2sq]
        linarith

/-- Pointwise Fourier series evaluation `∑'_k f̂(k) e^{i π k t}` on `AddCircle (2 : ℝ)`. -/
def fourierEval (f : Circle2L2) (t : AddCircle (2 : ℝ)) : ℂ :=
  ∑' k : ℤ, fourierEquiv2 f k * fourier k t

theorem norm_fourierEval_le {f : Circle2L2} (hs : Summable (fun k : ℤ => ‖fourierEquiv2 f k‖))
    (t : AddCircle (2 : ℝ)) :
    ‖fourierEval f t‖ ≤ ∑' k : ℤ, ‖fourierEquiv2 f k‖ := by
  have h1 : Summable (fun k : ℤ => ‖fourierEquiv2 f k * fourier k t‖) :=
    hs.congr fun k => by simp
  calc
    ‖fourierEval f t‖ ≤ ∑' k : ℤ, ‖fourierEquiv2 f k * fourier k t‖ := norm_tsum_le_tsum_norm h1
    _ = ∑' k : ℤ, ‖fourierEquiv2 f k‖ := tsum_congr fun k => by simp

theorem continuous_fourierEval {f : Circle2L2} (hs : Summable (fun k : ℤ => ‖fourierEquiv2 f k‖)) :
    Continuous (fourierEval f) := by
  refine continuous_tsum (fun k => continuous_const.mul (map_continuous (fourier k))) hs fun k t => ?_
  simp

theorem fourierEval_ae_eq {f : Circle2L2} (hs : Summable (fun k : ℤ => ‖fourierEquiv2 f k‖)) :
    fourierEval f =ᵐ[haar2] (f : AddCircle (2 : ℝ) → ℂ) := by
  let gC : C(AddCircle (2 : ℝ), ℂ) := ⟨fourierEval f, continuous_fourierEval hs⟩
  have hfc : ∀ n : ℤ, fourierCoeff (gC : AddCircle (2 : ℝ) → ℂ) n = fourierEquiv2 f n := by
    intro n
    simp only [fourierCoeff, smul_eq_mul, gC, ContinuousMap.coe_mk, fourierEval]
    have hmul : ∀ t : AddCircle (2 : ℝ),
        fourier (-n) t * (∑' k : ℤ, fourierEquiv2 f k * fourier k t) =
          ∑' k : ℤ, fourier (-n) t * (fourierEquiv2 f k * fourier k t) := fun t => by
      rw [← tsum_mul_left]
    simp_rw [hmul]
    rw [integral_tsum (f := fun k (t : AddCircle (2 : ℝ)) => fourier (-n) t * (fourierEquiv2 f k * fourier k t))
      (fun k => ((map_continuous (fourier (-n))).mul
        (continuous_const.mul (map_continuous (fourier k)))).aestronglyMeasurable)
      (by
        have heq : (fun k : ℤ => ∫⁻ t : AddCircle (2 : ℝ),
            ‖fourier (-n) t * (fourierEquiv2 f k * fourier k t)‖ₑ ∂haar2) =
            fun k => ENNReal.ofReal ‖fourierEquiv2 f k‖ := by
          ext k
          have hpt : (fun t : AddCircle (2 : ℝ) =>
              ‖fourier (-n) t * (fourierEquiv2 f k * fourier k t)‖ₑ) =
              fun _ => ENNReal.ofReal ‖fourierEquiv2 f k‖ := by
            ext t
            rw [← ofReal_norm]
            simp
          rw [hpt, lintegral_const, measure_univ, mul_one]
        rw [heq, ← ENNReal.ofReal_tsum_of_nonneg (fun k => norm_nonneg _) hs]
        exact ENNReal.ofReal_ne_top)]
    have hterm : ∀ k : ℤ,
        ∫ t : AddCircle (2 : ℝ), fourier (-n) t * (fourierEquiv2 f k * fourier k t) ∂haar2 =
          if k = n then fourierEquiv2 f n else 0 := by
      intro k
      have hcomm : (fun t : AddCircle (2 : ℝ) => fourier (-n) t * (fourierEquiv2 f k * fourier k t)) =
          fun t => fourierEquiv2 f k * (fourier (-n) t * fourier k t) := by ext t; ring
      rw [hcomm, integral_const_mul]
      have hfc_k : ∫ t : AddCircle (2 : ℝ), fourier (-n) t * fourier k t ∂haar2 =
          fourierCoeff (T := (2 : ℝ)) (fourier k) n := rfl
      rw [hfc_k, fourierCoeff_fourier]
      by_cases hk : k = n
      · subst hk; simp
      · simp [hk]
    simp_rw [hterm]
    rw [tsum_ite_eq]
  have hLp_eq : ContinuousMap.toLp (E := ℂ) 2 haar2 ℂ gC = f := by
    apply fourierEquiv2.injective; ext n
    rw [fourierEquiv2_apply, fourierCoeff_toLp, hfc n]
  exact (ContinuousMap.coeFn_toAEEqFun haar2 gC).symm.trans (by rw [← hLp_eq]; rfl)

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: `sum_inv_sq_add_pi_sq_le` at `λ = 1, N = 4` and `gagliardo_nirenberg_l1` on `0`. -/
example :
    (∑ k ∈ Finset.range 4, (1 : ℝ) / (1 ^ 2 + Real.pi ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2)) ≤ 1 / 2 ∧
    (∑' k : ℤ, ‖fourierEquiv2 (0 : Circle2L2) k‖) ≤
      Real.sqrt 2 * Real.sqrt ‖(0 : Circle2L2)‖ * Real.sqrt ‖weakDeriv 0 InH1.zero‖ :=
  ⟨by simpa using sum_inv_sq_add_pi_sq_le (lam := 1) one_pos 4,
   (gagliardo_nirenberg_l1 InH1.zero (by simp)).2⟩

end HardGapBarrier1.AdjointConservation
