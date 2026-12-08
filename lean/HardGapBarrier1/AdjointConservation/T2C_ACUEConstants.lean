/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import Foundations.LibGL2.GL2RealZetaAndPolyCert
import Foundations.LibD.BallQuadrature
import Mathlib.NumberTheory.LSeries.RiemannZeta

/-!
# Barrier 1 Section — Exact In-Kernel ACUE Constants (`T2C_ACUEConstants`)

100% Mathlib-only closed forms, telescoping series identities, and 128-bit `QL.Interval.Ball`
in-kernel certifications (`decide +kernel`) for the Barrier 1 ACUE constants (`standalone formalization`):
1. `cACUE_BH := Real.log 2 / Real.pi ^ 2 - 7 * realZeta 3 / (2 * Real.pi ^ 4)`:
   exact series evaluation `hasSum_cACUE_BH`, link `realZeta 3 = (riemannZeta 3).re`, and
   certified enclosure `0.027039 < cACUE_BH < 0.027040` (`0.027 < cACUE_BH < 0.0271`).
2. `cACUE_Sym3 := 1 / (4 * Real.pi) - 2 * Real.log 2 / Real.pi ^ 3`:
   exact partial-fraction telescoping `hasSum_cACUE_Sym3` and certified enclosure
   `0.034867 < cACUE_Sym3 < 0.034868` (`0.0348 < cACUE_Sym3 < 0.0349`).
3. Universal `j = 1` pair constant `cUnivACUE := (1 / Real.pi ^ 2) * (1 / 4 - 2 / Real.pi ^ 2) > 1 / 250`.
-/

set_option autoImplicit false

open scoped BigOperators Real
open Filter Topology MeasureTheory intervalIntegral QL.Interval
open Foundations.LibGL2 Foundations.LibD

namespace HardGapBarrier1.AdjointConservation

noncomputable section

/-! ## 1. Exact Definitions & Link to Mathlib's `riemannZeta 3` -/

/-- Exact Berry–Keating / Beurling–Hilbert ACUE constant `log 2 / π² - 7 ζ(3) / (2 π⁴)`. -/
def cACUE_BH : ℝ :=
  Real.log 2 / Real.pi ^ 2 - 7 * realZeta 3 / (2 * Real.pi ^ 4)

/-- Exact `Sym³` (`δ = 1/4`) ACUE constant `1 / (4 π) - 2 log 2 / π³`. -/
def cACUE_Sym3 : ℝ :=
  1 / (4 * Real.pi) - 2 * Real.log 2 / Real.pi ^ 3

/-- Universal positive Fejér-CUE pair constant `(1 / π²) * (1 / 4 - 2 / π²)`. -/
def cUnivACUE : ℝ :=
  (1 / Real.pi ^ 2) * (1 / 4 - 2 / Real.pi ^ 2)

/-- Identification of `LibGL2.realZeta 3` with `(riemannZeta 3).re`. -/
theorem realZeta_three_eq_riemannZeta_re : realZeta 3 = (riemannZeta 3).re := by
  have hz := zeta_eq_tsum_one_div_nat_add_one_cpow (s := (3 : ℂ)) (by norm_num)
  rw [hz]
  have hs_real : Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1) ^ 3) := by
    have h1 : Summable (fun n : ℕ => ((n : ℝ) ^ 3)⁻¹) := Real.summable_nat_pow_inv.mpr (by norm_num)
    exact ((summable_nat_add_iff 1).mpr h1).congr fun n => by simp [one_div]
  have hs_c : Summable (fun n : ℕ => (1 : ℂ) / ((n : ℂ) + 1) ^ (3 : ℂ)) := by
    refine (hs_real.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_).of_norm
    rw [norm_div, norm_one]
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hcpow : ((n : ℂ) + 1) ^ (3 : ℂ) = (((n : ℝ) + 1) ^ 3 : ℝ) := by
      have h3 : (3 : ℂ) = ((3 : ℕ) : ℂ) := by norm_num
      rw [h3, Complex.cpow_natCast]; push_cast; rfl
    rw [hcpow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hre : (∑' n : ℕ, (1 : ℂ) / ((n : ℂ) + 1) ^ (3 : ℂ)).re =
      ∑' n : ℕ, ((1 : ℂ) / ((n : ℂ) + 1) ^ (3 : ℂ)).re :=
    Complex.reCLM.map_tsum hs_c
  rw [hre]
  have hs0 : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 3) := by
    have h1 : Summable (fun n : ℕ => ((n : ℝ) ^ 3)⁻¹) := Real.summable_nat_pow_inv.mpr (by norm_num)
    exact h1.congr fun n => by simp [one_div]
  unfold realZeta
  rw [hs0.tsum_eq_zero_add]
  have h0 : (1 : ℝ) / ((0 : ℕ) : ℝ) ^ 3 = 0 := by norm_num
  rw [h0, zero_add]
  congr 1; ext n
  have h3 : (3 : ℂ) = ((3 : ℕ) : ℂ) := by norm_num
  rw [h3, Complex.cpow_natCast]
  have heq : (1 : ℂ) / ((n : ℂ) + 1) ^ (3 : ℕ) = (((1 : ℝ) / ((n : ℝ) + 1) ^ 3 : ℝ) : ℂ) := by
    push_cast; rfl
  rw [heq, Complex.ofReal_re]; push_cast; rfl

/-! ## 2. Exact Series Identities for `cACUE_BH` and `cACUE_Sym3` -/

/-- Alternating harmonic pair series: `∑_{j=0}^∞ (1 / (2j + 1) - 1 / (2j + 2)) = log 2`. -/
theorem hasSum_alt_harmonic_pair :
    HasSum (fun j : ℕ => (1 : ℝ) / (2 * (j : ℝ) + 1) - 1 / (2 * (j : ℝ) + 2)) (Real.log 2) := by
  have hnn : ∀ j : ℕ, 0 ≤ (1 : ℝ) / (2 * (j : ℝ) + 1) - 1 / (2 * (j : ℝ) + 2) := fun j =>
    sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) (by linarith))
  rw [hasSum_iff_tendsto_nat_of_nonneg hnn]
  have hpart : ∀ N : ℕ, ∑ j ∈ Finset.range N, ((1 : ℝ) / (2 * (j : ℝ) + 1) - 1 / (2 * (j : ℝ) + 2)) =
      Real.log 2 - ∫ t in (0 : ℝ)..1, t ^ (2 * N) / (1 + t) := by
    intro N
    have hint_log : ∫ t in (0 : ℝ)..1, (1 : ℝ) / (1 + t) = Real.log 2 := by
      have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun x => Real.log (1 + x)) ((1 : ℝ) / (1 + t)) t := by
        intro t ht
        rw [Set.uIcc_of_le zero_le_one] at ht
        have hpos : (0 : ℝ) < 1 + t := by linarith [ht.1]
        have h1 : HasDerivAt (fun x : ℝ => 1 + x) 1 t := by simpa using (hasDerivAt_id t).const_add 1
        simpa [one_div] using h1.log hpos.ne'
      have hcont : ContinuousOn (fun t : ℝ => (1 : ℝ) / (1 + t)) (Set.uIcc 0 1) :=
        continuousOn_const.div (continuous_const.add continuous_id).continuousOn fun t ht => by
          rw [Set.uIcc_of_le zero_le_one] at ht; exact ne_of_gt (by linarith [ht.1] : (0 : ℝ) < 1 + t)
      rw [integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable]
      norm_num
    have hcont_rem : ContinuousOn (fun t : ℝ => t ^ (2 * N) / (1 + t)) (Set.uIcc 0 1) :=
      (continuous_pow (2 * N)).continuousOn.div (continuous_const.add continuous_id).continuousOn fun t ht => by
        rw [Set.uIcc_of_le zero_le_one] at ht; exact ne_of_gt (by linarith [ht.1] : (0 : ℝ) < 1 + t)
    have hcont_inv : ContinuousOn (fun t : ℝ => (1 : ℝ) / (1 + t)) (Set.uIcc 0 1) :=
      continuousOn_const.div (continuous_const.add continuous_id).continuousOn fun t ht => by
        rw [Set.uIcc_of_le zero_le_one] at ht; exact ne_of_gt (by linarith [ht.1] : (0 : ℝ) < 1 + t)
    have hpoly : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        (1 : ℝ) / (1 + t) - t ^ (2 * N) / (1 + t) =
        ∑ j ∈ Finset.range N, (t ^ (2 * j) - t ^ (2 * j + 1)) := by
      intro t ht
      rw [Set.uIcc_of_le zero_le_one] at ht
      have h1t : (1 : ℝ) + t ≠ 0 := by linarith [ht.1]
      have hgeom : (1 + t) * ∑ j ∈ Finset.range N, (t ^ (2 * j) - t ^ (2 * j + 1)) = 1 - t ^ (2 * N) := by
        rw [Finset.mul_sum]
        have hstep : ∀ j : ℕ, (1 + t) * (t ^ (2 * j) - t ^ (2 * j + 1)) =
            t ^ (2 * j) - t ^ (2 * (j + 1)) := fun j => by ring
        simp_rw [hstep]
        have htele := Finset.sum_range_sub' (fun j : ℕ => t ^ (2 * j)) N
        simpa using htele
      field_simp [h1t]; linarith
    have hint_eq : ∫ t in (0 : ℝ)..1, ((1 : ℝ) / (1 + t) - t ^ (2 * N) / (1 + t)) =
        ∑ j ∈ Finset.range N, ((1 : ℝ) / (2 * (j : ℝ) + 1) - 1 / (2 * (j : ℝ) + 2)) := by
      rw [integral_congr hpoly, intervalIntegral.integral_finsetSum
        (f := fun j t => t ^ (2 * j) - t ^ (2 * j + 1)) fun j _ =>
        ((continuous_pow (2 * j)).sub (continuous_pow (2 * j + 1))).intervalIntegrable 0 1]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_sub ((continuous_pow (2 * j)).intervalIntegrable 0 1)
        ((continuous_pow (2 * j + 1)).intervalIntegrable 0 1), integral_pow, integral_pow]
      simp; ring
    rw [← hint_eq, integral_sub hcont_inv.intervalIntegrable hcont_rem.intervalIntegrable, hint_log]
  simp_rw [hpart]
  have hrem_tend : Tendsto (fun N : ℕ => ∫ t in (0 : ℝ)..1, t ^ (2 * N) / (1 + t)) atTop (𝓝 0) := by
    refine squeeze_zero (fun N => integral_nonneg zero_le_one fun t ht => by
      have : 0 ≤ t := ht.1; positivity)
      (fun N => ?_)
      (show Tendsto (fun N : ℕ => (1 : ℝ) / (2 * (N : ℝ) + 1)) atTop (𝓝 0) by
        have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
          (tendsto_atTop_mono (fun n : ℕ => show n ≤ 2 * n by omega) tendsto_id)
        exact h.congr fun n => by simp [Function.comp_apply])
    have hcont_rem : ContinuousOn (fun t : ℝ => t ^ (2 * N) / (1 + t)) (Set.uIcc 0 1) :=
      (continuous_pow (2 * N)).continuousOn.div (continuous_const.add continuous_id).continuousOn fun t ht => by
        rw [Set.uIcc_of_le zero_le_one] at ht; exact ne_of_gt (by linarith [ht.1] : (0 : ℝ) < 1 + t)
    calc
      ∫ t in (0 : ℝ)..1, t ^ (2 * N) / (1 + t)
          ≤ ∫ t in (0 : ℝ)..1, t ^ (2 * N) :=
            integral_mono_on zero_le_one hcont_rem.intervalIntegrable
              ((continuous_pow (2 * N)).intervalIntegrable 0 1) fun t ht =>
                div_le_self (pow_nonneg ht.1 _) (by linarith [ht.1])
      _ = 1 / (2 * (N : ℝ) + 1) := by
            rw [integral_pow]; simp
  simpa [sub_zero] using tendsto_const_nhds.sub hrem_tend

/-- Odd inverse cubes sum: `∑_{j=0}^∞ 1 / (2j + 1)³ = (7 / 8) * realZeta 3`. -/
theorem hasSum_inv_odd_cube :
    HasSum (fun j : ℕ => (1 : ℝ) / (2 * (j : ℝ) + 1) ^ 3) ((7 / 8 : ℝ) * realZeta 3) := by
  have hs : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 3) :=
    (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 3)).congr fun n => by simp [one_div]
  have hs_even : Summable (fun j : ℕ => (1 : ℝ) / ((2 * j : ℕ) : ℝ) ^ 3) :=
    hs.comp_injective (fun a b h => by omega)
  have hs_odd : Summable (fun j : ℕ => (1 : ℝ) / ((2 * j + 1 : ℕ) : ℝ) ^ 3) :=
    hs.comp_injective (fun a b h => by omega)
  have hsplit : ∑' j : ℕ, (1 : ℝ) / ((2 * j : ℕ) : ℝ) ^ 3 +
      ∑' j : ℕ, (1 : ℝ) / ((2 * j + 1 : ℕ) : ℝ) ^ 3 = realZeta 3 :=
    tsum_even_add_odd (f := fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 3) hs_even hs_odd
  have heven_eq : ∑' j : ℕ, (1 : ℝ) / ((2 * j : ℕ) : ℝ) ^ 3 = (1 / 8 : ℝ) * realZeta 3 := by
    unfold realZeta; rw [← tsum_mul_left]; congr 1; ext j; push_cast; ring
  have hodd_eq : ∑' j : ℕ, (1 : ℝ) / (2 * (j : ℝ) + 1) ^ 3 = (7 / 8 : ℝ) * realZeta 3 := by
    have h1 : ∑' j : ℕ, (1 : ℝ) / ((2 * j + 1 : ℕ) : ℝ) ^ 3 =
        ∑' j : ℕ, (1 : ℝ) / (2 * (j : ℝ) + 1) ^ 3 := by
      congr 1; ext j; push_cast; rfl
    linarith
  rw [← hodd_eq]
  exact (hs_odd.congr fun j => by push_cast; rfl).hasSum

/-- Exact BH (`δ → 0`) Fejér-CUE pair series identity. -/
theorem hasSum_cACUE_BH :
    HasSum (fun j : ℕ => (2 / Real.pi ^ 2) *
      ((1 / 2) * (1 / (2 * (j : ℝ) + 1) - 1 / (2 * (j : ℝ) + 2)) -
        (2 / Real.pi ^ 2) * (1 / (2 * (j : ℝ) + 1) ^ 3))) cACUE_BH := by
  have h := ((hasSum_alt_harmonic_pair.mul_left (1 / 2 : ℝ)).sub
    (hasSum_inv_odd_cube.mul_left (2 / Real.pi ^ 2))).mul_left (2 / Real.pi ^ 2)
  have hval : (2 / Real.pi ^ 2) * ((1 / 2) * Real.log 2 - (2 / Real.pi ^ 2) * ((7 / 8) * realZeta 3)) =
      cACUE_BH := by
    unfold cACUE_BH; field_simp [Real.pi_pos.ne']; ring
  rwa [hval] at h

/-- Exact `Sym³` main partial-fraction pair series: `∑ (o/(o² - 1/4) - e/(e² - 1/4)) = 1`. -/
theorem hasSum_sym3_main_pair :
    HasSum (fun j : ℕ =>
      (2 * (j : ℝ) + 1) / ((2 * (j : ℝ) + 1) ^ 2 - 1 / 4) -
      (2 * (j : ℝ) + 2) / ((2 * (j : ℝ) + 2) ^ 2 - 1 / 4)) 1 := by
  have hpf : ∀ j : ℕ,
      (2 * (j : ℝ) + 1) / ((2 * (j : ℝ) + 1) ^ 2 - 1 / 4) -
      (2 * (j : ℝ) + 2) / ((2 * (j : ℝ) + 2) ^ 2 - 1 / 4) =
      (1 / 2) * (1 / (2 * (j : ℝ) + 1 / 2) - 1 / (2 * ((j + 1 : ℕ) : ℝ) + 1 / 2)) := by
    intro j
    rw [show (2 * (j : ℝ) + 1) ^ 2 - 1 / 4 = (4 * (j : ℝ) + 1) * (4 * (j : ℝ) + 3) / 4 by ring,
      show (2 * (j : ℝ) + 2) ^ 2 - 1 / 4 = (4 * (j : ℝ) + 3) * (4 * (j : ℝ) + 5) / 4 by ring,
      Nat.cast_add, Nat.cast_one]
    have h1 : (4 * (j : ℝ) + 1 : ℝ) ≠ 0 := by positivity
    have h2 : (4 * (j : ℝ) + 3 : ℝ) ≠ 0 := by positivity
    have h3 : (4 * (j : ℝ) + 5 : ℝ) ≠ 0 := by positivity
    have h4 : (2 * (j : ℝ) + 1 / 2 : ℝ) ≠ 0 := by positivity
    have h5 : (2 * ((j : ℝ) + 1) + 1 / 2 : ℝ) ≠ 0 := by positivity
    field_simp [h1, h2, h3, h4, h5]; ring
  simp_rw [hpf]
  have hnn : ∀ j : ℕ, 0 ≤ (1 / 2 : ℝ) * (1 / (2 * (j : ℝ) + 1 / 2) - 1 / (2 * ((j + 1 : ℕ) : ℝ) + 1 / 2)) :=
    fun j => mul_nonneg (by norm_num) (sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)))
  rw [hasSum_iff_tendsto_nat_of_nonneg hnn]
  have hsum : ∀ N : ℕ, ∑ j ∈ Finset.range N,
      (1 / 2 : ℝ) * (1 / (2 * (j : ℝ) + 1 / 2) - 1 / (2 * ((j + 1 : ℕ) : ℝ) + 1 / 2)) =
      1 - (1 / 2) * (1 / (2 * (N : ℝ) + 1 / 2)) := by
    intro N
    rw [← Finset.mul_sum, Finset.sum_range_sub' (fun j : ℕ => (1 : ℝ) / (2 * (j : ℝ) + 1 / 2)) N]
    norm_num; ring
  simp_rw [hsum]
  have htend : Tendsto (fun N : ℕ => (1 : ℝ) / (2 * (N : ℝ) + 1 / 2)) atTop (𝓝 0) := by
    have h2 : Tendsto (fun N : ℕ => (2 : ℝ) * ((1 : ℝ) / ((N : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
    refine squeeze_zero (fun N => by positivity) (fun N => ?_) h2
    rw [show (2 : ℝ) * (1 / ((N : ℝ) + 1)) = 1 / (((N : ℝ) + 1) / 2) by ring]
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have h0 : Tendsto (fun N : ℕ => (1 : ℝ) - (1 / 2) * (1 / (2 * (N : ℝ) + 1 / 2))) atTop
      (𝓝 (1 - (1 / 2) * 0)) := tendsto_const_nhds.sub (htend.const_mul (1 / 2 : ℝ))
  simpa using h0

/-- Exact `Sym³` odd-mode correction sum: `∑ 1 / (o (o² - 1/4)) = 2 log 2`. -/
theorem hasSum_sym3_corr_term :
    HasSum (fun j : ℕ => (1 : ℝ) / ((2 * (j : ℝ) + 1) * ((2 * (j : ℝ) + 1) ^ 2 - 1 / 4)))
      (2 * Real.log 2) := by
  let a : ℕ → ℝ := fun k => (1 : ℝ) / (2 * (k : ℝ) + 1) - 1 / (2 * (k : ℝ) + 2)
  have ha : HasSum a (Real.log 2) := hasSum_alt_harmonic_pair
  have ha_even : Summable (fun j : ℕ => a (2 * j)) :=
    ha.summable.comp_injective (fun x y h => by omega)
  have ha_odd : Summable (fun j : ℕ => a (2 * j + 1)) :=
    ha.summable.comp_injective (fun x y h => by omega)
  have hpair : HasSum (fun j : ℕ => a (2 * j) + a (2 * j + 1)) (Real.log 2) := by
    have hsum : ∑' j : ℕ, (a (2 * j) + a (2 * j + 1)) = Real.log 2 := by
      rw [ha_even.tsum_add ha_odd, tsum_even_add_odd ha_even ha_odd, ha.tsum_eq]
    rw [← hsum]; exact (ha_even.add ha_odd).hasSum
  have hcomb := (hpair.sub (ha.mul_left (1 / 2 : ℝ))).mul_left 4
  have hterm : (fun j : ℕ => 4 * (a (2 * j) + a (2 * j + 1) - (1 / 2) * a j)) =
      fun j : ℕ => (1 : ℝ) / ((2 * (j : ℝ) + 1) * ((2 * (j : ℝ) + 1) ^ 2 - 1 / 4)) := by
    ext j
    simp only [a, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
    rw [show (2 * (j : ℝ) + 1) ^ 2 - 1 / 4 = (4 * (j : ℝ) + 1) * (4 * (j : ℝ) + 3) / 4 by ring]
    have h1 : 2 * (j : ℝ) + 1 ≠ 0 := by positivity
    have h2 : 2 * (j : ℝ) + 2 ≠ 0 := by positivity
    have h3 : 2 * (2 * (j : ℝ)) + 1 ≠ 0 := by positivity
    have h4 : 2 * (2 * (j : ℝ)) + 2 ≠ 0 := by positivity
    have h5 : 2 * (2 * (j : ℝ) + 1) + 1 ≠ 0 := by positivity
    have h6 : 2 * (2 * (j : ℝ) + 1) + 2 ≠ 0 := by positivity
    have h7 : 4 * (j : ℝ) + 1 ≠ 0 := by positivity
    have h8 : 4 * (j : ℝ) + 3 ≠ 0 := by positivity
    field_simp [h1, h2, h3, h4, h5, h6, h7, h8]; ring
  rw [hterm] at hcomb
  convert hcomb using 1; ring

/-- Exact `Sym³` (`δ = 1/4`) Fejér-CUE pair series identity. -/
theorem hasSum_cACUE_Sym3 :
    HasSum (fun j : ℕ => (1 / (2 * Real.pi)) *
      ((1 / 2) * ((2 * (j : ℝ) + 1) / ((2 * (j : ℝ) + 1) ^ 2 - 1 / 4) -
          (2 * (j : ℝ) + 2) / ((2 * (j : ℝ) + 2) ^ 2 - 1 / 4)) -
        (2 / Real.pi ^ 2) * (1 / ((2 * (j : ℝ) + 1) * ((2 * (j : ℝ) + 1) ^ 2 - 1 / 4)))))
      cACUE_Sym3 := by
  have h := ((hasSum_sym3_main_pair.mul_left (1 / 2 : ℝ)).sub
    (hasSum_sym3_corr_term.mul_left (2 / Real.pi ^ 2))).mul_left (1 / (2 * Real.pi))
  have hval : (1 / (2 * Real.pi)) * ((1 / 2) * 1 - (2 / Real.pi ^ 2) * (2 * Real.log 2)) =
      cACUE_Sym3 := by
    unfold cACUE_Sym3; field_simp [Real.pi_pos.ne']; ring
  rwa [hval] at h

/-! ## 3. Exact In-Kernel 128-bit `Ball` Certifications (`decide +kernel`) -/

/-- 128-bit `Ball` enclosure of `realZeta 3` reused directly from `LibGL2.zetaThree_real_enclosure`. -/
def ballZeta3 : Ball :=
  ballOfIccFrac 12020569025 12020569045 10000000000

lemma mem_ballZeta3 : realZeta 3 ∈ ballZeta3 := by
  have ⟨hlo, hhi⟩ := zetaThree_real_enclosure
  refine mem_ballOfIccFrac (by norm_num) ?_
  constructor
  · exact le_trans (by norm_num) hlo.le
  · exact le_trans hhi.le (by norm_num)

/-- 128-bit `Ball` enclosure of `cACUE_BH`. -/
def ballACUE_BH : Ball :=
  (Ball.ln2.div (Ball.pi.pow 2)).sub
    (((Ball.ofNat 7).mul ballZeta3).div ((Ball.ofNat 2).mul (Ball.pi.pow 4)))

lemma mem_ballACUE_BH : cACUE_BH ∈ ballACUE_BH := by
  unfold cACUE_BH ballACUE_BH
  exact Ball.mem_sub
    (Ball.mem_div Ball.mem_ln2 (Ball.mem_pow Ball.mem_pi 2))
    (Ball.mem_div (Ball.mem_mul (by simpa using Ball.mem_ofNat 7) mem_ballZeta3)
      (Ball.mem_mul (by simpa using Ball.mem_ofNat 2) (Ball.mem_pow Ball.mem_pi 4)))

/-- In-kernel certified tight enclosure `0.027039 < cACUE_BH < 0.027040`. -/
theorem cACUE_BH_enclosure :
    (27039 : ℝ) / 1000000 < cACUE_BH ∧ cACUE_BH < (27040 : ℝ) / 1000000 := by
  have hlo : ((270391 : ℤ) : ℝ) / (10000000 : ℕ) ≤ cACUE_BH :=
    frac_le_of_ballGeFrac (by norm_num) mem_ballACUE_BH (by decide +kernel)
  have hhi : cACUE_BH ≤ ((270399 : ℤ) : ℝ) / (10000000 : ℕ) :=
    le_frac_of_ballLeFrac (by norm_num) mem_ballACUE_BH (by decide +kernel)
  constructor <;> push_cast at hlo hhi <;> linarith

theorem cACUE_BH_bounds : (27 : ℝ) / 1000 < cACUE_BH ∧ cACUE_BH < (271 : ℝ) / 10000 := by
  have ⟨h1, h2⟩ := cACUE_BH_enclosure; constructor <;> linarith

/-- 128-bit `Ball` enclosure of `cACUE_Sym3`. -/
def ballACUE_Sym3 : Ball :=
  (Ball.one.div ((Ball.ofNat 4).mul Ball.pi)).sub
    (((Ball.ofNat 2).mul Ball.ln2).div (Ball.pi.pow 3))

lemma mem_ballACUE_Sym3 : cACUE_Sym3 ∈ ballACUE_Sym3 := by
  unfold cACUE_Sym3 ballACUE_Sym3
  exact Ball.mem_sub
    (Ball.mem_div Ball.mem_one (Ball.mem_mul (by simpa using Ball.mem_ofNat 4) Ball.mem_pi))
    (Ball.mem_div (Ball.mem_mul (by simpa using Ball.mem_ofNat 2) Ball.mem_ln2)
      (Ball.mem_pow Ball.mem_pi 3))

/-- In-kernel certified tight enclosure `0.034867 < cACUE_Sym3 < 0.034868`. -/
theorem cACUE_Sym3_enclosure :
    (34867 : ℝ) / 1000000 < cACUE_Sym3 ∧ cACUE_Sym3 < (34868 : ℝ) / 1000000 := by
  have hlo : ((348671 : ℤ) : ℝ) / (10000000 : ℕ) ≤ cACUE_Sym3 :=
    frac_le_of_ballGeFrac (by norm_num) mem_ballACUE_Sym3 (by decide +kernel)
  have hhi : cACUE_Sym3 ≤ ((348679 : ℤ) : ℝ) / (10000000 : ℕ) :=
    le_frac_of_ballLeFrac (by norm_num) mem_ballACUE_Sym3 (by decide +kernel)
  constructor <;> push_cast at hlo hhi <;> linarith

theorem cACUE_Sym3_bounds : (348 : ℝ) / 10000 < cACUE_Sym3 ∧ cACUE_Sym3 < (349 : ℝ) / 10000 := by
  have ⟨h1, h2⟩ := cACUE_Sym3_enclosure; constructor <;> linarith

/-- 128-bit `Ball` enclosure of `cUnivACUE`. -/
def ballUnivACUE : Ball :=
  (Ball.one.div (Ball.pi.pow 2)).mul
    ((Ball.ofFrac 1 4).sub ((Ball.ofNat 2).div (Ball.pi.pow 2)))

lemma mem_ballUnivACUE : cUnivACUE ∈ ballUnivACUE := by
  unfold cUnivACUE ballUnivACUE
  exact Ball.mem_mul
    (Ball.mem_div Ball.mem_one (Ball.mem_pow Ball.mem_pi 2))
    (Ball.mem_sub (by simpa using Ball.mem_ofFrac 1 4)
      (Ball.mem_div (by simpa using Ball.mem_ofNat 2) (Ball.mem_pow Ball.mem_pi 2)))

/-- Certified universal lower bound `1 / 250 < cUnivACUE` (`cUnivACUE ≈ 0.004798`). -/
theorem cUnivACUE_gt : (1 : ℝ) / 250 < cUnivACUE := by
  have hlo : ((47 : ℤ) : ℝ) / (10000 : ℕ) ≤ cUnivACUE :=
    frac_le_of_ballGeFrac (by norm_num) mem_ballUnivACUE (by decide +kernel)
  push_cast at hlo; linarith

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: in-kernel certified enclosures for `cACUE_BH`, `cACUE_Sym3`, and `cUnivACUE`. -/
example :
    (27 : ℝ) / 1000 < cACUE_BH ∧ cACUE_BH < (271 : ℝ) / 10000 ∧
    (348 : ℝ) / 10000 < cACUE_Sym3 ∧ cACUE_Sym3 < (349 : ℝ) / 10000 ∧
    (1 : ℝ) / 250 < cUnivACUE :=
  ⟨cACUE_BH_bounds.1, cACUE_BH_bounds.2, cACUE_Sym3_bounds.1, cACUE_Sym3_bounds.2, cUnivACUE_gt⟩

end HardGapBarrier1.AdjointConservation
