/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
/-
Foundations of `Lib-GL2` (`standalone formalization`, M4 — Real Zeta Values, Euler Products,
In-Kernel `ζ(3)` Enclosure, `List ℤ` Polynomial Certificates & Bernoulli Tail Sandwich):
Provides the reusable analytic & in-kernel certification engine for `GL2Sym2Moments.lean`:
1. `realZeta k = ∑' n, 1/n^k`, closed forms `ζ(2) = π²/6`, `ζ(4) = π⁴/90`, `ζ(6) = π⁶/945`,
   and real Euler product `realZeta_hasProd`.
2. `tsum_inv_pow5_tail_le` (`∑_{n ≥ N+1} 1/n⁵ ≤ 1/(4 N⁴)`), 2-term shifted telescope
   `realZeta_three_telescope_bounds`, and 128-bit `QL.Interval.Ball` `zetaThree_real_enclosure`
   (`12020569025 / 10¹⁰ < realZeta 3 < 12020569045 / 10¹⁰`, certified via depth-6 binary-tree
   `partialZeta3Tree` at `N = 64` + `decide +kernel`).
3. Kernel-verified `List ℤ` polynomial certificate mini-engine (`evalPoly_nonneg_of_tailCert`).
4. Bernoulli finite-product lower bound `one_sub_sum_le_prod_one_sub` and generic Euler-product
   tail sandwich `euler_product_sandwich_of_rem` at prime cutoff `P = 101` (`26` primes).
-/
import FormalMath.Num.Interval.Functions
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.ZetaValues

set_option autoImplicit false

namespace Foundations.LibGL2

open Filter Finset Topology QL.Interval
open scoped Real BigOperators

/-! ## 1. Real Zeta Values & Real Euler Product -/

/-- Real Riemann zeta value `realZeta k = ∑'_{n : ℕ} 1 / n^k`. -/
noncomputable def realZeta (k : ℕ) : ℝ :=
  ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ k

lemma realZeta_two : realZeta 2 = π ^ 2 / 6 := hasSum_zeta_two.tsum_eq

lemma realZeta_four : realZeta 4 = π ^ 4 / 90 := hasSum_zeta_four.tsum_eq

lemma realZeta_six : realZeta 6 = π ^ 6 / 945 := by
  have h := hasSum_zeta_nat (k := 3) (by decide)
  have hB5 : bernoulli' 5 = 0 := bernoulli'_eq_zero_of_odd (by decide) (by decide)
  have hB6' : bernoulli' 6 = 1 / 42 := by
    rw [bernoulli'_def]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      bernoulli'_zero, bernoulli'_one, bernoulli'_two, bernoulli'_three, bernoulli'_four, hB5]
    norm_num [Nat.choose]
  have hB : bernoulli 6 = (1 : ℚ) / 42 := by
    have := bernoulli'_eq_bernoulli 6
    rw [hB6'] at this; norm_num at this; linarith
  rw [show 2 * 3 = 6 by rfl] at h
  have hval : (-1 : ℝ) ^ (3 + 1) * (2 : ℝ) ^ (6 - 1) * π ^ 6 * (bernoulli 6 : ℝ) / (Nat.factorial 6 : ℝ) =
      π ^ 6 / 945 := by
    rw [hB]; push_cast [Nat.factorial]; ring
  rw [hval] at h
  exact h.tsum_eq

lemma realZeta_pos {k : ℕ} (hk : 2 ≤ k) : 0 < realZeta k := by
  have hsum : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ k) :=
    Real.summable_one_div_nat_pow.mpr (by omega)
  have h1 : (1 : ℝ) / ((1 : ℕ) : ℝ) ^ k ≤ realZeta k :=
    hsum.le_tsum 1 fun n _ => by positivity
  linarith [show (1 : ℝ) / ((1 : ℕ) : ℝ) ^ k = 1 by norm_num]

/-- **Real Euler Product (`k ≥ 2`):** `HasProd (fun p : Nat.Primes => (1 - (1 / p)^k)⁻¹) (realZeta k)`. -/
theorem realZeta_hasProd {k : ℕ} (hk : 2 ≤ k) :
    HasProd (fun p : Nat.Primes => (1 - ((1 : ℝ) / (p : ℕ)) ^ k)⁻¹) (realZeta k) := by
  let f : ℕ →*₀ ℝ :=
    { toFun := fun n => (1 : ℝ) / (n : ℝ) ^ k
      map_zero' := by simp [zero_pow (by omega : k ≠ 0)]
      map_one' := by simp
      map_mul' := fun m n => by push_cast; rw [mul_pow]; ring }
  have hsum : Summable (fun n : ℕ => ‖f n‖) :=
    (Real.summable_one_div_nat_pow.mpr (show 1 < k by omega)).congr fun n => by simp [f]
  have hp := EulerProduct.eulerProduct_completely_multiplicative_hasProd hsum
  have hpt : (fun p : Nat.Primes => (1 - f p)⁻¹) = (fun p : Nat.Primes => (1 - ((1 : ℝ) / (p : ℕ)) ^ k)⁻¹) := by
    ext p; simp only [f, one_div, inv_pow]
    rfl
  rw [hpt] at hp
  exact hp

/-! ## 2. Telescoping Tail Bounds & In-Kernel 128-Bit `ζ(3)` Enclosure -/

/-- Telescoping tail bound `∑'_{m : ℕ} 1 / (m + N + 1)^5 ≤ 1 / (4 * N^4)` for `N ≥ 1`. -/
lemma tsum_inv_pow5_tail_le {N : ℕ} (hN : 1 ≤ N) :
    ∑' m : ℕ, (1 : ℝ) / ((m + (N + 1) : ℕ) : ℝ) ^ 5 ≤ 1 / (4 * (N : ℝ) ^ 4) := by
  have hterm : ∀ m : ℕ, (1 : ℝ) / ((m + (N + 1) : ℕ) : ℝ) ^ 5 ≤
      (1 / (4 * ((m + N : ℕ) : ℝ) ^ 4)) - (1 / (4 * ((m + 1 + N : ℕ) : ℝ) ^ 4)) := fun m => by
    have hn1 : (1 : ℝ) ≤ ((m + N : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ m + N by omega)
    set n : ℝ := ((m + N : ℕ) : ℝ)
    have h1 : ((m + (N + 1) : ℕ) : ℝ) = n + 1 := by simp only [n]; push_cast; ring
    have h2 : ((m + 1 + N : ℕ) : ℝ) = n + 1 := by simp only [n]; push_cast; ring
    rw [h1, h2, div_sub_div _ _ (by positivity) (by positivity),
      div_le_div_iff₀ (by positivity) (by positivity)]
    have hdiff : (1 * (4 * (n + 1) ^ 4) - 4 * n ^ 4 * 1) * (n + 1) ^ 5 -
        1 * (4 * n ^ 4 * (4 * (n + 1) ^ 4)) =
        4 * (n + 1) ^ 4 * (10 * n ^ 3 + 10 * n ^ 2 + 5 * n + 1) := by ring
    have hpos_rhs : (0 : ℝ) ≤ 4 * (n + 1) ^ 4 * (10 * n ^ 3 + 10 * n ^ 2 + 5 * n + 1) := by positivity
    linarith
  have hs1 : Summable (fun m : ℕ => (1 : ℝ) / ((m + (N + 1) : ℕ) : ℝ) ^ 5) :=
    (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 5)).comp_injective (add_left_injective (N + 1))
  let g : ℕ → ℝ := fun m => 1 / (4 * ((m + N : ℕ) : ℝ) ^ 4)
  have hg_lim : Tendsto g atTop (nhds 0) := by
    have h1 : Tendsto (fun m : ℕ => ((m + N : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat N)
    have hpow : Tendsto (fun m : ℕ => ((m + N : ℕ) : ℝ) ^ 4) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 4 ≠ 0)).comp h1
    simpa [g] using (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
      ((tendsto_const_nhds (x := (4 : ℝ))).pos_mul_atTop (by norm_num) hpow)
  have htel : HasSum (fun m : ℕ => g m - g (m + 1)) (g 0) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun m => by
      dsimp only [g]; apply sub_nonneg.mpr
      have hle : ((m + N : ℕ) : ℝ) ≤ ((m + 1 + N : ℕ) : ℝ) := by exact_mod_cast (show m + N ≤ m + 1 + N by omega)
      have hpos : (0 : ℝ) < ((m + N : ℕ) : ℝ) := by exact_mod_cast (show 0 < m + N by omega)
      gcongr)]
    have hpart : ∀ k : ℕ, ∑ i ∈ Finset.range k, (g i - g (i + 1)) = g 0 - g k := fun k => by
      induction k with | zero => simp | succ k ih => rw [Finset.sum_range_succ, ih]; ring
    simp_rw [hpart]; simpa using tendsto_const_nhds.sub hg_lim
  have hle := hs1.tsum_le_tsum hterm htel.summable
  rw [htel.tsum_eq] at hle; simpa [g] using hle

/-- 2-term shifted telescoping enclosure for `realZeta 3` at cutoff `N ≥ 2`. -/
lemma realZeta_three_telescope_bounds {N : ℕ} (hN : 2 ≤ N) :
    (∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ) ^ 3) +
      1 / (2 * (N : ℝ) * ((N : ℝ) + 1)) -
      1 / (4 * ((N : ℝ) - 1) * (N : ℝ) * ((N : ℝ) + 1) * ((N : ℝ) + 2)) ≤ realZeta 3
    ∧ realZeta 3 ≤
      (∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ) ^ 3) +
      1 / (2 * (N : ℝ) * ((N : ℝ) + 1)) -
      1 / (4 * (N : ℝ) * ((N : ℝ) + 1) * ((N : ℝ) + 2) * ((N : ℝ) + 3)) := by
  have hs3 : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 3) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 3)
  have hsplit : realZeta 3 = (∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ) ^ 3) +
      ∑' m : ℕ, (1 : ℝ) / ((m + (N + 1) : ℕ) : ℝ) ^ 3 := by
    rw [realZeta, ← hs3.sum_add_tsum_nat_add (N + 1)]
    congr 1
    rw [Finset.range_eq_Ico, show Finset.Ico 0 (N + 1) = insert 0 (Finset.Icc 1 N) by
      ext k; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_Icc]; omega,
      Finset.sum_insert (by simp)]
    simp
  rw [hsplit]
  let a : ℕ → ℝ := fun m => 1 / (2 * ((m + N : ℕ) : ℝ) * ((m + N + 1 : ℕ) : ℝ))
  let b : ℕ → ℝ := fun m =>
    1 / (4 * ((m + N - 1 : ℕ) : ℝ) * ((m + N : ℕ) : ℝ) * ((m + N + 1 : ℕ) : ℝ) * ((m + N + 2 : ℕ) : ℝ))
  have ha_tel : HasSum (fun m : ℕ => a m - a (m + 1)) (a 0) := by
    have hlim : Tendsto a atTop (nhds 0) := by
      have h1 : Tendsto (fun m : ℕ => ((m + N : ℕ) : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat N)
      have h2 : Tendsto (fun m : ℕ => ((m + N + 1 : ℕ) : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat (N + 1))
      simpa [a, mul_assoc] using (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        ((tendsto_const_nhds (x := (2 : ℝ))).pos_mul_atTop (by norm_num) (h1.atTop_mul_atTop₀ h2))
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun m => by
      dsimp only [a]; apply sub_nonneg.mpr
      have hpos : (0 : ℝ) < ((m + N : ℕ) : ℝ) := by exact_mod_cast (show 0 < m + N by omega)
      have hle1 : ((m + N : ℕ) : ℝ) ≤ ((m + 1 + N : ℕ) : ℝ) := by exact_mod_cast (show m + N ≤ m + 1 + N by omega)
      have hle2 : ((m + N + 1 : ℕ) : ℝ) ≤ ((m + 1 + N + 1 : ℕ) : ℝ) := by
        exact_mod_cast (show m + N + 1 ≤ m + 1 + N + 1 by omega)
      gcongr)]
    have hpart : ∀ k : ℕ, ∑ i ∈ Finset.range k, (a i - a (i + 1)) = a 0 - a k := fun k => by
      induction k with | zero => simp | succ k ih => rw [Finset.sum_range_succ, ih]; ring
    simp_rw [hpart]; simpa using tendsto_const_nhds.sub hlim
  have hb_tel : HasSum (fun m : ℕ => b m - b (m + 1)) (b 0) := by
    have hlim : Tendsto b atTop (nhds 0) := by
      have hnat : Tendsto (fun m : ℕ => m + N - 1) atTop atTop :=
        tendsto_atTop_atTop.mpr fun k => ⟨k, fun m hm => by omega⟩
      have h1 : Tendsto (fun m : ℕ => ((m + N - 1 : ℕ) : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp hnat
      refine squeeze_zero (fun m => by dsimp only [b]; positivity) (fun m => ?_)
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop h1)
      dsimp only [b]
      have h1' : (1 : ℝ) ≤ ((m + N - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ m + N - 1 by omega)
      have h2' : (1 : ℝ) ≤ ((m + N : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ m + N by omega)
      have h3' : (1 : ℝ) ≤ ((m + N + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ m + N + 1 by omega)
      have h4' : (1 : ℝ) ≤ ((m + N + 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ m + N + 2 by omega)
      apply div_le_div_of_nonneg_left zero_le_one (by positivity)
      have hprod : (1 : ℝ) ≤ ((m + N : ℕ) : ℝ) * ((m + N + 1 : ℕ) : ℝ) * ((m + N + 2 : ℕ) : ℝ) := by
        nlinarith [mul_le_mul h2' h3' zero_le_one (by linarith)]
      nlinarith
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun m => by
      dsimp only [b]; apply sub_nonneg.mpr
      have hpos : (0 : ℝ) < ((m + N - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < m + N - 1 by omega)
      have h1' : ((m + N - 1 : ℕ) : ℝ) ≤ ((m + 1 + N - 1 : ℕ) : ℝ) := by exact_mod_cast (show m + N - 1 ≤ m + 1 + N - 1 by omega)
      have h2' : ((m + N : ℕ) : ℝ) ≤ ((m + 1 + N : ℕ) : ℝ) := by exact_mod_cast (show m + N ≤ m + 1 + N by omega)
      have h3' : ((m + N + 1 : ℕ) : ℝ) ≤ ((m + 1 + N + 1 : ℕ) : ℝ) := by exact_mod_cast (show m + N + 1 ≤ m + 1 + N + 1 by omega)
      have h4' : ((m + N + 2 : ℕ) : ℝ) ≤ ((m + 1 + N + 2 : ℕ) : ℝ) := by exact_mod_cast (show m + N + 2 ≤ m + 1 + N + 2 by omega)
      gcongr)]
    have hpart : ∀ k : ℕ, ∑ i ∈ Finset.range k, (b i - b (i + 1)) = b 0 - b k := fun k => by
      induction k with | zero => simp | succ k ih => rw [Finset.sum_range_succ, ih]; ring
    simp_rw [hpart]; simpa using tendsto_const_nhds.sub hlim
  have hpt : ∀ m : ℕ,
      (a m - a (m + 1)) - (b m - b (m + 1)) ≤ (1 : ℝ) / ((m + (N + 1) : ℕ) : ℝ) ^ 3 ∧
      (1 : ℝ) / ((m + (N + 1) : ℕ) : ℝ) ^ 3 ≤ (a m - a (m + 1)) - (b (m + 1) - b (m + 2)) := fun m => by
    have hk3 : (3 : ℝ) ≤ ((m + N + 1 : ℕ) : ℝ) := by exact_mod_cast (show 3 ≤ m + N + 1 by omega)
    set k : ℝ := ((m + N + 1 : ℕ) : ℝ)
    have h0 : ((m + (N + 1) : ℕ) : ℝ) = k := by simp only [k]; push_cast; ring
    have hm1 : ((m + N : ℕ) : ℝ) = k - 1 := by simp only [k]; push_cast; ring
    have hm2 : ((m + N - 1 : ℕ) : ℝ) = k - 2 := by
      have hsub : ((m + N - 1 : ℕ) : ℝ) + 2 = ((m + N + 1 : ℕ) : ℝ) := by
        exact_mod_cast (show m + N - 1 + 2 = m + N + 1 by omega)
      linarith
    have hp1 : ((m + N + 2 : ℕ) : ℝ) = k + 1 := by simp only [k]; push_cast; ring
    have hp2 : ((m + 1 + N : ℕ) : ℝ) = k := by simp only [k]; push_cast; ring
    have hp3 : ((m + 1 + N + 1 : ℕ) : ℝ) = k + 1 := by simp only [k]; push_cast; ring
    have hp4 : ((m + 1 + N + 2 : ℕ) : ℝ) = k + 2 := by simp only [k]; push_cast; ring
    have hp0 : ((m + 1 + N - 1 : ℕ) : ℝ) = k - 1 := by
      have hsub : ((m + 1 + N - 1 : ℕ) : ℝ) + 1 = ((m + N + 1 : ℕ) : ℝ) := by
        exact_mod_cast (show m + 1 + N - 1 + 1 = m + N + 1 by omega)
      linarith
    have hq0 : ((m + 2 + N - 1 : ℕ) : ℝ) = k := by
      have hsub : ((m + 2 + N - 1 : ℕ) : ℝ) = ((m + N + 1 : ℕ) : ℝ) := by
        exact_mod_cast (show m + 2 + N - 1 = m + N + 1 by omega)
      linarith
    have hq1 : ((m + 2 + N : ℕ) : ℝ) = k + 1 := by simp only [k]; push_cast; ring
    have hq2 : ((m + 2 + N + 1 : ℕ) : ℝ) = k + 2 := by simp only [k]; push_cast; ring
    have hq3 : ((m + 2 + N + 2 : ℕ) : ℝ) = k + 3 := by simp only [k]; push_cast; ring
    have ha_eq : a m - a (m + 1) = 1 / ((k - 1) * k * (k + 1)) := by
      dsimp only [a]; rw [hm1, hp2, hp3]; field_simp [show k - 1 ≠ 0 by linarith, show k ≠ 0 by linarith,
        show k + 1 ≠ 0 by linarith]; ring
    have hb_eq : b m - b (m + 1) = 1 / ((k - 2) * (k - 1) * k * (k + 1) * (k + 2)) := by
      dsimp only [b]; rw [hm2, hm1, hp1, hp0, hp2, hp3, hp4]
      field_simp [show k - 2 ≠ 0 by linarith, show k - 1 ≠ 0 by linarith, show k ≠ 0 by linarith,
        show k + 1 ≠ 0 by linarith, show k + 2 ≠ 0 by linarith]; ring
    have hc_eq : b (m + 1) - b (m + 2) = 1 / ((k - 1) * k * (k + 1) * (k + 2) * (k + 3)) := by
      dsimp only [b]; rw [hp0, hp2, hp3, hp4, hq0, hq1, hq2, hq3]
      field_simp [show k - 1 ≠ 0 by linarith, show k ≠ 0 by linarith, show k + 1 ≠ 0 by linarith,
        show k + 2 ≠ 0 by linarith, show k + 3 ≠ 0 by linarith]; ring
    rw [h0, ha_eq, hb_eq, hc_eq]
    have hdiff : 1 / ((k - 1) * k * (k + 1)) - 1 / k ^ 3 = 1 / (k ^ 3 * (k ^ 2 - 1)) := by
      field_simp [show k - 1 ≠ 0 by linarith only [hk3], show k ≠ 0 by linarith only [hk3],
        show k + 1 ≠ 0 by linarith only [hk3], show k ^ 2 - 1 ≠ 0 by nlinarith only [hk3]]; ring
    constructor
    · rw [sub_le_iff_le_add, ← sub_le_iff_le_add', hdiff]
      have hden_pos : 0 < (k - 2) * (k - 1) * k * (k + 1) * (k + 2) := by
        have h1 : 0 < k - 2 := by linarith only [hk3]
        have h2 : 0 < k - 1 := by linarith only [hk3]
        have h3 : 0 < k := by linarith only [hk3]
        positivity
      apply div_le_div_of_nonneg_left zero_le_one hden_pos
      have hfac : k ^ 3 * (k ^ 2 - 1) - (k - 2) * (k - 1) * k * (k + 1) * (k + 2) = 4 * k * (k ^ 2 - 1) := by ring
      have hpos4 : 0 ≤ 4 * k * (k ^ 2 - 1) := mul_nonneg (by linarith only [hk3]) (by nlinarith only [hk3])
      linarith only [hfac, hpos4]
    · rw [le_sub_iff_add_le, ← le_sub_iff_add_le', hdiff]
      have hden_pos : 0 < k ^ 3 * (k ^ 2 - 1) := by
        have : 0 < k ^ 2 - 1 := by nlinarith only [hk3]
        have : 0 < k := by linarith only [hk3]
        positivity
      apply div_le_div_of_nonneg_left zero_le_one hden_pos
      have hfac : (k - 1) * k * (k + 1) * (k + 2) * (k + 3) - k ^ 3 * (k ^ 2 - 1) =
          (k ^ 2 - 1) * (5 * k ^ 2 + 6 * k) := by ring
      have hpos5 : 0 ≤ (k ^ 2 - 1) * (5 * k ^ 2 + 6 * k) :=
        mul_nonneg (by nlinarith only [hk3]) (by nlinarith only [hk3])
      linarith only [hfac, hpos5]
  have hc_tel : HasSum (fun m : ℕ => b (m + 1) - b (m + 2)) (b 1) := by
    have h := (hasSum_nat_add_iff' (f := fun m : ℕ => b m - b (m + 1)) 1).mpr hb_tel
    simpa only [Finset.sum_range_one, sub_sub_cancel] using h
  have hs_tail : Summable (fun m : ℕ => (1 : ℝ) / ((m + (N + 1) : ℕ) : ℝ) ^ 3) :=
    hs3.comp_injective (add_left_injective (N + 1))
  have hlo := (ha_tel.sub hb_tel).summable.tsum_le_tsum (fun m => (hpt m).1) hs_tail
  have hhi := hs_tail.tsum_le_tsum (fun m => (hpt m).2) (ha_tel.sub hc_tel).summable
  rw [(ha_tel.sub hb_tel).tsum_eq] at hlo; rw [(ha_tel.sub hc_tel).tsum_eq] at hhi
  have ha0 : a 0 = 1 / (2 * (N : ℝ) * ((N : ℝ) + 1)) := by dsimp only [a]; push_cast; ring
  have hb0 : b 0 = 1 / (4 * ((N : ℝ) - 1) * (N : ℝ) * ((N : ℝ) + 1) * ((N : ℝ) + 2)) := by
    dsimp only [b]
    have hNm1 : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
    simp only [zero_add, hNm1]; push_cast; ring
  have hb1 : b 1 = 1 / (4 * (N : ℝ) * ((N : ℝ) + 1) * ((N : ℝ) + 2) * ((N : ℝ) + 3)) := by
    dsimp only [b]
    have hN0 : ((1 + N - 1 : ℕ) : ℝ) = (N : ℝ) := by exact_mod_cast (show 1 + N - 1 = N by omega)
    rw [hN0]; push_cast; ring
  rw [ha0, hb0] at hlo; rw [ha0, hb1] at hhi
  exact ⟨by linarith, by linarith⟩

/-- Binary-tree `Ball` evaluator for `∑_{n = a + 1}^{a + 2^d} 1/n³` (depth `d = 6` for `64` terms). -/
def partialZeta3Tree (a : ℕ) : ℕ → Ball
  | 0 => Ball.ofFrac 1 (Nat.mul (Nat.mul (a.add 1) (a.add 1)) (a.add 1))
  | d + 1 => (partialZeta3Tree a d).add (partialZeta3Tree (a.add (Nat.pow 2 d)) d)

lemma partialZeta3Tree_mem : ∀ (d a : ℕ),
    (∑ n ∈ Finset.Icc (a + 1) (a + 2 ^ d), (1 : ℝ) / (n : ℝ) ^ 3) ∈ partialZeta3Tree a d
  | 0, a => by
    simp only [pow_zero, Finset.Icc_self, Finset.sum_singleton, partialZeta3Tree]
    convert Ball.mem_ofFrac 1 (Nat.mul (Nat.mul (a.add 1) (a.add 1)) (a.add 1)) using 1
    simp only [Nat.cast_one, Nat.mul_eq, Nat.add_eq, Nat.cast_mul, Nat.cast_add]
    ring
  | d + 1, a => by
    have hsplit : Finset.Icc (a + 1) (a + 2 ^ (d + 1)) =
        Finset.Icc (a + 1) (a + 2 ^ d) ∪ Finset.Icc (a + 2 ^ d + 1) (a + 2 ^ d + 2 ^ d) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_union, pow_succ]; omega
    have hdisj : Disjoint (Finset.Icc (a + 1) (a + 2 ^ d))
        (Finset.Icc (a + 2 ^ d + 1) (a + 2 ^ d + 2 ^ d)) := by
      rw [Finset.disjoint_left]; intro k h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
    rw [hsplit, Finset.sum_union hdisj, partialZeta3Tree]
    have hstep : a.add (Nat.pow 2 d) = a + 2 ^ d := rfl
    rw [hstep]
    exact Ball.mem_add (partialZeta3Tree_mem d a) (partialZeta3Tree_mem d (a + 2 ^ d))

private def zetaThreeLoBall : Ball :=
  ((partialZeta3Tree 0 6).add (Ball.ofFrac 1 8320)).sub (Ball.ofFrac 1 69189120)

private def zetaThreeHiBall : Ball :=
  ((partialZeta3Tree 0 6).add (Ball.ofFrac 1 8320)).sub (Ball.ofFrac 1 73582080)

private lemma zetaThree_lo_cert :
    (Ball.ofFrac 12020569025 10000000000).lt zetaThreeLoBall = true := by
  decide +kernel

private lemma zetaThree_hi_cert :
    zetaThreeHiBall.lt (Ball.ofFrac 12020569045 10000000000) = true := by
  decide +kernel

private lemma zetaThree_enclosure_aux (s : ℝ) (hpart : s ∈ partialZeta3Tree 0 6) :
    (12020569025 : ℝ) / 10000000000 <
      s + 1 / (2 * (64 : ℝ) * ((64 : ℝ) + 1)) -
        1 / (4 * ((64 : ℝ) - 1) * (64 : ℝ) * ((64 : ℝ) + 1) * ((64 : ℝ) + 2)) ∧
    s + 1 / (2 * (64 : ℝ) * ((64 : ℝ) + 1)) -
        1 / (4 * (64 : ℝ) * ((64 : ℝ) + 1) * ((64 : ℝ) + 2) * ((64 : ℝ) + 3)) <
      (12020569045 : ℝ) / 10000000000 := by
  have ht1 : (1 : ℝ) / (2 * (64 : ℝ) * ((64 : ℝ) + 1)) ∈ Ball.ofFrac 1 8320 := by
    convert Ball.mem_ofFrac 1 8320 using 1; norm_num
  have ht2 : (1 : ℝ) / (4 * ((64 : ℝ) - 1) * (64 : ℝ) * ((64 : ℝ) + 1) * ((64 : ℝ) + 2)) ∈
      Ball.ofFrac 1 69189120 := by
    convert Ball.mem_ofFrac 1 69189120 using 1; norm_num
  have ht3 : (1 : ℝ) / (4 * (64 : ℝ) * ((64 : ℝ) + 1) * ((64 : ℝ) + 2) * ((64 : ℝ) + 3)) ∈
      Ball.ofFrac 1 73582080 := by
    convert Ball.mem_ofFrac 1 73582080 using 1; norm_num
  have hlo_mem : _ ∈ zetaThreeLoBall := Ball.mem_sub (Ball.mem_add hpart ht1) ht2
  have hhi_mem : _ ∈ zetaThreeHiBall := Ball.mem_sub (Ball.mem_add hpart ht1) ht3
  have hb_lo : ((12020569025 : ℝ) / 10000000000) ∈ Ball.ofFrac 12020569025 10000000000 := by
    simpa only [Nat.cast_ofNat] using Ball.mem_ofFrac 12020569025 10000000000
  have hb_hi : ((12020569045 : ℝ) / 10000000000) ∈ Ball.ofFrac 12020569045 10000000000 := by
    simpa only [Nat.cast_ofNat] using Ball.mem_ofFrac 12020569045 10000000000
  exact ⟨Ball.lt_of_lt hb_lo hlo_mem zetaThree_lo_cert, Ball.lt_of_lt hhi_mem hb_hi zetaThree_hi_cert⟩

/-- **In-Kernel 128-Bit `Ball` Enclosure for `realZeta 3` (`N = 64`, binary-tree depth `6`):**
`12020569025 / 10¹⁰ < realZeta 3 < 12020569045 / 10¹⁰`. -/
theorem zetaThree_real_enclosure :
    (12020569025 : ℝ) / 10000000000 < realZeta 3 ∧ realZeta 3 < (12020569045 : ℝ) / 10000000000 := by
  have htel := realZeta_three_telescope_bounds (N := 64) (by decide)
  simp only [Nat.cast_ofNat] at htel
  have hpart : (∑ n ∈ Finset.Icc (1 : ℕ) 64, (1 : ℝ) / (n : ℝ) ^ 3) ∈ partialZeta3Tree 0 6 := by
    simpa only [Nat.zero_add, show (2 : ℕ) ^ 6 = 64 by norm_num] using partialZeta3Tree_mem 6 0
  obtain ⟨h1, h2⟩ := zetaThree_enclosure_aux _ hpart
  exact ⟨by linarith, by linarith⟩

/-! ## 3. Exact `List ℤ` Polynomial Certificate Mini-Engine -/

def evalPoly : List ℤ → ℝ → ℝ
  | [], _ => 0
  | c :: rest, x => (c : ℝ) + x * evalPoly rest x

def polyAdd : List ℤ → List ℤ → List ℤ
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: polyAdd p q

def polyNeg (p : List ℤ) : List ℤ := p.map (- ·)
def polySub (p q : List ℤ) : List ℤ := polyAdd p (polyNeg q)
def polyScale (c : ℤ) (p : List ℤ) : List ℤ := p.map (c * ·)

def polyMul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: p, q => polyAdd (polyScale a q) (0 :: polyMul p q)

def polyPow (p : List ℤ) : ℕ → List ℤ
  | 0 => [1]
  | n + 1 => polyMul p (polyPow p n)

lemma evalPoly_add (p q : List ℤ) (x : ℝ) :
    evalPoly (polyAdd p q) x = evalPoly p x + evalPoly q x := by
  induction p generalizing q with
  | nil => simp [polyAdd, evalPoly]
  | cons a p ih =>
    cases q with
    | nil => simp [polyAdd, evalPoly]
    | cons b q => simp only [polyAdd, evalPoly, Int.cast_add, ih q]; ring

lemma evalPoly_neg (p : List ℤ) (x : ℝ) : evalPoly (polyNeg p) x = -evalPoly p x := by
  induction p with
  | nil => simp [polyNeg, evalPoly]
  | cons a p ih =>
    change evalPoly (-a :: polyNeg p) x = -evalPoly (a :: p) x
    simp only [evalPoly, Int.cast_neg, ih]; ring

lemma evalPoly_sub (p q : List ℤ) (x : ℝ) :
    evalPoly (polySub p q) x = evalPoly p x - evalPoly q x := by
  rw [polySub, evalPoly_add, evalPoly_neg, sub_eq_add_neg]

lemma evalPoly_scale (c : ℤ) (p : List ℤ) (x : ℝ) :
    evalPoly (polyScale c p) x = (c : ℝ) * evalPoly p x := by
  induction p with
  | nil => simp [polyScale, evalPoly]
  | cons a p ih =>
    change evalPoly ((c * a) :: polyScale c p) x = (c : ℝ) * evalPoly (a :: p) x
    simp only [evalPoly, Int.cast_mul, ih]; ring

lemma evalPoly_mul (p q : List ℤ) (x : ℝ) :
    evalPoly (polyMul p q) x = evalPoly p x * evalPoly q x := by
  induction p with
  | nil => simp [polyMul, evalPoly]
  | cons a p ih =>
    simp only [polyMul, evalPoly_add, evalPoly_scale, evalPoly, Int.cast_zero, zero_add, ih]; ring

lemma evalPoly_pow (p : List ℤ) (n : ℕ) (x : ℝ) :
    evalPoly (polyPow p n) x = (evalPoly p x) ^ n := by
  induction n with
  | zero => simp [polyPow, evalPoly]
  | succ n ih => simp only [polyPow, evalPoly_mul, ih, pow_succ']

lemma evalPoly_drop5 : ∀ (p : List ℤ), p.take 5 = [0, 0, 0, 0, 0] → ∀ x : ℝ,
    evalPoly p x = x ^ 5 * evalPoly (p.drop 5) x
  | 0 :: 0 :: 0 :: 0 :: 0 :: rest, _, x => by
    simp only [List.drop_succ_cons, List.drop_zero, evalPoly, Int.cast_zero, zero_add]; ring
  | [], h0, _ => by simp at h0
  | [_], h0, _ => by simp at h0
  | [_, _], h0, _ => by simp at h0
  | [_, _, _], h0, _ => by simp at h0
  | [_, _, _, _], h0, _ => by simp at h0
  | a :: b :: c :: d :: e :: _, h0, _ => by
    simp only [List.take_succ_cons, List.take_zero, List.cons.injEq] at h0
    rcases h0 with ⟨rfl, rfl, rfl, rfl, rfl, _⟩
    simp only [List.drop_succ_cons, List.drop_zero, evalPoly, Int.cast_zero, zero_add]; ring

def polyMinLB (B : ℚ) : List ℤ → ℚ
  | [] => 0
  | c :: rest =>
    let tail := polyMinLB B rest
    (c : ℚ) + if tail < 0 then B * tail else 0

lemma polyMinLB_le_evalPoly (B : ℚ) (hB0 : 0 ≤ B) {x : ℝ} (hx0 : 0 ≤ x) (hxB : x ≤ (B : ℝ)) :
    ∀ cs : List ℤ, (polyMinLB B cs : ℝ) ≤ evalPoly cs x
  | [] => by simp [polyMinLB, evalPoly]
  | c :: rest => by
    have ih := polyMinLB_le_evalPoly B hB0 hx0 hxB rest
    simp only [polyMinLB, evalPoly]
    split_ifs with hneg
    · have hle0 : (polyMinLB B rest : ℝ) ≤ 0 := by exact_mod_cast hneg.le
      rw [Rat.cast_add, Rat.cast_intCast, Rat.cast_mul]
      have h1 : (B : ℝ) * (polyMinLB B rest : ℝ) ≤ x * (polyMinLB B rest : ℝ) :=
        mul_le_mul_of_nonpos_right hxB hle0
      have h2 : x * (polyMinLB B rest : ℝ) ≤ x * evalPoly rest x :=
        mul_le_mul_of_nonneg_left ih hx0
      linarith
    · have hge0 : (0 : ℝ) ≤ (polyMinLB B rest : ℝ) := by exact_mod_cast (not_lt.mp hneg)
      rw [Rat.cast_add, Rat.cast_intCast, Rat.cast_zero, add_zero]
      have hnn : (0 : ℝ) ≤ evalPoly rest x := le_trans hge0 ih
      nlinarith

lemma evalPoly_nonneg_of_tailCert (p : List ℤ) (B : ℚ) (hB0 : 0 ≤ B)
    (h0 : p.take 5 = [0, 0, 0, 0, 0]) (hcert : 0 ≤ polyMinLB B (p.drop 5))
    {x : ℝ} (hx0 : 0 ≤ x) (hxB : x ≤ (B : ℝ)) :
    0 ≤ evalPoly p x := by
  rw [evalPoly_drop5 p h0 x]
  exact mul_nonneg (pow_nonneg hx0 5)
    (le_trans (by exact_mod_cast hcert) (polyMinLB_le_evalPoly B hB0 hx0 hxB (p.drop 5)))

/-! ## 4. Bernoulli Product Lower Bound & Prime Cutoff `P = 101` Euler-Product Sandwich -/

lemma one_sub_sum_le_prod_one_sub {ι : Type*} (s : Finset ι) {a : ι → ℝ}
    (ha0 : ∀ i ∈ s, 0 ≤ a i) (ha1 : ∀ i ∈ s, a i ≤ 1) :
    1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    have hih := ih (fun j hj => ha0 j (Finset.mem_insert_of_mem hj))
      (fun j hj => ha1 j (Finset.mem_insert_of_mem hj))
    have hai0 : 0 ≤ a i := ha0 i (Finset.mem_insert_self i s)
    have hai1 : a i ≤ 1 := ha1 i (Finset.mem_insert_self i s)
    have hsum_nn : 0 ≤ ∑ j ∈ s, a j := Finset.sum_nonneg fun j hj => ha0 j (Finset.mem_insert_of_mem hj)
    calc 1 - (a i + ∑ j ∈ s, a j)
        ≤ (1 - a i) * (1 - ∑ j ∈ s, a j) := by nlinarith
      _ ≤ (1 - a i) * ∏ j ∈ s, (1 - a j) := mul_le_mul_of_nonneg_left hih (by linarith)

def primesLe101 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101]

def primesLe101Finset : Finset Nat.Primes :=
  (Finset.Icc 2 101).subtype Nat.Prime

lemma primesLe101Finset_prod {g : ℕ → ℝ} :
    ∏ p ∈ primesLe101Finset, g (p : ℕ) = (primesLe101.map g).prod := by
  have hnodup : primesLe101.Nodup := by decide
  have hfilt : (Finset.Icc 2 101).filter Nat.Prime = primesLe101.toFinset := by decide
  have hcoe : primesLe101Finset.map ⟨Subtype.val, Subtype.val_injective⟩ = primesLe101.toFinset := by
    ext n
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk, primesLe101Finset, Finset.mem_subtype,
      Finset.mem_Icc, List.mem_toFinset]
    constructor
    · rintro ⟨⟨m, hm⟩, ⟨h1, h2⟩, rfl⟩
      have hmem : m ∈ (Finset.Icc 2 101).filter Nat.Prime := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1, h2⟩, hm⟩
      rwa [hfilt, List.mem_toFinset] at hmem
    · intro hn
      have hmem : n ∈ (Finset.Icc 2 101).filter Nat.Prime := by rwa [hfilt, List.mem_toFinset]
      obtain ⟨hIcc, hp⟩ := Finset.mem_filter.mp hmem
      exact ⟨⟨n, hp⟩, Finset.mem_Icc.mp hIcc, rfl⟩
  calc ∏ p ∈ primesLe101Finset, g (p : ℕ)
      = ∏ n ∈ primesLe101Finset.map ⟨Subtype.val, Subtype.val_injective⟩, g n :=
        (Finset.prod_map primesLe101Finset ⟨Subtype.val, Subtype.val_injective⟩ g).symm
    _ = ∏ n ∈ primesLe101.toFinset, g n := by rw [hcoe]
    _ = (primesLe101.map g).prod := List.prod_toFinset g hnodup

/-- Normalized `Ball` product along a list (`Ball.on Ball.mk` at each step keeps kernel reduction fast). -/
def listProdBall (gb : ℕ → Ball) : List ℕ → Ball
  | [] => Ball.one
  | a :: tl => ((gb a).mul (listProdBall gb tl)).on Ball.mk

lemma list_prod_mem_ball {g : ℕ → ℝ} {gb : ℕ → Ball} (hg : ∀ n ∈ primesLe101, g n ∈ gb n) :
    (primesLe101.map g).prod ∈ listProdBall gb primesLe101 := by
  have hgen : ∀ l : List ℕ, (∀ n ∈ l, g n ∈ gb n) → (l.map g).prod ∈ listProdBall gb l := fun l hl => by
    induction l with
    | nil => exact Ball.mem_one
    | cons a tl ih =>
      simp only [List.map_cons, List.prod_cons, listProdBall]
      exact Ball.mem_on (Ball.mem_mul (hl a (List.mem_cons_self ..))
        (ih fun n hn => hl n (List.mem_cons_of_mem a hn))) fun m r h => h
  exact hgen primesLe101 hg

lemma primesLe101_prime : ∀ p ∈ primesLe101, p.Prime := by decide

lemma not_mem_primesLe101Finset (p : Nat.Primes) (h : p ∉ primesLe101Finset) : 101 < (p : ℕ) := by
  by_contra hle
  exact h (Finset.mem_subtype.mpr (Finset.mem_Icc.mpr ⟨p.prop.two_le, by omega⟩))

/-- Generic Euler-product sandwich from local remainder bounds `1 - c_lo / p^5 ≤ rem(1/p) ≤ (1 - c_hi / p^5)⁻¹`
for all `p > 101`, avoiding all logarithms/exponentials via Bernoulli's inequality. -/
lemma euler_product_sandwich_of_rem {F rem : ℕ → ℝ}
    {Z : ℝ} (hZ_prod : HasProd (fun p : Nat.Primes => F (p : ℕ) / rem (p : ℕ)) Z)
    (hZ_pos : 0 < Z) (hrem_pos : ∀ p : Nat.Primes, 0 < rem (p : ℕ))
    {c_lo c_hi : ℝ} (hclo0 : 0 ≤ c_lo) (hchi0 : 0 ≤ c_hi)
    (hclo_lt : c_lo / (4 * (101 : ℝ) ^ 4) < 1) (hchi_lt : c_hi / (4 * (101 : ℝ) ^ 4) < 1)
    (hrem_lo : ∀ p : Nat.Primes, 101 < (p : ℕ) → 1 - c_lo / ((p : ℕ) : ℝ) ^ 5 ≤ rem (p : ℕ))
    (hrem_hi : ∀ p : Nat.Primes, 101 < (p : ℕ) → rem (p : ℕ) ≤ (1 - c_hi / ((p : ℕ) : ℝ) ^ 5)⁻¹) :
    HasProd (fun p : Nat.Primes => F (p : ℕ)) (∏' p : Nat.Primes, F (p : ℕ)) ∧
    Z * (primesLe101.map rem).prod * (1 - c_lo / (4 * (101 : ℝ) ^ 4)) ≤
      ∏' p : Nat.Primes, F (p : ℕ) ∧
    ∏' p : Nat.Primes, F (p : ℕ) ≤
      Z * (primesLe101.map rem).prod * (1 - c_hi / (4 * (101 : ℝ) ^ 4))⁻¹ := by
  have hsum5_tail : ∀ t : Finset Nat.Primes, (∀ p ∈ t, 101 < (p : ℕ)) →
      ∑ p ∈ t, (1 : ℝ) / ((p : ℕ) : ℝ) ^ 5 ≤ 1 / (4 * (101 : ℝ) ^ 4) := fun t ht => by
    let f : ℕ → ℝ := fun m => (1 : ℝ) / ((m + 102 : ℕ) : ℝ) ^ 5
    have hsf : Summable f :=
      (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 5)).comp_injective (add_left_injective 102)
    have hinj : Set.InjOn (fun p : Nat.Primes => (p : ℕ) - 102) (t : Set Nat.Primes) := fun p hp q hq heq => by
      dsimp only at heq
      have hp' := ht p hp; have hq' := ht q hq; exact Subtype.ext (by omega)
    calc ∑ p ∈ t, (1 : ℝ) / ((p : ℕ) : ℝ) ^ 5
        = ∑ p ∈ t, f ((p : ℕ) - 102) := Finset.sum_congr rfl fun p hp => by
          have hp' := ht p hp; simp only [f, show (p : ℕ) - 102 + 102 = (p : ℕ) by omega]
      _ = ∑ m ∈ t.image (fun p : Nat.Primes => (p : ℕ) - 102), f m := (Finset.sum_image hinj).symm
      _ ≤ ∑' m : ℕ, f m := hsf.sum_le_tsum _ fun m _ => by dsimp only [f]; positivity
      _ ≤ 1 / (4 * (101 : ℝ) ^ 4) := tsum_inv_pow5_tail_le (N := 101) (by decide)
  have hrem_abs : Summable (fun p : Nat.Primes => ‖rem (p : ℕ) - 1‖) := by
    have h5 : Summable (fun p : Nat.Primes => (1 : ℝ) / ((p : ℕ) : ℝ) ^ 5) :=
      (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 5)).comp_injective Subtype.val_injective
    refine Summable.of_norm_bounded_eventually
      (g := fun p : Nat.Primes => (max c_lo (2 * c_hi)) * ((1 : ℝ) / ((p : ℕ) : ℝ) ^ 5))
      (h5.mul_left _) ?_
    rw [Filter.eventually_cofinite]
    refine (primesLe101Finset.finite_toSet).subset fun p hp => ?_
    simp only [Set.mem_ofPred_eq] at hp
    by_contra hnot
    have hp101 : 101 < (p : ℕ) := not_mem_primesLe101Finset p (Finset.mem_coe.not.mp hnot)
    have hlo := hrem_lo p hp101
    have hhi := hrem_hi p hp101
    have hp5_pos : (0 : ℝ) < ((p : ℕ) : ℝ) ^ 5 := by positivity
    have hch_half : c_hi / ((p : ℕ) : ℝ) ^ 5 ≤ 1 / 2 := by
      have hp5_big : 2 * (4 * (101 : ℝ) ^ 4) ≤ ((p : ℕ) : ℝ) ^ 5 := by
        have h1' : (102 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast hp101
        have hpow4 : (101 : ℝ) ^ 4 ≤ ((p : ℕ) : ℝ) ^ 4 :=
          pow_le_pow_left₀ (by norm_num) (by linarith) 4
        have : ((p : ℕ) : ℝ) ^ 5 = ((p : ℕ) : ℝ) ^ 4 * ((p : ℕ) : ℝ) := by ring
        nlinarith
      calc c_hi / ((p : ℕ) : ℝ) ^ 5 ≤ c_hi / (2 * (4 * (101 : ℝ) ^ 4)) :=
            div_le_div_of_nonneg_left hchi0 (by positivity) hp5_big
        _ = (c_hi / (4 * (101 : ℝ) ^ 4)) / 2 := by ring
        _ ≤ 1 / 2 := by linarith
    have hinv_le : (1 - c_hi / ((p : ℕ) : ℝ) ^ 5)⁻¹ ≤ 1 + 2 * c_hi / ((p : ℕ) : ℝ) ^ 5 := by
      rw [inv_le_iff_one_le_mul₀ (by linarith)]
      have hprod_eq : (1 + 2 * c_hi / ((p : ℕ) : ℝ) ^ 5) * (1 - c_hi / ((p : ℕ) : ℝ) ^ 5) =
          1 + (c_hi / ((p : ℕ) : ℝ) ^ 5) * (1 - 2 * (c_hi / ((p : ℕ) : ℝ) ^ 5)) := by ring
      nlinarith [div_nonneg hchi0 hp5_pos.le]
    apply hp
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), Real.norm_eq_abs, abs_le]
    constructor
    · calc -(max c_lo (2 * c_hi) * (1 / ((p : ℕ) : ℝ) ^ 5))
          ≤ -(c_lo * (1 / ((p : ℕ) : ℝ) ^ 5)) := by gcongr; exact le_max_left _ _
        _ = -(c_lo / ((p : ℕ) : ℝ) ^ 5) := by ring
        _ ≤ rem (p : ℕ) - 1 := by linarith
    · calc rem (p : ℕ) - 1 ≤ 2 * c_hi / ((p : ℕ) : ℝ) ^ 5 := by linarith
        _ = (2 * c_hi) * (1 / ((p : ℕ) : ℝ) ^ 5) := by ring
        _ ≤ max c_lo (2 * c_hi) * (1 / ((p : ℕ) : ℝ) ^ 5) := by gcongr; exact le_max_right _ _
  have hrem_mult : Multipliable (fun p : Nat.Primes => rem (p : ℕ)) :=
    (multipliable_one_add_of_summable hrem_abs).congr fun p => by ring
  have hF_hp : HasProd (fun p : Nat.Primes => F (p : ℕ)) (Z * ∏' p : Nat.Primes, rem (p : ℕ)) :=
    (hZ_prod.mul hrem_mult.hasProd).congr_fun fun p => (div_mul_cancel₀ _ (hrem_pos p).ne').symm
  refine ⟨hF_hp.tprod_eq ▸ hF_hp, ?_, ?_⟩
  · rw [hF_hp.tprod_eq, ← primesLe101Finset_prod]
    have hprod_lo : (∏ p ∈ primesLe101Finset, rem (p : ℕ)) * (1 - c_lo / (4 * (101 : ℝ) ^ 4)) ≤
        ∏' p : Nat.Primes, rem (p : ℕ) := by
      refine ge_of_tendsto hrem_mult.hasProd ?_
      filter_upwards [Filter.eventually_ge_atTop primesLe101Finset] with s hs
      rw [← Finset.prod_sdiff hs, mul_comm (∏ p ∈ primesLe101Finset, rem (p : ℕ))]
      refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun p _ => (hrem_pos p).le)
      have hgt : ∀ p ∈ s \ primesLe101Finset, 101 < (p : ℕ) := fun p hp =>
        not_mem_primesLe101Finset p (Finset.mem_sdiff.mp hp).2
      have ha1 : ∀ p ∈ s \ primesLe101Finset, c_lo / ((p : ℕ) : ℝ) ^ 5 ≤ 1 := fun p hp => by
        have hsum1 := hsum5_tail (s \ primesLe101Finset) hgt
        have hsingle : (1 : ℝ) / ((p : ℕ) : ℝ) ^ 5 ≤ ∑ q ∈ s \ primesLe101Finset, (1 : ℝ) / ((q : ℕ) : ℝ) ^ 5 :=
          Finset.single_le_sum (f := fun q : Nat.Primes => (1 : ℝ) / ((q : ℕ) : ℝ) ^ 5)
            (fun _ _ => by positivity) hp
        calc c_lo / ((p : ℕ) : ℝ) ^ 5 = c_lo * ((1 : ℝ) / ((p : ℕ) : ℝ) ^ 5) := by ring
          _ ≤ c_lo * (1 / (4 * (101 : ℝ) ^ 4)) := mul_le_mul_of_nonneg_left (hsingle.trans hsum1) hclo0
          _ = c_lo / (4 * (101 : ℝ) ^ 4) := by ring
          _ ≤ 1 := hclo_lt.le
      calc 1 - c_lo / (4 * (101 : ℝ) ^ 4)
          ≤ 1 - ∑ p ∈ s \ primesLe101Finset, c_lo / ((p : ℕ) : ℝ) ^ 5 := by
            have := mul_le_mul_of_nonneg_left (hsum5_tail (s \ primesLe101Finset) hgt) hclo0
            rw [Finset.mul_sum] at this
            have heq : ∑ p ∈ s \ primesLe101Finset, c_lo * (1 / ((p : ℕ) : ℝ) ^ 5) =
                ∑ p ∈ s \ primesLe101Finset, c_lo / ((p : ℕ) : ℝ) ^ 5 :=
              Finset.sum_congr rfl fun _ _ => by ring
            linarith
        _ ≤ ∏ p ∈ s \ primesLe101Finset, (1 - c_lo / ((p : ℕ) : ℝ) ^ 5) :=
            one_sub_sum_le_prod_one_sub _ (fun p _ => by positivity) ha1
        _ ≤ ∏ p ∈ s \ primesLe101Finset, rem (p : ℕ) :=
            Finset.prod_le_prod₀ (fun p hp => by linarith [ha1 p hp]) fun p hp => hrem_lo p (hgt p hp)
    calc Z * (∏ p ∈ primesLe101Finset, rem (p : ℕ)) * (1 - c_lo / (4 * (101 : ℝ) ^ 4))
        = Z * ((∏ p ∈ primesLe101Finset, rem (p : ℕ)) * (1 - c_lo / (4 * (101 : ℝ) ^ 4))) := by ring
      _ ≤ Z * ∏' p : Nat.Primes, rem (p : ℕ) := mul_le_mul_of_nonneg_left hprod_lo hZ_pos.le
  · rw [hF_hp.tprod_eq, ← primesLe101Finset_prod]
    have hprod_hi : ∏' p : Nat.Primes, rem (p : ℕ) ≤
        (∏ p ∈ primesLe101Finset, rem (p : ℕ)) * (1 - c_hi / (4 * (101 : ℝ) ^ 4))⁻¹ := by
      refine le_of_tendsto hrem_mult.hasProd ?_
      filter_upwards [Filter.eventually_ge_atTop primesLe101Finset] with s hs
      rw [← Finset.prod_sdiff hs, mul_comm (∏ p ∈ primesLe101Finset, rem (p : ℕ))]
      refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun p _ => (hrem_pos p).le)
      have hgt : ∀ p ∈ s \ primesLe101Finset, 101 < (p : ℕ) := fun p hp =>
        not_mem_primesLe101Finset p (Finset.mem_sdiff.mp hp).2
      have ha1 : ∀ p ∈ s \ primesLe101Finset, c_hi / ((p : ℕ) : ℝ) ^ 5 < 1 := fun p hp => by
        have hsum1 := hsum5_tail (s \ primesLe101Finset) hgt
        have hsingle : (1 : ℝ) / ((p : ℕ) : ℝ) ^ 5 ≤ ∑ q ∈ s \ primesLe101Finset, (1 : ℝ) / ((q : ℕ) : ℝ) ^ 5 :=
          Finset.single_le_sum (f := fun q : Nat.Primes => (1 : ℝ) / ((q : ℕ) : ℝ) ^ 5)
            (fun _ _ => by positivity) hp
        calc c_hi / ((p : ℕ) : ℝ) ^ 5 = c_hi * ((1 : ℝ) / ((p : ℕ) : ℝ) ^ 5) := by ring
          _ ≤ c_hi * (1 / (4 * (101 : ℝ) ^ 4)) := mul_le_mul_of_nonneg_left (hsingle.trans hsum1) hchi0
          _ = c_hi / (4 * (101 : ℝ) ^ 4) := by ring
          _ < 1 := hchi_lt
      have hden_ge : 1 - c_hi / (4 * (101 : ℝ) ^ 4) ≤ ∏ p ∈ s \ primesLe101Finset, (1 - c_hi / ((p : ℕ) : ℝ) ^ 5) := by
        calc 1 - c_hi / (4 * (101 : ℝ) ^ 4)
            ≤ 1 - ∑ p ∈ s \ primesLe101Finset, c_hi / ((p : ℕ) : ℝ) ^ 5 := by
              have := mul_le_mul_of_nonneg_left (hsum5_tail (s \ primesLe101Finset) hgt) hchi0
              rw [Finset.mul_sum] at this
              have heq : ∑ p ∈ s \ primesLe101Finset, c_hi * (1 / ((p : ℕ) : ℝ) ^ 5) =
                  ∑ p ∈ s \ primesLe101Finset, c_hi / ((p : ℕ) : ℝ) ^ 5 :=
                Finset.sum_congr rfl fun _ _ => by ring
              linarith
          _ ≤ ∏ p ∈ s \ primesLe101Finset, (1 - c_hi / ((p : ℕ) : ℝ) ^ 5) :=
              one_sub_sum_le_prod_one_sub _ (fun p _ => by positivity) fun p hp => (ha1 p hp).le
      calc ∏ p ∈ s \ primesLe101Finset, rem (p : ℕ)
          ≤ ∏ p ∈ s \ primesLe101Finset, (1 - c_hi / ((p : ℕ) : ℝ) ^ 5)⁻¹ :=
            Finset.prod_le_prod₀ (fun p _ => (hrem_pos p).le) fun p hp => hrem_hi p (hgt p hp)
        _ = (∏ p ∈ s \ primesLe101Finset, (1 - c_hi / ((p : ℕ) : ℝ) ^ 5))⁻¹ := Finset.prod_inv_distrib _
        _ ≤ (1 - c_hi / (4 * (101 : ℝ) ^ 4))⁻¹ := inv_anti₀ (by linarith) hden_ge
    calc Z * ∏' p : Nat.Primes, rem (p : ℕ)
        ≤ Z * ((∏ p ∈ primesLe101Finset, rem (p : ℕ)) * (1 - c_hi / (4 * (101 : ℝ) ^ 4))⁻¹) :=
          mul_le_mul_of_nonneg_left hprod_hi hZ_pos.le
      _ = Z * (∏ p ∈ primesLe101Finset, rem (p : ℕ)) * (1 - c_hi / (4 * (101 : ℝ) ^ 4))⁻¹ := by ring

/-- Concrete witness: `realZeta 2`, `realZeta 4`, `realZeta 6`, and `zetaThree_real_enclosure`. -/
example :
    realZeta 2 = π ^ 2 / 6 ∧ realZeta 6 = π ^ 6 / 945 ∧ (12 : ℝ) / 10 < realZeta 3 :=
  ⟨realZeta_two, realZeta_six, lt_trans (by norm_num) zetaThree_real_enclosure.1⟩

end Foundations.LibGL2
