/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
/-
Section (`standalone formalization`): Dyadic Pair-Correlation Explicit Formula — Part 1a.
Pure-Mathlib Lean 4 (`v4.36.0`), zero `sorry`, zero custom axioms.

Proves the local-count Lorentzian zero-sum bounds from `Zeta23.RvM.zeta_local_zero_count`:
- `int_sum_log_inv_one_add_sq_le`
- `L_full_abs_bound`, `L_full_summable`, `L_full_norm_le`
- `A_T_norm_le` (uniform over all `t ∈ ℝ`)
-/
import HardGapBarrier1.SubHorizonRS2.T2B_DyadicExplicitPart1

set_option autoImplicit false

namespace HardGapBarrier1.SubHorizonRS2

open Complex MeasureTheory Filter Topology Set
open scoped BigOperators

noncomputable section

/-- Integer sum bound with logarithmic weight:
`∃ B > 0, ∀ t : ℝ, ∑' k : ℤ, log(|t - k| + 3) / (1 + (t - k)²) ≤ B`. -/
lemma int_sum_log_inv_one_add_sq_le :
    ∃ B : ℝ, 0 < B ∧ ∀ t : ℝ,
      Summable (fun k : ℤ => Real.log (|t - (k : ℝ)| + 3) / (1 + (t - (k : ℝ)) ^ 2)) ∧
      (∑' k : ℤ, Real.log (|t - (k : ℝ)| + 3) / (1 + (t - (k : ℝ)) ^ 2)) ≤ B := by
  have hp : Summable (fun n : ℕ => ((n : ℝ) ^ ((3 : ℝ) / 2))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by norm_num)
  set S32 : ℝ := ∑' n : ℕ, ((n : ℝ) ^ ((3 : ℝ) / 2))⁻¹
  have hS32 : 0 ≤ S32 := tsum_nonneg fun _ => by positivity
  refine ⟨128 * (1 + S32) + 1, by positivity, fun t => ?_⟩
  set m : ℤ := ⌊t⌋
  have hm0 : (0 : ℝ) ≤ t - (m : ℝ) := sub_nonneg.mpr (Int.floor_le t)
  have hm1 : t - (m : ℝ) < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one t)
  let dom : ℤ → ℝ := fun k => 64 * (if k.natAbs = 0 then (1 : ℝ) else ((k.natAbs : ℝ) ^ ((3 : ℝ) / 2))⁻¹)
  have hpt : ∀ k : ℤ, Real.log (|t - ((m + k : ℤ) : ℝ)| + 3) / (1 + (t - ((m + k : ℤ) : ℝ)) ^ 2) ≤
      dom k := by
    intro k
    dsimp only [dom]
    have hka : (k.natAbs : ℝ) = |(k : ℝ)| := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    have hq : 1 + (k : ℝ) ^ 2 ≤ 4 * (1 + (t - ((m + k : ℤ) : ℝ)) ^ 2) := by
      push_cast
      have hde : (k : ℝ) = (t - (m : ℝ)) - (t - ((m : ℝ) + (k : ℝ))) := by ring
      have hsq : (t - (m : ℝ)) ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg ((t - (m : ℝ)) + (t - ((m : ℝ) + (k : ℝ))))]
    have hdist : |t - ((m + k : ℤ) : ℝ)| ≤ (k.natAbs : ℝ) + 1 := by
      rw [hka]; push_cast
      have h1 : t - ((m : ℝ) + (k : ℝ)) = (t - (m : ℝ)) - (k : ℝ) := by ring
      rw [h1]
      have htri := abs_sub (t - (m : ℝ)) (k : ℝ)
      rw [abs_of_nonneg hm0] at htri; linarith
    have hlog_le : Real.log (|t - ((m + k : ℤ) : ℝ)| + 3) ≤ 4 * ((k.natAbs : ℝ) + 4) ^ ((1 : ℝ) / 2) := by
      have hpos : (0 : ℝ) < (k.natAbs : ℝ) + 4 := by positivity
      have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hpos ((1 : ℝ) / 2))
      rw [Real.log_rpow hpos] at h1
      have h2 := Real.log_le_log (by linarith [abs_nonneg (t - ((m + k : ℤ) : ℝ))])
        (by linarith : |t - ((m + k : ℤ) : ℝ)| + 3 ≤ (k.natAbs : ℝ) + 4)
      have hnn : (0 : ℝ) ≤ ((k.natAbs : ℝ) + 4) ^ ((1 : ℝ) / 2) := by positivity
      linarith
    rcases eq_or_ne k.natAbs 0 with hk0 | hk0
    · simp only [hk0, ↓reduceIte, mul_one]
      have h4 : ((0 : ℝ) + 4) ^ ((1 : ℝ) / 2) = 2 := by
        rw [zero_add, ← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [hk0, Nat.cast_zero, h4] at hlog_le
      have hden : (1 : ℝ) ≤ 1 + (t - ((m + k : ℤ) : ℝ)) ^ 2 := by nlinarith
      exact (div_le_self (Real.log_nonneg (by linarith [abs_nonneg (t - ((m + k : ℤ) : ℝ))])) hden).trans (by linarith)
    · simp only [hk0, ↓reduceIte]
      have hkp : (1 : ℝ) ≤ (k.natAbs : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk0
      have hkn0 : (0 : ℝ) < (k.natAbs : ℝ) := by linarith
      have hrt : ((k.natAbs : ℝ) + 4) ^ ((1 : ℝ) / 2) ≤ 3 * (k.natAbs : ℝ) ^ ((1 : ℝ) / 2) := by
        calc ((k.natAbs : ℝ) + 4) ^ ((1 : ℝ) / 2)
            ≤ (9 * (k.natAbs : ℝ)) ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
          _ = 9 ^ ((1 : ℝ) / 2) * (k.natAbs : ℝ) ^ ((1 : ℝ) / 2) := Real.mul_rpow (by norm_num) hkn0.le
          _ = 3 * (k.natAbs : ℝ) ^ ((1 : ℝ) / 2) := by
              rw [← Real.sqrt_eq_rpow, show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have hden_ge : (1 / 4 : ℝ) * (k.natAbs : ℝ) ^ 2 ≤ 1 + (t - ((m + k : ℤ) : ℝ)) ^ 2 := by
        rw [hka, sq_abs]; linarith
      have hpow : (k.natAbs : ℝ) ^ ((1 : ℝ) / 2) / (k.natAbs : ℝ) ^ 2 = ((k.natAbs : ℝ) ^ ((3 : ℝ) / 2))⁻¹ := by
        rw [← Real.rpow_natCast (k.natAbs : ℝ) 2, ← Real.rpow_sub hkn0,
          show (1 : ℝ) / 2 - ((2 : ℕ) : ℝ) = -((3 : ℝ) / 2) by norm_num, Real.rpow_neg hkn0.le]
      calc Real.log (|t - ((m + k : ℤ) : ℝ)| + 3) / (1 + (t - ((m + k : ℤ) : ℝ)) ^ 2)
          ≤ (4 * (3 * (k.natAbs : ℝ) ^ ((1 : ℝ) / 2))) / ((1 / 4 : ℝ) * (k.natAbs : ℝ) ^ 2) :=
            div_le_div₀ (by positivity) (by linarith) (by positivity) hden_ge
        _ = 48 * ((k.natAbs : ℝ) ^ ((1 : ℝ) / 2) / (k.natAbs : ℝ) ^ 2) := by field_simp; ring
        _ = 48 * ((k.natAbs : ℝ) ^ ((3 : ℝ) / 2))⁻¹ := by rw [hpow]
        _ ≤ 64 * ((k.natAbs : ℝ) ^ ((3 : ℝ) / 2))⁻¹ :=
            mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have hsum_pos1 : Summable (fun n : ℕ => dom ((n : ℤ) + 1)) := by
    have heq : (fun n : ℕ => dom ((n : ℤ) + 1)) =
        fun n : ℕ => 64 * (((n + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2))⁻¹ := by
      ext n; dsimp only [dom]; have hna : ((n : ℤ) + 1).natAbs = n + 1 := by omega
      rw [hna]; simp
    rw [heq]; exact ((summable_nat_add_iff 1).mpr hp).mul_left 64
  have hsum_neg1 : Summable (fun n : ℕ => dom (-((n : ℤ) + 1))) :=
    hsum_pos1.congr fun n => by dsimp only [dom]; rw [Int.natAbs_neg]
  have hsum_nat : Summable (fun n : ℕ => dom (n : ℤ)) := by
    have h0_sum : Summable (fun n : ℕ => if n = 0 then (64 : ℝ) else 0) :=
      summable_of_ne_finset_zero (s := {0}) fun n hn => by
        have : n ≠ 0 := by simpa using hn
        simp [this]
    have hsplit : (fun n : ℕ => dom (n : ℤ)) =
        fun n : ℕ => (if n = 0 then (64 : ℝ) else 0) + 64 * ((n : ℝ) ^ ((3 : ℝ) / 2))⁻¹ := by
      ext n; dsimp only [dom]; simp only [Int.natAbs_natCast]
      rcases eq_or_ne n 0 with rfl | hn
      · simp [Real.zero_rpow (by norm_num : ((3 : ℝ) / 2) ≠ 0)]
      · simp [hn]
    rw [hsplit]; exact h0_sum.add (hp.mul_left 64)
  have hsum_dom : Summable dom := by
    rw [summable_int_iff_summable_nat_and_neg]
    exact ⟨hsum_nat, hsum_nat.congr fun n => by dsimp only [dom]; rw [Int.natAbs_neg]⟩
  have hnn : ∀ k : ℤ, 0 ≤ Real.log (|t - ((m + k : ℤ) : ℝ)| + 3) / (1 + (t - ((m + k : ℤ) : ℝ)) ^ 2) := fun k =>
    div_nonneg (Real.log_nonneg (by linarith [abs_nonneg (t - ((m + k : ℤ) : ℝ))])) (by positivity)
  have hsum_sh := Summable.of_nonneg_of_le hnn hpt hsum_dom
  have hsum_orig : Summable (fun k : ℤ => Real.log (|t - (k : ℝ)| + 3) / (1 + (t - (k : ℝ)) ^ 2)) :=
    (Equiv.addLeft m).summable_iff.mp hsum_sh
  refine ⟨hsum_orig, ?_⟩
  rw [← (Equiv.addLeft m).tsum_eq]
  change (∑' k : ℤ, Real.log (|t - ((m + k : ℤ) : ℝ)| + 3) / (1 + (t - ((m + k : ℤ) : ℝ)) ^ 2)) ≤ _
  refine (hsum_sh.tsum_le_tsum hpt hsum_dom).trans ?_
  rw [tsum_of_add_one_of_neg_add_one hsum_pos1 hsum_neg1]
  have hb1 : (∑' n : ℕ, dom ((n : ℤ) + 1)) = 64 * S32 := by
    have heq : (fun n : ℕ => dom ((n : ℤ) + 1)) =
        fun n : ℕ => 64 * (((n + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2))⁻¹ := by
      ext n; dsimp only [dom]; have hna : ((n : ℤ) + 1).natAbs = n + 1 := by omega
      rw [hna]; simp
    rw [heq, tsum_mul_left]
    have hshift := hp.tsum_eq_zero_add
    simp only [Nat.cast_zero, Real.zero_rpow (by norm_num : ((3 : ℝ) / 2) ≠ 0), inv_zero, zero_add] at hshift
    rw [← hshift]
  have hb2 : (∑' n : ℕ, dom (-((n : ℤ) + 1))) = 64 * S32 := by
    have heq : (fun n : ℕ => dom (-((n : ℤ) + 1))) = fun n : ℕ => dom ((n : ℤ) + 1) := by
      ext n; dsimp only [dom]; rw [Int.natAbs_neg]
    rw [heq, hb1]
  have hb0 : dom 0 = 64 := by simp [dom]
  linarith

/-- **Local-Count Lorentzian Bound:**
`L_full x t` is unconditionally absolutely summable for all `x, t ∈ ℝ`, with
`∑'_ρ m_ρ · 2 / (1 + (t - γ_ρ)²) ≤ C log(|t| + 3)`. -/
theorem L_full_abs_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ,
      Summable (fun ρ : Zeta23.zetaZeroConfig.carrier =>
        (Zeta23.zeroMult ρ.1 : ℝ) * (2 / (1 + (t - ρ.1.im) ^ 2))) ∧
      (∑' ρ : Zeta23.zetaZeroConfig.carrier,
        (Zeta23.zeroMult ρ.1 : ℝ) * (2 / (1 + (t - ρ.1.im) ^ 2))) ≤ C * Real.log (|t| + 3) := by
  obtain ⟨A₀, hA₀, hcount⟩ := Zeta23.RvM.zeta_local_zero_count
  obtain ⟨B, hB, hlog_sum⟩ := int_sum_log_inv_one_add_sq_le
  refine ⟨8 * A₀ * (32 + B), by positivity, fun t => ?_⟩
  have hslab_le : ∀ k : ℤ, (∑ z ∈ slabZeros k, (Zeta23.zeroMult z : ℝ) * (2 / (1 + (t - z.im) ^ 2))) ≤
      8 * A₀ * (Real.log (|t| + 3) * (1 / (1 + (t - (k : ℝ)) ^ 2)) +
        Real.log (|t - (k : ℝ)| + 3) / (1 + (t - (k : ℝ)) ^ 2)) := by
    intro k
    have hpt : ∀ z ∈ slabZeros k, (Zeta23.zeroMult z : ℝ) * (2 / (1 + (t - z.im) ^ 2)) ≤
        (Zeta23.zeroMult z : ℝ) * (8 / (1 + (t - (k : ℝ)) ^ 2)) := by
      intro z hz
      rw [mem_slabZeros_iff] at hz
      have hd1 : (z.im - (k : ℝ)) ^ 2 ≤ 1 := by nlinarith [hz.2.1, hz.2.2]
      have hq : 1 + (t - (k : ℝ)) ^ 2 ≤ 4 * (1 + (t - z.im) ^ 2) := by
        have hdecomp : t - (k : ℝ) = (t - z.im) + (z.im - (k : ℝ)) := by ring
        rw [hdecomp]
        nlinarith [sq_nonneg ((t - z.im) - (z.im - (k : ℝ)))]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    have hsum1 : (∑ z ∈ slabZeros k, (Zeta23.zeroMult z : ℝ) * (2 / (1 + (t - z.im) ^ 2))) ≤
        (Zeta23.Ncount (k : ℝ) ((k : ℝ) + 1) : ℝ) * (8 / (1 + (t - (k : ℝ)) ^ 2)) := by
      calc (∑ z ∈ slabZeros k, (Zeta23.zeroMult z : ℝ) * (2 / (1 + (t - z.im) ^ 2)))
          ≤ ∑ z ∈ slabZeros k, (Zeta23.zeroMult z : ℝ) * (8 / (1 + (t - (k : ℝ)) ^ 2)) :=
            Finset.sum_le_sum hpt
        _ = (∑ z ∈ slabZeros k, (Zeta23.zeroMult z : ℝ)) * (8 / (1 + (t - (k : ℝ)) ^ 2)) :=
            (Finset.sum_mul _ _ _).symm
        _ = (Zeta23.Ncount (k : ℝ) ((k : ℝ) + 1) : ℝ) * (8 / (1 + (t - (k : ℝ)) ^ 2)) := by
            rw [slabZeros_sum_mult]
    have hlog_split : Real.log (|(k : ℝ)| + 3) ≤ Real.log (|t| + 3) + Real.log (|t - (k : ℝ)| + 3) := by
      have hmul : |(k : ℝ)| + 3 ≤ (|t| + 3) * (|t - (k : ℝ)| + 3) := by
        have htri : |(k : ℝ)| ≤ |t| + |t - (k : ℝ)| := by
          have h := abs_sub_le (k : ℝ) t 0
          rw [sub_zero, sub_zero, abs_sub_comm] at h; linarith
        nlinarith [abs_nonneg t, abs_nonneg (t - (k : ℝ))]
      calc Real.log (|(k : ℝ)| + 3) ≤ Real.log ((|t| + 3) * (|t - (k : ℝ)| + 3)) :=
            Real.log_le_log (by positivity) hmul
        _ = Real.log (|t| + 3) + Real.log (|t - (k : ℝ)| + 3) :=
            Real.log_mul (by positivity) (by positivity)
    have hN := (hcount (k : ℝ)).trans (mul_le_mul_of_nonneg_left hlog_split (by linarith))
    calc (∑ z ∈ slabZeros k, (Zeta23.zeroMult z : ℝ) * (2 / (1 + (t - z.im) ^ 2)))
        ≤ (A₀ * (Real.log (|t| + 3) + Real.log (|t - (k : ℝ)| + 3))) * (8 / (1 + (t - (k : ℝ)) ^ 2)) :=
          hsum1.trans (mul_le_mul_of_nonneg_right hN (by positivity))
      _ = 8 * A₀ * (Real.log (|t| + 3) * (1 / (1 + (t - (k : ℝ)) ^ 2)) +
          Real.log (|t - (k : ℝ)| + 3) / (1 + (t - (k : ℝ)) ^ 2)) := by ring
  obtain ⟨hs1, hb1⟩ := int_sum_inv_one_add_sq_le t
  obtain ⟨hs2, hb2⟩ := hlog_sum t
  have hmaj_sum : Summable (fun k : ℤ => 8 * A₀ * (Real.log (|t| + 3) * (1 / (1 + (t - (k : ℝ)) ^ 2)) +
      Real.log (|t - (k : ℝ)| + 3) / (1 + (t - (k : ℝ)) ^ 2))) :=
    ((hs1.mul_left _).add hs2).mul_left _
  have hslab_sum : Summable (fun k : ℤ => ∑ z ∈ slabZeros k, (Zeta23.zeroMult z : ℝ) * (2 / (1 + (t - z.im) ^ 2))) :=
    Summable.of_nonneg_of_le (fun _ => Finset.sum_nonneg fun _ _ => by positivity) hslab_le hmaj_sum
  obtain ⟨hcz, htz⟩ := zero_sum_slab_bound (fun z => by positivity) hslab_sum
  refine ⟨hcz, htz.trans ((hslab_sum.tsum_le_tsum hslab_le hmaj_sum).trans ?_)⟩
  rw [tsum_mul_left, Summable.tsum_add (hs1.mul_left _) hs2, tsum_mul_left]
  have hlog1 : (1 : ℝ) ≤ Real.log (|t| + 3) := by
    have : Real.exp 1 ≤ |t| + 3 := by linarith [abs_nonneg t, Real.exp_one_lt_d9]
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) this
  have hb_comb : Real.log (|t| + 3) * (∑' k : ℤ, (1 : ℝ) / (1 + (t - (k : ℝ)) ^ 2)) +
      (∑' k : ℤ, Real.log (|t - (k : ℝ)| + 3) / (1 + (t - (k : ℝ)) ^ 2)) ≤
      (32 + B) * Real.log (|t| + 3) := by
    have h1 := mul_le_mul_of_nonneg_left hb1 (by linarith : 0 ≤ Real.log (|t| + 3))
    nlinarith
  have hmul := mul_le_mul_of_nonneg_left hb_comb (by positivity : 0 ≤ 8 * A₀)
  linarith

lemma L_full_summable (x t : ℝ) :
    Summable (fun ρ : Zeta23.zetaZeroConfig.carrier =>
      (Zeta23.zeroMult ρ.1 : ℂ) *
        ((2 : ℂ) * Complex.exp (Complex.I * ((ρ.1.im * Real.log x : ℝ) : ℂ)) /
          (((1 + (t - ρ.1.im) ^ 2 : ℝ) : ℂ)))) := by
  obtain ⟨_, _, h⟩ := L_full_abs_bound
  refine Summable.of_norm ((h t).1.congr fun ρ => ?_)
  rw [norm_mul, Complex.norm_natCast, norm_div, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num,
    show Complex.I * ((ρ.1.im * Real.log x : ℝ) : ℂ) = ((ρ.1.im * Real.log x : ℝ) : ℂ) * Complex.I by ring,
    Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity : (0 : ℝ) < 1 + (t - ρ.1.im) ^ 2)]

lemma L_full_norm_le :
    ∃ C : ℝ, 0 < C ∧ ∀ x t : ℝ, ‖L_full x t‖ ≤ C * Real.log (|t| + 3) := by
  obtain ⟨C, hC, h⟩ := L_full_abs_bound
  refine ⟨C, hC, fun x t => ?_⟩
  have hnorm : ∀ ρ : Zeta23.zetaZeroConfig.carrier,
      ‖(Zeta23.zeroMult ρ.1 : ℂ) *
        ((2 : ℂ) * Complex.exp (Complex.I * ((ρ.1.im * Real.log x : ℝ) : ℂ)) /
          (((1 + (t - ρ.1.im) ^ 2 : ℝ) : ℂ)))‖ =
      (Zeta23.zeroMult ρ.1 : ℝ) * (2 / (1 + (t - ρ.1.im) ^ 2)) := by
    intro ρ
    rw [norm_mul, Complex.norm_natCast, norm_div, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num,
      show Complex.I * ((ρ.1.im * Real.log x : ℝ) : ℂ) = ((ρ.1.im * Real.log x : ℝ) : ℂ) * Complex.I by ring,
      Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity : (0 : ℝ) < 1 + (t - ρ.1.im) ^ 2)]
  exact (norm_tsum_le_tsum_norm (L_full_summable x t).norm).trans
    (by simp_rw [hnorm]; exact (h t).2)

/-- Uniform bound on `A_T(x, T, t)` for ALL `t ∈ ℝ` (including `t ∉ [T, 2T]`):
`‖A_T x T t‖ ≤ C log(2T + 3)`. -/
lemma A_T_norm_le :
    ∃ C : ℝ, 0 < C ∧ ∀ x T t : ℝ, 4 ≤ T → ‖A_T x T t‖ ≤ C * Real.log (2 * T + 3) := by
  obtain ⟨A₀, hA₀, hcount⟩ := Zeta23.RvM.zeta_local_zero_count
  refine ⟨256 * A₀, by positivity, fun x T t hT => ?_⟩
  have hnorm : ‖A_T x T t‖ ≤ ∑ ρ ∈ dyadicZeros T, (Zeta23.zeroMult ρ : ℝ) * (2 / (1 + (t - ρ.im) ^ 2)) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ρ _ => ?_)
    rw [norm_mul, Complex.norm_natCast, norm_div, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num,
      show Complex.I * ((ρ.im * Real.log x : ℝ) : ℂ) = ((ρ.im * Real.log x : ℝ) : ℂ) * Complex.I by ring,
      Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity : (0 : ℝ) < 1 + (t - ρ.im) ^ 2)]
  set fslab : ℂ → ℤ := fun ρ => ⌈ρ.im⌉ - 1
  set K : Finset ℤ := (dyadicZeros T).image fslab
  have hgrp : (∑ ρ ∈ dyadicZeros T, (Zeta23.zeroMult ρ : ℝ) * (2 / (1 + (t - ρ.im) ^ 2))) ≤
      ∑ k ∈ K, (8 * A₀ * Real.log (2 * T + 3)) * (1 / (1 + (t - (k : ℝ)) ^ 2)) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fslab) (fun ρ hρ => Finset.mem_image_of_mem fslab hρ)]
    refine Finset.sum_le_sum fun k hk => ?_
    rcases Finset.mem_image.mp hk with ⟨ρ₀, hρ₀, rfl⟩
    set k : ℤ := fslab ρ₀
    have hρ₀m := mem_dyadicZeros_iff.mp hρ₀
    have hk_abs : |(k : ℝ)| ≤ 2 * T := by
      have h1 : (k : ℝ) < ρ₀.im := by dsimp only [k, fslab]; push_cast; linarith [Int.ceil_lt_add_one ρ₀.im]
      have h2 : ρ₀.im ≤ (k : ℝ) + 1 := by dsimp only [k, fslab]; push_cast; linarith [Int.le_ceil ρ₀.im]
      rw [abs_le]; constructor <;> linarith
    have hsub : (dyadicZeros T).filter (fun ρ => fslab ρ = k) ⊆ slabZeros k := by
      intro z hz
      rcases Finset.mem_filter.mp hz with ⟨hzD, hzk⟩
      rw [mem_slabZeros_iff]
      refine ⟨(mem_dyadicZeros_iff.mp hzD).1, ?_, ?_⟩
      · rw [← hzk]; dsimp only [fslab]; push_cast; linarith [Int.ceil_lt_add_one z.im]
      · rw [← hzk]; dsimp only [fslab]; push_cast; linarith [Int.le_ceil z.im]
    calc ∑ ρ ∈ (dyadicZeros T).filter (fun ρ => fslab ρ = k),
            (Zeta23.zeroMult ρ : ℝ) * (2 / (1 + (t - ρ.im) ^ 2))
        ≤ ∑ z ∈ slabZeros k, (Zeta23.zeroMult z : ℝ) * (2 / (1 + (t - z.im) ^ 2)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ ≤ ∑ z ∈ slabZeros k, (Zeta23.zeroMult z : ℝ) * (8 / (1 + (t - (k : ℝ)) ^ 2)) := by
          refine Finset.sum_le_sum fun z hz => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          rw [mem_slabZeros_iff] at hz
          have hd1 : (z.im - (k : ℝ)) ^ 2 ≤ 1 := by nlinarith [hz.2.1, hz.2.2]
          have hdecomp : t - (k : ℝ) = (t - z.im) + (z.im - (k : ℝ)) := by ring
          rw [div_le_div_iff₀ (by positivity) (by positivity), hdecomp]
          nlinarith [sq_nonneg ((t - z.im) - (z.im - (k : ℝ)))]
      _ = (Zeta23.Ncount (k : ℝ) ((k : ℝ) + 1) : ℝ) * (8 / (1 + (t - (k : ℝ)) ^ 2)) := by
          rw [← Finset.sum_mul, slabZeros_sum_mult]
      _ ≤ (A₀ * Real.log (2 * T + 3)) * (8 / (1 + (t - (k : ℝ)) ^ 2)) := by
          have hN := (hcount (k : ℝ)).trans
            (mul_le_mul_of_nonneg_left
              (Real.log_le_log (by positivity) (by linarith : |(k : ℝ)| + 3 ≤ 2 * T + 3)) (by linarith))
          exact mul_le_mul_of_nonneg_right hN (by positivity)
      _ = (8 * A₀ * Real.log (2 * T + 3)) * (1 / (1 + (t - (k : ℝ)) ^ 2)) := by ring
  obtain ⟨hs, hb⟩ := int_sum_inv_one_add_sq_le t
  calc ‖A_T x T t‖
      ≤ ∑ k ∈ K, (8 * A₀ * Real.log (2 * T + 3)) * (1 / (1 + (t - (k : ℝ)) ^ 2)) := hnorm.trans hgrp
    _ = (8 * A₀ * Real.log (2 * T + 3)) * ∑ k ∈ K, (1 / (1 + (t - (k : ℝ)) ^ 2)) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ (8 * A₀ * Real.log (2 * T + 3)) * ∑' k : ℤ, (1 / (1 + (t - (k : ℝ)) ^ 2)) :=
        mul_le_mul_of_nonneg_left (hs.sum_le_tsum K fun _ _ => by positivity)
          (mul_nonneg (by positivity) (Real.log_nonneg (by linarith)))
    _ ≤ (8 * A₀ * Real.log (2 * T + 3)) * 32 :=
        mul_le_mul_of_nonneg_left hb (mul_nonneg (by positivity) (Real.log_nonneg (by linarith)))
    _ = 256 * A₀ * Real.log (2 * T + 3) := by ring

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `L_full_summable` holds unconditionally at `x = 1, t = 0`. -/
example : Summable (fun ρ : Zeta23.zetaZeroConfig.carrier =>
    (Zeta23.zeroMult ρ.1 : ℂ) *
      ((2 : ℂ) * Complex.exp (Complex.I * ((ρ.1.im * Real.log 1 : ℝ) : ℂ)) /
        (((1 + (0 - ρ.1.im) ^ 2 : ℝ) : ℂ)))) :=
  L_full_summable 1 0

end HardGapBarrier1.SubHorizonRS2
