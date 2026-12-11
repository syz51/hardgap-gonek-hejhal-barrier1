/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
/-
Section (`standalone formalization`): Dyadic Pair-Correlation Explicit Formula — Part 1c.
Pure-Mathlib Lean 4 (`v4.36.0`), zero `sorry`, zero custom axioms.

Completes `2306.04799` Lemma 4 (`lemma4_dyadic_truncation`):
- Inner tail `L¹` bound `∫_T^{2T} ‖L_full x t - A_T x T t‖ dt ≤ C (log T)²`
- Full dyadic truncation `|(∫_T^{2T} ‖L_full x t‖² dt) - 2π F_raw x T| ≤ C (log T)³`
-/
import HardGapBarrier1.SubHorizonRS2.T2B_DyadicExplicitPart1b

set_option autoImplicit false

namespace HardGapBarrier1.SubHorizonRS2

open Complex MeasureTheory Filter Topology Set
open scoped BigOperators

noncomputable section

/-- Slab-wise tail weight for zeros outside `(T, 2T]` integrated over `[T, 2T]`. -/
private def tailIntBound (T γ : ℝ) : ℝ :=
  if T < γ ∧ γ ≤ 2 * T then 0
  else if γ ≤ T then 2 * min (T / (1 + (T - γ) ^ 2)) (4 / (1 + (T - γ)))
  else 2 * min (T / (1 + (γ - 2 * T) ^ 2)) (4 / (1 + (γ - 2 * T)))

private lemma tailIntBound_nonneg {T : ℝ} (hT : 0 < T) (γ : ℝ) : 0 ≤ tailIntBound T γ := by
  unfold tailIntBound
  split_ifs with h1 h2
  · exact le_rfl
  · exact mul_nonneg (by norm_num) (le_min (by positivity) (div_nonneg (by norm_num) (by linarith)))
  · push Not at h1 h2
    have hgt : 2 * T < γ := h1 h2
    exact mul_nonneg (by norm_num) (le_min (by positivity) (div_nonneg (by norm_num) (by linarith)))

/-- Bound `∑_{k : ℤ} ∑_{z ∈ slabZeros k} m_z * tailIntBound T z.im ≤ C (log T)²` for `T ≥ 4`. -/
private lemma tail_slab_sum_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 4 ≤ T →
      Summable (fun k : ℤ => ∑ z ∈ slabZeros k, (Zeta23.zeroMult z : ℝ) * tailIntBound T z.im) ∧
      (∑' k : ℤ, ∑ z ∈ slabZeros k, (Zeta23.zeroMult z : ℝ) * tailIntBound T z.im) ≤
        C * (Real.log T) ^ 2 := by
  obtain ⟨A₀, hA₀, hcount⟩ := Zeta23.RvM.zeta_local_zero_count
  refine ⟨1024 * A₀, by positivity, fun T hT => ?_⟩
  have hT0 : 0 < T := by linarith
  have hlogT_ge1 : (1 : ℝ) ≤ Real.log T := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hlog2T : Real.log (2 * T + 3) ≤ 3 * Real.log T := by
    have hT2 : 16 ≤ T ^ 2 := by nlinarith
    calc Real.log (2 * T + 3) ≤ Real.log (T ^ 3) := Real.log_le_log (by linarith) (by nlinarith)
      _ = 3 * Real.log T := by rw [Real.log_pow]; ring
  obtain ⟨⟨hs1, hb1⟩, ⟨hs2, hb2⟩⟩ := telescope_tail_sums (by linarith : 1 ≤ T)
  let f : ℤ → ℝ := fun k => ∑ z ∈ slabZeros k, (Zeta23.zeroMult z : ℝ) * tailIntBound T z.im
  have hf_nn : ∀ k : ℤ, 0 ≤ f k := fun k => Finset.sum_nonneg fun z _ => mul_nonneg (Nat.cast_nonneg _) (tailIntBound_nonneg hT0 _)
  let g_far : ℕ → ℝ := fun u =>
    32 * A₀ * (Real.log T * (T / (T + (u : ℝ) + 1) ^ 2) + Real.sqrt T / (T + (u : ℝ) + 1) ^ ((3 : ℝ) / 2))
  have hg_far_sum : Summable g_far := ((hs1.mul_left _).add hs2).mul_left _
  have hg_far_bd : (∑' u : ℕ, g_far u) ≤ 96 * A₀ * Real.log T := by
    dsimp only [g_far]; rw [tsum_mul_left, Summable.tsum_add (hs1.mul_left _) hs2, tsum_mul_left]
    have h1 : Real.log T * ∑' u : ℕ, T / (T + (u : ℝ) + 1) ^ 2 ≤ Real.log T * 1 := mul_le_mul_of_nonneg_left hb1 (by linarith)
    nlinarith
  have hlog_far : ∀ (u : ℕ), Real.log (4 * (T + (u : ℝ) + 1)) ≤ 4 * Real.log T + 8 * ((T + (u : ℝ) + 1) / T) ^ ((1 : ℝ) / 2) := by
    intro u; have hpos : 0 < T + (u : ℝ) + 1 := by positivity
    rw [show 4 * (T + (u : ℝ) + 1) = (4 * T) * ((T + (u : ℝ) + 1) / T) by field_simp [hT0.ne'], Real.log_mul (by positivity) (by positivity)]
    have h1 : Real.log (4 * T) ≤ 4 * Real.log T := by
      have hT2 : 16 ≤ T ^ 2 := by nlinarith
      have hT3 : 64 ≤ T ^ 3 := by nlinarith
      calc Real.log (4 * T) ≤ Real.log (T ^ 4) := Real.log_le_log (by positivity) (by nlinarith)
        _ = 4 * Real.log T := by rw [Real.log_pow]; ring
    have h2 : Real.log ((T + (u : ℝ) + 1) / T) ≤ 8 * ((T + (u : ℝ) + 1) / T) ^ ((1 : ℝ) / 2) := by
      have hq : 0 < (T + (u : ℝ) + 1) / T := by positivity
      have hl := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hq ((1 : ℝ) / 2))
      rw [Real.log_rpow hq] at hl; linarith [show 0 ≤ ((T + (u : ℝ) + 1) / T) ^ ((1 : ℝ) / 2) by positivity]
    linarith
  have hfar_term : ∀ (u : ℕ), A₀ * Real.log (4 * (T + (u : ℝ) + 1)) * (2 * (T / (T + (u : ℝ) + 1) ^ 2)) ≤ g_far u := by
    intro u; have hpos : 0 < T + (u : ℝ) + 1 := by positivity
    have hpow : ((T + (u : ℝ) + 1) / T) ^ ((1 : ℝ) / 2) * (T / (T + (u : ℝ) + 1) ^ 2) =
        Real.sqrt T / (T + (u : ℝ) + 1) ^ ((3 : ℝ) / 2) := by
      rw [Real.div_rpow hpos.le hT0.le, ← Real.sqrt_eq_rpow T]
      have hp2 : (T + (u : ℝ) + 1) ^ ((1 : ℝ) / 2) / (T + (u : ℝ) + 1) ^ 2 = ((T + (u : ℝ) + 1) ^ ((3 : ℝ) / 2))⁻¹ := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_sub hpos, show (1 : ℝ) / 2 - ((2 : ℕ) : ℝ) = -((3 : ℝ) / 2) by norm_num, Real.rpow_neg hpos.le]
      have hdiv_sq : T / Real.sqrt T = Real.sqrt T := by rw [div_eq_iff (Real.sqrt_pos.mpr hT0).ne', Real.mul_self_sqrt hT0.le]
      calc (T + (u : ℝ) + 1) ^ ((1 : ℝ) / 2) / Real.sqrt T * (T / (T + (u : ℝ) + 1) ^ 2)
          = (T / Real.sqrt T) * ((T + (u : ℝ) + 1) ^ ((1 : ℝ) / 2) / (T + (u : ℝ) + 1) ^ 2) := by ring
        _ = Real.sqrt T * ((T + (u : ℝ) + 1) ^ ((3 : ℝ) / 2))⁻¹ := by rw [hdiv_sq, hp2]
        _ = Real.sqrt T / (T + (u : ℝ) + 1) ^ ((3 : ℝ) / 2) := (div_eq_mul_inv _ _).symm
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hlog_far u) (by linarith : 0 ≤ A₀))
      (by positivity : 0 ≤ 2 * (T / (T + (u : ℝ) + 1) ^ 2))
    refine h1.trans ?_; dsimp only [g_far]
    rw [show A₀ * (4 * Real.log T + 8 * ((T + (u : ℝ) + 1) / T) ^ ((1 : ℝ) / 2)) * (2 * (T / (T + (u : ℝ) + 1) ^ 2)) =
        8 * A₀ * (Real.log T * (T / (T + (u : ℝ) + 1) ^ 2)) + 16 * A₀ * (((T + (u : ℝ) + 1) / T) ^ ((1 : ℝ) / 2) * (T / (T + (u : ℝ) + 1) ^ 2)) by ring, hpow]
    nlinarith [show 0 ≤ Real.log T * (T / (T + (u : ℝ) + 1) ^ 2) by positivity,
      show 0 ≤ Real.sqrt T / (T + (u : ℝ) + 1) ^ ((3 : ℝ) / 2) by positivity]
  have hfar_slab : ∀ (k : ℤ) (u : ℕ), |(k : ℝ)| + 3 ≤ 4 * (T + (u : ℝ) + 1) →
      (∀ z ∈ slabZeros k, tailIntBound T z.im ≤ 2 * (T / (T + (u : ℝ) + 1) ^ 2)) → f k ≤ g_far u := by
    intro k u hk_abs hpt
    have hN := (hcount (k : ℝ)).trans (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) hk_abs) (by linarith))
    calc f k ≤ ∑ z ∈ slabZeros k, (Zeta23.zeroMult z : ℝ) * (2 * (T / (T + (u : ℝ) + 1) ^ 2)) :=
          Finset.sum_le_sum fun z hz => mul_le_mul_of_nonneg_left (hpt z hz) (Nat.cast_nonneg _)
      _ = (Zeta23.Ncount (k : ℝ) ((k : ℝ) + 1) : ℝ) * (2 * (T / (T + (u : ℝ) + 1) ^ 2)) := by
          rw [← Finset.sum_mul, slabZeros_sum_mult]
      _ ≤ (A₀ * Real.log (4 * (T + (u : ℝ) + 1))) * (2 * (T / (T + (u : ℝ) + 1) ^ 2)) :=
          mul_le_mul_of_nonneg_right hN (by positivity)
      _ ≤ g_far u := hfar_term u
  set M_hi : ℤ := ⌊3 * T⌋ + 1; set F_mid : Finset ℤ := Finset.Icc (-1 : ℤ) M_hi
  have hf_farL : ∀ u : ℕ, f (-(u : ℤ) - 2) ≤ g_far u := by
    intro u; set k : ℤ := -(u : ℤ) - 2
    refine hfar_slab k u (by have hk : (k : ℝ) = -((u : ℝ) + 2) := by dsimp only [k]; push_cast; ring
                             rw [hk, abs_neg, abs_of_pos (by positivity)]; linarith) fun z hz => ?_
    rw [mem_slabZeros_iff] at hz
    have hk1 : (k : ℝ) + 1 = -(u : ℝ) - 1 := by dsimp only [k]; push_cast; ring
    have hzim : z.im ≤ T := by linarith [hz.2.2]
    have hnot : ¬(T < z.im ∧ z.im ≤ 2 * T) := fun h => by linarith [h.1]
    unfold tailIntBound; simp only [hnot, ↓reduceIte, hzim]
    exact mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (div_le_div_of_nonneg_left hT0.le (by positivity) (by nlinarith [hz.2.2]))) (by norm_num)
  have hf_farR : ∀ u : ℕ, f (M_hi + 1 + (u : ℤ)) ≤ g_far u := by
    intro u; set k : ℤ := M_hi + 1 + (u : ℤ)
    have hk_ge : 3 * T + (u : ℝ) + 1 ≤ (k : ℝ) := by have := Int.lt_floor_add_one (3 * T); dsimp only [k, M_hi]; push_cast; linarith
    refine hfar_slab k u (by have := Int.floor_le (3 * T); rw [abs_of_pos (by linarith)]; dsimp only [k, M_hi]; push_cast; linarith) fun z hz => ?_
    rw [mem_slabZeros_iff] at hz
    have hnot1 : ¬(T < z.im ∧ z.im ≤ 2 * T) := fun h => by linarith [hz.2.1, h.2]
    have hnot2 : ¬(z.im ≤ T) := by linarith [hz.2.1]
    unfold tailIntBound; simp only [hnot1, hnot2, ↓reduceIte]
    exact mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (div_le_div_of_nonneg_left hT0.le (by positivity) (by nlinarith [hz.2.1]))) (by norm_num)
  -- Bound the finite middle sum `∑ k ∈ F_mid, f k ≤ 512 * A₀ * (log T)²`
  have hmid_bd : ∑ k ∈ F_mid, f k ≤ 512 * A₀ * (Real.log T) ^ 2 := by
    have hlog3T : Real.log (3 * T + 5) ≤ 4 * Real.log T := by
      have hT2 : 16 ≤ T ^ 2 := by nlinarith
      have hT3 : 64 ≤ T ^ 3 := by nlinarith
      calc Real.log (3 * T + 5) ≤ Real.log (T ^ 4) := Real.log_le_log (by linarith) (by nlinarith)
        _ = 4 * Real.log T := by rw [Real.log_pow]; ring
    set N_mid : ℕ := ⌈T⌉₊ + 4
    have hlogNm : Real.log (N_mid : ℝ) ≤ 2 * Real.log T := by
      have hceil : (⌈T⌉₊ : ℝ) < T + 1 := Nat.ceil_lt_add_one (by linarith)
      calc Real.log (N_mid : ℝ) ≤ Real.log (T ^ 2) := Real.log_le_log (by positivity) (by dsimp only [N_mid]; push_cast; nlinarith)
        _ = 2 * Real.log T := by rw [Real.log_pow]; ring
    have hharm : ∑ j ∈ Finset.range N_mid, (1 : ℝ) / ((j : ℝ) + 1) ≤ 3 * Real.log T :=
      (harmonic_sum_le N_mid (by omega)).trans (by linarith)
    have hf_mid_le : ∀ k ∈ F_mid, f k ≤
        16 * A₀ * Real.log (3 * T + 5) *
          ((if k ≤ ⌊T⌋ then (1 : ℝ) / ((⌊T⌋ - k).toNat + 1 : ℕ) else 0) +
           (if ⌊2 * T⌋ ≤ k then (1 : ℝ) / ((k - ⌊2 * T⌋).toNat + 1 : ℕ) else 0)) := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      have hk_abs : |(k : ℝ)| + 3 ≤ 3 * T + 5 := by
        have hfl := Int.floor_le (3 * T)
        have hk1 : (-1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
        have hk2 : (k : ℝ) ≤ (M_hi : ℝ) := by exact_mod_cast hk.2
        dsimp only [M_hi] at hk2; push_cast at hk2
        have habs : |(k : ℝ)| ≤ 3 * T + 2 := abs_le.mpr ⟨by linarith, by linarith⟩
        linarith
      have hNk : (Zeta23.Ncount (k : ℝ) ((k : ℝ) + 1) : ℝ) ≤ A₀ * Real.log (3 * T + 5) :=
        (hcount (k : ℝ)).trans (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) hk_abs) (by linarith))
      by_cases hL : k ≤ ⌊T⌋
      · have hpt : ∀ z ∈ slabZeros k, (Zeta23.zeroMult z : ℝ) * tailIntBound T z.im ≤
            (Zeta23.zeroMult z : ℝ) * (16 / (((⌊T⌋ - k).toNat + 1 : ℕ) : ℝ)) := by
          intro z hz; rw [mem_slabZeros_iff] at hz
          have hnot2 : ¬(2 * T < z.im) := by
            have hfl := Int.floor_le T; have hkl : (k : ℝ) ≤ (⌊T⌋ : ℝ) := by exact_mod_cast hL
            linarith [hz.2.2]
          unfold tailIntBound
          split_ifs with h1 h2
          · simp only [mul_zero]; positivity
          · rw [show (16 : ℝ) / (((⌊T⌋ - k).toNat + 1 : ℕ) : ℝ) = 2 * (8 / (((⌊T⌋ - k).toNat + 1 : ℕ) : ℝ)) by ring]
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans ?_) (by norm_num)) (Nat.cast_nonneg _)
            have hd : (((⌊T⌋ - k).toNat : ℕ) : ℝ) ≤ (⌊T⌋ : ℝ) - (k : ℝ) := by
              have : ((⌊T⌋ - k).toNat : ℤ) = ⌊T⌋ - k := Int.toNat_of_nonneg (by omega)
              exact_mod_cast this.le
            have hfl := Int.floor_le T
            have h2x : (((⌊T⌋ - k).toNat + 1 : ℕ) : ℝ) ≤ 2 * (1 + (T - z.im)) := by
              by_cases h0 : (⌊T⌋ - k).toNat = 0
              · rw [h0]; norm_num; linarith
              · have h1' : (1 : ℝ) ≤ ((⌊T⌋ - k).toNat : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0
                push_cast; linarith [hz.2.2]
            rw [div_le_div_iff₀ (by linarith) (by positivity)]; linarith
          · push Not at h1 h2; exact absurd (h1 h2) hnot2
        have hsum := (Finset.sum_le_sum hpt).trans (by rw [← Finset.sum_mul, slabZeros_sum_mult])
        have h1 := hsum.trans (mul_le_mul_of_nonneg_right hNk (by positivity))
        simp only [hL, ↓reduceIte]
        have h2 : (0 : ℝ) ≤ if ⌊2 * T⌋ ≤ k then (1 : ℝ) / ((k - ⌊2 * T⌋).toNat + 1 : ℕ) else 0 := by
          split_ifs <;> positivity
        have hnn : 0 ≤ 16 * A₀ * Real.log (3 * T + 5) := mul_nonneg (by positivity) (Real.log_nonneg (by linarith))
        have hr : A₀ * Real.log (3 * T + 5) * (16 / (((⌊T⌋ - k).toNat + 1 : ℕ) : ℝ)) =
            16 * A₀ * Real.log (3 * T + 5) * (1 / (((⌊T⌋ - k).toNat + 1 : ℕ) : ℝ)) := by ring
        nlinarith
      · by_cases hR : ⌊2 * T⌋ ≤ k
        · have hpt : ∀ z ∈ slabZeros k, (Zeta23.zeroMult z : ℝ) * tailIntBound T z.im ≤
              (Zeta23.zeroMult z : ℝ) * (16 / (((k - ⌊2 * T⌋).toNat + 1 : ℕ) : ℝ)) := by
            intro z hz; rw [mem_slabZeros_iff] at hz
            have hgtT : T < z.im := by
              have := Int.lt_floor_add_one T; have : (⌊T⌋ : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (by omega : ⌊T⌋ + 1 ≤ k)
              linarith [hz.2.1]
            unfold tailIntBound
            split_ifs with h1 h2
            · simp only [mul_zero]; positivity
            · linarith
            · push Not at h1 h2
              have hgt2T : 2 * T < z.im := h1 h2
              rw [show (16 : ℝ) / (((k - ⌊2 * T⌋).toNat + 1 : ℕ) : ℝ) = 2 * (8 / (((k - ⌊2 * T⌋).toNat + 1 : ℕ) : ℝ)) by ring]
              refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans ?_) (by norm_num)) (Nat.cast_nonneg _)
              have hd : (((k - ⌊2 * T⌋).toNat : ℕ) : ℝ) = (k : ℝ) - (⌊2 * T⌋ : ℝ) := by
                have : ((k - ⌊2 * T⌋).toNat : ℤ) = k - ⌊2 * T⌋ := Int.toNat_of_nonneg (by omega)
                exact_mod_cast this
              have hfl := Int.lt_floor_add_one (2 * T)
              have h2x : (((k - ⌊2 * T⌋).toNat + 1 : ℕ) : ℝ) ≤ 2 * (1 + (z.im - 2 * T)) := by
                by_cases h0 : (k - ⌊2 * T⌋).toNat = 0
                · rw [h0]; norm_num; linarith
                · have h1' : (1 : ℝ) ≤ ((k - ⌊2 * T⌋).toNat : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0
                  push_cast; linarith [hz.2.1]
              rw [div_le_div_iff₀ (by linarith) (by positivity)]; linarith
          have hsum := (Finset.sum_le_sum hpt).trans (by rw [← Finset.sum_mul, slabZeros_sum_mult])
          have h1 := hsum.trans (mul_le_mul_of_nonneg_right hNk (by positivity))
          simp only [hL, hR, ↓reduceIte, zero_add]
          have hr : A₀ * Real.log (3 * T + 5) * (16 / (((k - ⌊2 * T⌋).toNat + 1 : ℕ) : ℝ)) =
              16 * A₀ * Real.log (3 * T + 5) * (1 / (((k - ⌊2 * T⌋).toNat + 1 : ℕ) : ℝ)) := by ring
          linarith
        · have hfk0 : f k = 0 := by
            refine Finset.sum_eq_zero fun z hz => ?_
            rw [mem_slabZeros_iff] at hz
            have h1 : T < z.im := by
              have := Int.lt_floor_add_one T; have : (⌊T⌋ : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (by omega : ⌊T⌋ + 1 ≤ k)
              linarith [hz.2.1]
            have h2 : z.im ≤ 2 * T := by
              have := Int.floor_le (2 * T); have : (k : ℝ) + 1 ≤ (⌊2 * T⌋ : ℝ) := by exact_mod_cast (by omega : k + 1 ≤ ⌊2 * T⌋)
              linarith [hz.2.2]
            simp [tailIntBound, h1, h2]
          rw [hfk0]; simp [hL, hR]
    have hsum1 : ∑ k ∈ F_mid, (if k ≤ ⌊T⌋ then (1 : ℝ) / (((⌊T⌋ - k).toNat + 1 : ℕ) : ℝ) else 0) ≤
        ∑ j ∈ Finset.range N_mid, (1 : ℝ) / ((j : ℝ) + 1) := by
      rw [← Finset.sum_filter]
      have hinj : Set.InjOn (fun k : ℤ => (⌊T⌋ - k).toNat) (F_mid.filter (fun k => k ≤ ⌊T⌋)) := by
        intro a ha b hb hab
        have ha' : a ≤ ⌊T⌋ := (Finset.mem_filter.mp ha).2; have hb' : b ≤ ⌊T⌋ := (Finset.mem_filter.mp hb).2
        have ea : ((⌊T⌋ - a).toNat : ℤ) = ⌊T⌋ - a := Int.toNat_of_nonneg (by omega)
        have eb : ((⌊T⌋ - b).toNat : ℤ) = ⌊T⌋ - b := Int.toNat_of_nonneg (by omega)
        have hab_z : ((⌊T⌋ - a).toNat : ℤ) = ((⌊T⌋ - b).toNat : ℤ) := congrArg Nat.cast hab; omega
      have hsub : (F_mid.filter (fun k => k ≤ ⌊T⌋)).image (fun k => (⌊T⌋ - k).toNat) ⊆ Finset.range N_mid := by
        intro j hj; rcases Finset.mem_image.mp hj with ⟨k, hk, rfl⟩
        simp only [Finset.mem_filter] at hk
        have hk1 : (-1 : ℤ) ≤ k := (Finset.mem_Icc.mp hk.1).1
        rw [Finset.mem_range]
        have hfl_z : ⌊T⌋ ≤ (⌈T⌉₊ : ℤ) := by exact_mod_cast (Int.floor_le T).trans (Nat.le_ceil T)
        dsimp only [N_mid]; omega
      calc ∑ k ∈ F_mid.filter (fun k => k ≤ ⌊T⌋), (1 : ℝ) / (((⌊T⌋ - k).toNat + 1 : ℕ) : ℝ)
          = ∑ j ∈ (F_mid.filter (fun k => k ≤ ⌊T⌋)).image (fun k => (⌊T⌋ - k).toNat), (1 : ℝ) / ((j : ℝ) + 1) := by
            rw [Finset.sum_image (fun a ha b hb hab => hinj ha hb hab)]
            refine Finset.sum_congr rfl fun k _ => by push_cast; rfl
        _ ≤ ∑ j ∈ Finset.range N_mid, (1 : ℝ) / ((j : ℝ) + 1) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    have hsum2 : ∑ k ∈ F_mid, (if ⌊2 * T⌋ ≤ k then (1 : ℝ) / (((k - ⌊2 * T⌋).toNat + 1 : ℕ) : ℝ) else 0) ≤
        ∑ j ∈ Finset.range N_mid, (1 : ℝ) / ((j : ℝ) + 1) := by
      rw [← Finset.sum_filter]
      have hinj : Set.InjOn (fun k : ℤ => (k - ⌊2 * T⌋).toNat) (F_mid.filter (fun k => ⌊2 * T⌋ ≤ k)) := by
        intro a ha b hb hab
        have ha' : ⌊2 * T⌋ ≤ a := (Finset.mem_filter.mp ha).2; have hb' : ⌊2 * T⌋ ≤ b := (Finset.mem_filter.mp hb).2
        have ea : ((a - ⌊2 * T⌋).toNat : ℤ) = a - ⌊2 * T⌋ := Int.toNat_of_nonneg (by omega)
        have eb : ((b - ⌊2 * T⌋).toNat : ℤ) = b - ⌊2 * T⌋ := Int.toNat_of_nonneg (by omega)
        have hab_z : ((a - ⌊2 * T⌋).toNat : ℤ) = ((b - ⌊2 * T⌋).toNat : ℤ) := congrArg Nat.cast hab; omega
      have hsub : (F_mid.filter (fun k => ⌊2 * T⌋ ≤ k)).image (fun k => (k - ⌊2 * T⌋).toNat) ⊆ Finset.range N_mid := by
        intro j hj; rcases Finset.mem_image.mp hj with ⟨k, hk, rfl⟩
        simp only [Finset.mem_filter] at hk
        have hk2 : k ≤ M_hi := (Finset.mem_Icc.mp hk.1).2
        rw [Finset.mem_range]
        have hfl2 := Int.lt_floor_add_one (2 * T); have hfl3 := Int.floor_le (3 * T); have hceil := Nat.le_ceil T
        have hdiff_z : M_hi - ⌊2 * T⌋ < (⌈T⌉₊ : ℤ) + 3 := by
          exact_mod_cast (show (M_hi : ℝ) - (⌊2 * T⌋ : ℝ) < (⌈T⌉₊ : ℝ) + 3 by dsimp only [M_hi]; push_cast; linarith)
        dsimp only [N_mid]; omega
      calc ∑ k ∈ F_mid.filter (fun k => ⌊2 * T⌋ ≤ k), (1 : ℝ) / (((k - ⌊2 * T⌋).toNat + 1 : ℕ) : ℝ)
          = ∑ j ∈ (F_mid.filter (fun k => ⌊2 * T⌋ ≤ k)).image (fun k => (k - ⌊2 * T⌋).toNat), (1 : ℝ) / ((j : ℝ) + 1) := by
            rw [Finset.sum_image (fun a ha b hb hab => hinj ha hb hab)]
            refine Finset.sum_congr rfl fun k _ => by push_cast; rfl
        _ ≤ ∑ j ∈ Finset.range N_mid, (1 : ℝ) / ((j : ℝ) + 1) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    calc ∑ k ∈ F_mid, f k
        ≤ ∑ k ∈ F_mid, 16 * A₀ * Real.log (3 * T + 5) *
            ((if k ≤ ⌊T⌋ then (1 : ℝ) / (((⌊T⌋ - k).toNat + 1 : ℕ) : ℝ) else 0) +
             (if ⌊2 * T⌋ ≤ k then (1 : ℝ) / (((k - ⌊2 * T⌋).toNat + 1 : ℕ) : ℝ) else 0)) :=
          Finset.sum_le_sum hf_mid_le
      _ = 16 * A₀ * Real.log (3 * T + 5) *
            ((∑ k ∈ F_mid, if k ≤ ⌊T⌋ then (1 : ℝ) / (((⌊T⌋ - k).toNat + 1 : ℕ) : ℝ) else 0) +
             (∑ k ∈ F_mid, if ⌊2 * T⌋ ≤ k then (1 : ℝ) / (((k - ⌊2 * T⌋).toNat + 1 : ℕ) : ℝ) else 0)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ 16 * A₀ * (4 * Real.log T) * (3 * Real.log T + 3 * Real.log T) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hlog3T (by positivity))
            (add_le_add (hsum1.trans hharm) (hsum2.trans hharm)) (by positivity) (by positivity)
      _ ≤ 512 * A₀ * (Real.log T) ^ 2 := by nlinarith [sq_nonneg (Real.log T)]
  -- Combine `F_mid`, `farL`, `farR` via `summable_of_sum_le`!
  have hfin_all : ∀ s : Finset ℤ, ∑ k ∈ s, f k ≤ 1024 * A₀ * (Real.log T) ^ 2 := by
    intro s
    have hsplit : ∑ k ∈ s, f k =
        (∑ k ∈ s.filter (fun k => k ∈ F_mid), f k) +
        (∑ k ∈ s.filter (fun k => k ≤ -2), f k) +
        (∑ k ∈ s.filter (fun k => M_hi + 1 ≤ k), f k) := by
      have hdisj1 : Disjoint (s.filter (fun k => k ∈ F_mid)) (s.filter (fun k => k ≤ -2)) := by
        rw [Finset.disjoint_left]; intro k hk1 hk2
        simp only [Finset.mem_filter] at hk1 hk2
        have := (Finset.mem_Icc.mp hk1.2).1; omega
      have hdisj2 : Disjoint (s.filter (fun k => k ∈ F_mid) ∪ s.filter (fun k => k ≤ -2))
          (s.filter (fun k => M_hi + 1 ≤ k)) := by
        rw [Finset.disjoint_left]; intro k hk1 hk2
        simp only [Finset.mem_union, Finset.mem_filter] at hk1 hk2
        have hM : (-1 : ℤ) ≤ M_hi := by
          have : (0 : ℤ) ≤ ⌊3 * T⌋ := Int.floor_nonneg.mpr (by linarith)
          dsimp only [M_hi]; omega
        rcases hk1 with ⟨_, h1⟩ | ⟨_, h1⟩
        · have := (Finset.mem_Icc.mp h1).2; omega
        · omega
      have hunion : s = (s.filter (fun k => k ∈ F_mid) ∪ s.filter (fun k => k ≤ -2)) ∪
          s.filter (fun k => M_hi + 1 ≤ k) := by
        ext k; simp only [Finset.mem_union, Finset.mem_filter]
        constructor
        · intro hk
          by_cases h1 : k ≤ -2
          · exact Or.inl (Or.inr ⟨hk, h1⟩)
          · by_cases h2 : k ≤ M_hi
            · exact Or.inl (Or.inl ⟨hk, Finset.mem_Icc.mpr ⟨by omega, h2⟩⟩)
            · exact Or.inr ⟨hk, by omega⟩
        · rintro ((⟨hk, _⟩ | ⟨hk, _⟩) | ⟨hk, _⟩) <;> exact hk
      conv_lhs => rw [hunion]
      rw [Finset.sum_union hdisj2, Finset.sum_union hdisj1]
    rw [hsplit]
    have hb_mid : ∑ k ∈ s.filter (fun k => k ∈ F_mid), f k ≤ 512 * A₀ * (Real.log T) ^ 2 :=
      (Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => (Finset.mem_filter.mp hk).2) fun _ _ _ => hf_nn _).trans hmid_bd
    have hb_L : ∑ k ∈ s.filter (fun k => k ≤ -2), f k ≤ 96 * A₀ * Real.log T := by
      have hinj : Set.InjOn (fun k : ℤ => (-k - 2).toNat) (s.filter (fun k => k ≤ -2)) := by
        intro a ha b hb hab
        have ha' : a ≤ -2 := (Finset.mem_filter.mp ha).2; have hb' : b ≤ -2 := (Finset.mem_filter.mp hb).2
        have ea : ((-a - 2).toNat : ℤ) = -a - 2 := Int.toNat_of_nonneg (by omega)
        have eb : ((-b - 2).toNat : ℤ) = -b - 2 := Int.toNat_of_nonneg (by omega)
        have hab_z : ((-a - 2).toNat : ℤ) = ((-b - 2).toNat : ℤ) := congrArg Nat.cast hab; omega
      calc ∑ k ∈ s.filter (fun k => k ≤ -2), f k
          ≤ ∑ k ∈ s.filter (fun k => k ≤ -2), g_far (-k - 2).toNat := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hkle : k ≤ -2 := (Finset.mem_filter.mp hk).2
            have heq : -((-k - 2).toNat : ℤ) - 2 = k := by omega
            have hfl' := hf_farL (-k - 2).toNat; rwa [heq] at hfl'
        _ = ∑ u ∈ (s.filter (fun k => k ≤ -2)).image (fun k => (-k - 2).toNat), g_far u :=
            (Finset.sum_image (fun a ha b hb hab => hinj ha hb hab)).symm
        _ ≤ ∑' u : ℕ, g_far u := hg_far_sum.sum_le_tsum _ fun _ _ => by dsimp only [g_far]; positivity
        _ ≤ 96 * A₀ * Real.log T := hg_far_bd
    have hb_R : ∑ k ∈ s.filter (fun k => M_hi + 1 ≤ k), f k ≤ 96 * A₀ * Real.log T := by
      have hinj : Set.InjOn (fun k : ℤ => (k - (M_hi + 1)).toNat) (s.filter (fun k => M_hi + 1 ≤ k)) := by
        intro a ha b hb hab
        have ha' : M_hi + 1 ≤ a := (Finset.mem_filter.mp ha).2; have hb' : M_hi + 1 ≤ b := (Finset.mem_filter.mp hb).2
        have ea : ((a - (M_hi + 1)).toNat : ℤ) = a - (M_hi + 1) := Int.toNat_of_nonneg (by omega)
        have eb : ((b - (M_hi + 1)).toNat : ℤ) = b - (M_hi + 1) := Int.toNat_of_nonneg (by omega)
        have hab_z : ((a - (M_hi + 1)).toNat : ℤ) = ((b - (M_hi + 1)).toNat : ℤ) := congrArg Nat.cast hab; omega
      calc ∑ k ∈ s.filter (fun k => M_hi + 1 ≤ k), f k
          ≤ ∑ k ∈ s.filter (fun k => M_hi + 1 ≤ k), g_far (k - (M_hi + 1)).toNat := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hkge : M_hi + 1 ≤ k := (Finset.mem_filter.mp hk).2
            have heq : M_hi + 1 + ((k - (M_hi + 1)).toNat : ℤ) = k := by omega
            have hfr' := hf_farR (k - (M_hi + 1)).toNat; rwa [heq] at hfr'
        _ = ∑ u ∈ (s.filter (fun k => M_hi + 1 ≤ k)).image (fun k => (k - (M_hi + 1)).toNat), g_far u :=
            (Finset.sum_image (fun a ha b hb hab => hinj ha hb hab)).symm
        _ ≤ ∑' u : ℕ, g_far u := hg_far_sum.sum_le_tsum _ fun _ _ => by dsimp only [g_far]; positivity
        _ ≤ 96 * A₀ * Real.log T := hg_far_bd
    have hAlog : A₀ * Real.log T ≤ A₀ * (Real.log T) ^ 2 :=
      mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
    have hAnn : 0 ≤ A₀ * (Real.log T) ^ 2 := by positivity
    linarith
  have hsum_f : Summable f := summable_of_sum_le hf_nn hfin_all
  exact ⟨hsum_f, hsum_f.tsum_le_of_sum_le hfin_all⟩

/-- Inner tail `L¹` bound on `[T, 2T]`: `∫_T^{2T} ‖L_full x t - A_T x T t‖ dt ≤ C (log T)²`. -/
private lemma inner_tail_l1_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ x T : ℝ, 0 < x → 4 ≤ T →
      ∫ t in T..(2 * T), ‖L_full x t - A_T x T t‖ ≤ C * (Real.log T) ^ 2 := by
  obtain ⟨C_in, hCin, htail_slab⟩ := tail_slab_sum_bound
  refine ⟨C_in, hCin, fun x T hx hT => ?_⟩
  have hT0 : 0 < T := by linarith
  obtain ⟨hs_slab, hb_slab⟩ := htail_slab T hT
  let fz : ℝ → ℂ → ℝ := fun t z =>
    if z ∈ dyadicZeros T then 0 else (Zeta23.zeroMult z : ℝ) * (2 / (1 + (t - z.im) ^ 2))
  let G : ℤ → ℝ → ℝ := fun k t => ∑ z ∈ slabZeros k, fz t z
  have hfz_nn : ∀ t z, 0 ≤ fz t z := fun t z => by dsimp only [fz]; split_ifs <;> positivity
  have hG_nn : ∀ k t, 0 ≤ G k t := fun k t => Finset.sum_nonneg fun z _ => hfz_nn t z
  have hdiff_le : ∀ t : ℝ, ENNReal.ofReal ‖L_full x t - A_T x T t‖ ≤ ∑' k : ℤ, ENNReal.ofReal (G k t) := by
    intro t
    let f_emb : ↥(dyadicZeros T) ↪ Zeta23.zetaZeroConfig.carrier :=
      ⟨fun ρ => ⟨ρ.1, (mem_dyadicZeros_iff.mp ρ.2).1⟩,
        fun a b h => Subtype.ext (congrArg (Subtype.val : Zeta23.zetaZeroConfig.carrier → ℂ) h)⟩
    let sT : Finset Zeta23.zetaZeroConfig.carrier := (dyadicZeros T).attach.map f_emb
    let term : ℂ → ℂ := fun z => (Zeta23.zeroMult z : ℂ) *
      ((2 : ℂ) * Complex.exp (Complex.I * ((z.im * Real.log x : ℝ) : ℂ)) / (((1 + (t - z.im) ^ 2 : ℝ) : ℂ)))
    have hterm_sT : A_T x T t = ∑' ρ : Zeta23.zetaZeroConfig.carrier, if ρ ∈ sT then term ρ.1 else 0 := by
      rw [tsum_eq_sum (s := sT) (fun ρ hρ => ite_eq_right hρ),
        Finset.sum_congr rfl (fun ρ hρ => ite_eq_left hρ)]
      unfold A_T sT; rw [Finset.sum_map, ← Finset.sum_attach (dyadicZeros T) term]
      rfl
    have hsum_sT : Summable (fun ρ : Zeta23.zetaZeroConfig.carrier => if ρ ∈ sT then term ρ.1 else 0) :=
      summable_of_ne_finset_zero (s := sT) fun ρ hρ => ite_eq_right hρ
    have hmem_iff : ∀ ρ : Zeta23.zetaZeroConfig.carrier, ρ ∈ sT ↔ ρ.1 ∈ dyadicZeros T := by
      intro ρ; simp only [sT, f_emb, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists]
      exact ⟨fun ⟨z, hz, h⟩ => by cases h; exact hz, fun h => ⟨ρ.1, h, rfl⟩⟩
    have hsub_eq : L_full x t - A_T x T t = ∑' ρ : Zeta23.zetaZeroConfig.carrier,
        if ρ.1 ∈ dyadicZeros T then (0 : ℂ) else term ρ.1 := by
      unfold L_full; rw [hterm_sT, ← (L_full_summable x t).tsum_sub hsum_sT]
      congr 1; ext ρ; split_ifs with h1 h2 h2
      · exact sub_self _
      · exact absurd ((hmem_iff ρ).mp h1) h2
      · exact absurd ((hmem_iff ρ).mpr h2) h1
      · exact sub_zero _
    have hnorm_eq : ∀ ρ : Zeta23.zetaZeroConfig.carrier,
        ‖if ρ.1 ∈ dyadicZeros T then (0 : ℂ) else term ρ.1‖ = fz t ρ.1 := by
      intro ρ; dsimp only [fz, term]; split_ifs
      · simp
      · rw [norm_mul, Complex.norm_natCast, norm_div, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num,
          show Complex.I * ((ρ.1.im * Real.log x : ℝ) : ℂ) = ((ρ.1.im * Real.log x : ℝ) : ℂ) * Complex.I by ring,
          Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (by positivity : (0 : ℝ) < 1 + (t - ρ.1.im) ^ 2)]
    have hsum_rem : Summable (fun ρ : Zeta23.zetaZeroConfig.carrier => fz t ρ.1) := by
      refine ((L_full_summable x t).norm).of_nonneg_of_le (fun _ => hfz_nn t _) fun ρ => ?_
      rw [← hnorm_eq ρ]; split_ifs
      · rw [norm_zero]; exact norm_nonneg _
      · exact le_rfl
    have hle_tsum : ‖L_full x t - A_T x T t‖ ≤ ∑' ρ : Zeta23.zetaZeroConfig.carrier, fz t ρ.1 := by
      rw [hsub_eq]
      exact (norm_tsum_le_tsum_norm (by simpa only [hnorm_eq] using hsum_rem)).trans (by simp_rw [hnorm_eq]; exact le_rfl)
    calc ENNReal.ofReal ‖L_full x t - A_T x T t‖
        ≤ ENNReal.ofReal (∑' ρ : Zeta23.zetaZeroConfig.carrier, fz t ρ.1) := ENNReal.ofReal_le_ofReal hle_tsum
      _ = ∑' ρ : Zeta23.zetaZeroConfig.carrier, ENNReal.ofReal (fz t ρ.1) :=
          ENNReal.ofReal_tsum_of_nonneg (fun ρ => hfz_nn t ρ.1) hsum_rem
      _ ≤ ∑' k : ℤ, ENNReal.ofReal (G k t) := by
          rw [tsum_eq_iSup_sum]
          refine iSup_le fun s => ?_
          let ks : Finset ℤ := s.image slabOf
          have hfin : ∑ ρ ∈ s, ENNReal.ofReal (fz t ρ.1) ≤ ∑ k ∈ ks, ENNReal.ofReal (G k t) := by
            rw [← Finset.sum_fiberwise_of_maps_to (g := slabOf) (fun ρ hρ => Finset.mem_image_of_mem _ hρ)]
            refine Finset.sum_le_sum fun k _ => ?_
            rw [show ENNReal.ofReal (G k t) = ∑ z ∈ slabZeros k, ENNReal.ofReal (fz t z) from
              ENNReal.ofReal_sum_of_nonneg fun z _ => hfz_nn t z]
            have hmap : ∑ ρ ∈ s.filter (fun ρ => slabOf ρ = k), ENNReal.ofReal (fz t ρ.1) =
                ∑ z ∈ (s.filter (fun ρ => slabOf ρ = k)).image Subtype.val, ENNReal.ofReal (fz t z) :=
              (Finset.sum_image (f := fun z : ℂ => ENNReal.ofReal (fz t z))
                (g := (Subtype.val : Zeta23.zetaZeroConfig.carrier → ℂ)) fun a _ b _ h => Subtype.ext h).symm
            rw [hmap]
            refine Finset.sum_le_sum_of_subset fun z hz => ?_
            rcases Finset.mem_image.mp hz with ⟨ρ, hρ, rfl⟩
            rw [(Finset.mem_filter.mp hρ).2.symm]; exact mem_slabZeros_slabOf ρ
          exact hfin.trans (sum_le_tsum ks)
  have hG_int : ∀ k : ℤ, IntegrableOn (G k) (Ioc T (2 * T)) ∧
      (∫ t in Ioc T (2 * T), G k t) ≤ ∑ z ∈ slabZeros k, (Zeta23.zeroMult z : ℝ) * tailIntBound T z.im := by
    intro k
    have hterm : ∀ z ∈ slabZeros k, IntegrableOn (fun t : ℝ => fz t z) (Ioc T (2 * T)) ∧
        (∫ t in Ioc T (2 * T), fz t z) ≤ (Zeta23.zeroMult z : ℝ) * tailIntBound T z.im := by
      intro z hz; dsimp only [fz]
      split_ifs with hmem
      · exact ⟨integrableOn_zero, by simp [mul_nonneg (Nat.cast_nonneg _) (tailIntBound_nonneg hT0 _)]⟩
      · have h1 : Integrable (fun t : ℝ => (Zeta23.zeroMult z : ℝ) * (2 * (1 + (t - z.im) ^ 2)⁻¹)) :=
          ((integrable_inv_one_add_sq.comp_sub_right z.im).const_mul 2).const_mul _
        have hint_z : IntegrableOn (fun t : ℝ => (Zeta23.zeroMult z : ℝ) * (2 / (1 + (t - z.im) ^ 2)))
            (Ioc T (2 * T)) := by simpa only [div_eq_mul_inv] using h1.integrableOn
        refine ⟨hint_z, ?_⟩
        rw [← intervalIntegral.integral_of_le (by linarith : T ≤ 2 * T),
          show (fun t : ℝ => (Zeta23.zeroMult z : ℝ) * (2 / (1 + (t - z.im) ^ 2))) =
            fun t => ((Zeta23.zeroMult z : ℝ) * 2) * (1 / (1 + (t - z.im) ^ 2)) by ext t; ring,
          intervalIntegral.integral_const_mul]
        have hnot : ¬(T < z.im ∧ z.im ≤ 2 * T) :=
          fun h => hmem (mem_dyadicZeros_iff.mpr ⟨(mem_slabZeros_iff.mp hz).1, h⟩)
        unfold tailIntBound; simp only [hnot, ↓reduceIte]
        split_ifs with hle
        · calc ((Zeta23.zeroMult z : ℝ) * 2) * ∫ t in T..(2 * T), 1 / (1 + (t - z.im) ^ 2)
              ≤ ((Zeta23.zeroMult z : ℝ) * 2) * min (T / (1 + (T - z.im) ^ 2)) (4 / (1 + (T - z.im))) :=
                mul_le_mul_of_nonneg_left (integral_lorentzian_Icc_le_below hT0 hle) (by positivity)
            _ = _ := by ring
        · push Not at hnot hle
          calc ((Zeta23.zeroMult z : ℝ) * 2) * ∫ t in T..(2 * T), 1 / (1 + (t - z.im) ^ 2)
              ≤ ((Zeta23.zeroMult z : ℝ) * 2) * min (T / (1 + (z.im - 2 * T) ^ 2)) (4 / (1 + (z.im - 2 * T))) :=
                mul_le_mul_of_nonneg_left (integral_lorentzian_Icc_le_above hT0 (hnot hle)) (by positivity)
            _ = _ := by ring
    have hfin_int : ∀ s : Finset ℂ, (∀ z ∈ s, IntegrableOn (fun t : ℝ => fz t z) (Ioc T (2 * T))) →
        IntegrableOn (fun t : ℝ => ∑ z ∈ s, fz t z) (Ioc T (2 * T)) ∧
        (∫ t in Ioc T (2 * T), ∑ z ∈ s, fz t z) = ∑ z ∈ s, ∫ t in Ioc T (2 * T), fz t z := by
      intro s; induction s using Finset.cons_induction with
      | empty => intro _; exact ⟨integrableOn_zero, by simp⟩
      | cons a s ha ih =>
        intro hs
        have h1 := hs a (Finset.mem_cons_self _ _)
        have h2 := ih fun z hz => hs z (Finset.mem_cons_of_mem hz)
        refine ⟨by simpa only [Finset.sum_cons, Pi.add_def] using h1.add h2.1, ?_⟩
        simp only [Finset.sum_cons]; rw [integral_add h1 h2.1, h2.2]
    obtain ⟨hGi, hGe⟩ := hfin_int (slabZeros k) fun z hz => (hterm z hz).1
    exact ⟨hGi, hGe.le.trans (Finset.sum_le_sum fun z hz => (hterm z hz).2)⟩
  have hint_diff : IntegrableOn (fun t : ℝ => ‖L_full x t - A_T x T t‖) (Ioc T (2 * T)) :=
    (((continuous_L_full hx).sub (continuous_A_T x T)).norm.continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hle_enn : ENNReal.ofReal (∫ t in Ioc T (2 * T), ‖L_full x t - A_T x T t‖) ≤
      ENNReal.ofReal (C_in * (Real.log T) ^ 2) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_diff (ae_of_all _ fun _ => norm_nonneg _)]
    calc ∫⁻ t in Ioc T (2 * T), ENNReal.ofReal ‖L_full x t - A_T x T t‖
        ≤ ∫⁻ t in Ioc T (2 * T), ∑' k : ℤ, ENNReal.ofReal (G k t) := lintegral_mono hdiff_le
      _ = ∑' k : ℤ, ∫⁻ t in Ioc T (2 * T), ENNReal.ofReal (G k t) :=
          lintegral_tsum fun k => ((hG_int k).1.aemeasurable).ennreal_ofReal
      _ = ∑' k : ℤ, ENNReal.ofReal (∫ t in Ioc T (2 * T), G k t) := by
          congr 1; ext k
          exact (ofReal_integral_eq_lintegral_ofReal (hG_int k).1 (ae_of_all _ fun t => hG_nn k t)).symm
      _ ≤ ∑' k : ℤ, ENNReal.ofReal (∑ z ∈ slabZeros k, (Zeta23.zeroMult z : ℝ) * tailIntBound T z.im) :=
          tsum_le_tsum fun k => ENNReal.ofReal_le_ofReal (hG_int k).2
      _ = ENNReal.ofReal (∑' k : ℤ, ∑ z ∈ slabZeros k, (Zeta23.zeroMult z : ℝ) * tailIntBound T z.im) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun k => Finset.sum_nonneg fun z _ =>
            mul_nonneg (Nat.cast_nonneg _) (tailIntBound_nonneg hT0 _)) hs_slab).symm
      _ ≤ ENNReal.ofReal (C_in * (Real.log T) ^ 2) := ENNReal.ofReal_le_ofReal hb_slab
  rw [intervalIntegral.integral_of_le (by linarith : T ≤ 2 * T)]
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle_enn

/-- **`2306.04799` Lemma 4 (Dyadic Truncation):**
Unconditionally, for all `x > 0` and `T ≥ 4`,
`|(∫ t in T..(2*T), ‖L_full x t‖²) - 2π F_raw x T| ≤ C (log T)³`. -/
theorem lemma4_dyadic_truncation :
    ∃ C : ℝ, 0 < C ∧ ∀ x T : ℝ, 0 < x → 4 ≤ T →
      |(∫ t in T..(2 * T), ‖L_full x t‖ ^ 2) - 2 * Real.pi * F_raw x T| ≤ C * (Real.log T) ^ 3 := by
  obtain ⟨C_out, hCout, hout⟩ := outer_A_T_l2_bound
  obtain ⟨C_L, hCL, hL_bd⟩ := L_full_norm_le
  obtain ⟨C_A, hCA, hA_bd⟩ := A_T_norm_le
  obtain ⟨C_in, hCin, htail_in⟩ := inner_tail_l1_bound
  refine ⟨C_out + (3 * C_L + 3 * C_A) * C_in + 1, by positivity, fun x T hx hT => ?_⟩
  have hlogT_ge1 : (1 : ℝ) ≤ Real.log T := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hlog2T : Real.log (2 * T + 3) ≤ 3 * Real.log T := by
    have hT2 : 16 ≤ T ^ 2 := by nlinarith
    calc Real.log (2 * T + 3) ≤ Real.log (T ^ 3) := Real.log_le_log (by linarith) (by nlinarith)
      _ = 3 * Real.log T := by rw [Real.log_pow]; ring
  obtain ⟨hA_int, hout_bd⟩ := hout x T hT
  have hsplit_A : 2 * Real.pi * F_raw x T - (∫ t in T..(2 * T), ‖A_T x T t‖ ^ 2) =
      (∫ t in Iic T, ‖A_T x T t‖ ^ 2) + (∫ t in Ioi (2 * T), ‖A_T x T t‖ ^ 2) := by
    rw [← lemma3_exact_identity x T, intervalIntegral.integral_of_le (by linarith : T ≤ 2 * T)]
    have hu1 : (univ : Set ℝ) = Iic T ∪ (Ioc T (2 * T) ∪ Ioi (2 * T)) := by
      ext t; simp only [mem_univ, mem_union, mem_Iic, mem_Ioc, mem_Ioi, true_iff]
      rcases le_or_gt t T with h | h
      · exact Or.inl h
      · rcases le_or_gt t (2 * T) with h2 | h2
        · exact Or.inr (Or.inl ⟨h, h2⟩)
        · exact Or.inr (Or.inr h2)
    have hd1 : Disjoint (Iic T) (Ioc T (2 * T) ∪ Ioi (2 * T)) :=
      Set.disjoint_left.mpr fun t ht1 ht2 => by
        rcases ht2 with ht2 | ht2
        · linarith [mem_Iic.mp ht1, ht2.1]
        · linarith [mem_Iic.mp ht1, mem_Ioi.mp ht2]
    have hd2 : Disjoint (Ioc T (2 * T)) (Ioi (2 * T)) :=
      Set.disjoint_left.mpr fun t ht1 ht2 => by linarith [ht1.2, mem_Ioi.mp ht2]
    have hfull : ∫ t : ℝ, ‖A_T x T t‖ ^ 2 =
        (∫ t in Iic T, ‖A_T x T t‖ ^ 2) + ((∫ t in Ioc T (2 * T), ‖A_T x T t‖ ^ 2) +
          (∫ t in Ioi (2 * T), ‖A_T x T t‖ ^ 2)) := by
      rw [← setIntegral_univ, hu1, setIntegral_union hd1 (measurableSet_Ioc.union measurableSet_Ioi)
        hA_int.integrableOn hA_int.integrableOn,
        setIntegral_union hd2 measurableSet_Ioi hA_int.integrableOn hA_int.integrableOn]
    linarith
  have hinner_l1 : ∫ t in T..(2 * T), ‖L_full x t - A_T x T t‖ ≤ C_in * (Real.log T) ^ 2 :=
    htail_in x T hx hT
  have hinner_l2 : |(∫ t in T..(2 * T), ‖L_full x t‖ ^ 2) - (∫ t in T..(2 * T), ‖A_T x T t‖ ^ 2)| ≤
      (3 * C_L + 3 * C_A) * C_in * (Real.log T) ^ 3 := by
    have hintL : IntervalIntegrable (fun t : ℝ => ‖L_full x t‖ ^ 2) volume T (2 * T) := ((continuous_L_full hx).norm.pow 2).intervalIntegrable _ _
    have hintA : IntervalIntegrable (fun t : ℝ => ‖A_T x T t‖ ^ 2) volume T (2 * T) := ((continuous_A_T x T).norm.pow 2).intervalIntegrable _ _
    have hintD : IntervalIntegrable (fun t : ℝ => ‖L_full x t - A_T x T t‖) volume T (2 * T) := (((continuous_L_full hx).sub (continuous_A_T x T)).norm).intervalIntegrable _ _
    rw [← intervalIntegral.integral_sub hintL hintA]
    calc |∫ t in T..(2 * T), (‖L_full x t‖ ^ 2 - ‖A_T x T t‖ ^ 2)|
        ≤ ∫ t in T..(2 * T), |‖L_full x t‖ ^ 2 - ‖A_T x T t‖ ^ 2| := intervalIntegral.abs_integral_le_integral_abs (by linarith)
      _ ≤ ∫ t in T..(2 * T), ((3 * C_L + 3 * C_A) * Real.log T) * ‖L_full x t - A_T x T t‖ := by
          refine intervalIntegral.integral_mono_on (by linarith) ((hintL.sub hintA).abs) (hintD.const_mul _) fun t ht => ?_
          rw [show ‖L_full x t‖ ^ 2 - ‖A_T x T t‖ ^ 2 = (‖L_full x t‖ + ‖A_T x T t‖) * (‖L_full x t‖ - ‖A_T x T t‖) by ring,
            abs_mul, abs_of_nonneg (by positivity)]
          have h1 : ‖L_full x t‖ ≤ C_L * (3 * Real.log T) :=
            (hL_bd x t).trans (mul_le_mul_of_nonneg_left ((Real.log_le_log (by positivity)
              (by rw [abs_of_pos (by linarith [ht.1])]; linarith [ht.2])).trans hlog2T) hCL.le)
          have h2 : ‖A_T x T t‖ ≤ C_A * (3 * Real.log T) := (hA_bd x T t hT).trans (mul_le_mul_of_nonneg_left hlog2T hCA.le)
          exact mul_le_mul (by linarith) (abs_norm_sub_norm_le _ _) (abs_nonneg _) (by positivity)
      _ = ((3 * C_L + 3 * C_A) * Real.log T) * ∫ t in T..(2 * T), ‖L_full x t - A_T x T t‖ := intervalIntegral.integral_const_mul _ _
      _ ≤ ((3 * C_L + 3 * C_A) * Real.log T) * (C_in * (Real.log T) ^ 2) := mul_le_mul_of_nonneg_left hinner_l1 (by positivity)
      _ = (3 * C_L + 3 * C_A) * C_in * (Real.log T) ^ 3 := by ring
  have hout_abs : |(∫ t in T..(2 * T), ‖A_T x T t‖ ^ 2) - 2 * Real.pi * F_raw x T| ≤ C_out * (Real.log T) ^ 3 := by
    rw [abs_sub_comm, hsplit_A, abs_of_nonneg (add_nonneg (setIntegral_nonneg measurableSet_Iic fun _ _ => sq_nonneg _)
      (setIntegral_nonneg measurableSet_Ioi fun _ _ => sq_nonneg _))]
    exact hout_bd
  have htri := abs_sub_le (∫ t in T..(2 * T), ‖L_full x t‖ ^ 2) (∫ t in T..(2 * T), ‖A_T x T t‖ ^ 2) (2 * Real.pi * F_raw x T)
  nlinarith [pow_nonneg (by linarith : 0 ≤ Real.log T) 3]

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `lemma4_dyadic_truncation` holds unconditionally. -/
example : ∃ C : ℝ, 0 < C ∧ ∀ x T : ℝ, 0 < x → 4 ≤ T →
    |(∫ t in T..(2 * T), ‖L_full x t‖ ^ 2) - 2 * Real.pi * F_raw x T| ≤ C * (Real.log T) ^ 3 :=
  lemma4_dyadic_truncation

end HardGapBarrier1.SubHorizonRS2
