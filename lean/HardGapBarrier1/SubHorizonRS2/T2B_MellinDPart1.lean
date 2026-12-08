/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import HardGapBarrier1.SubHorizonRS2.T2B_MellinBase
import FormalMath.Zeta23.Chebyshev
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.LSeries.Deriv
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Section (`standalone formalization`) — `L₂`, `E₂` & Fubini-Mellin Identities (`T2B_MellinDPart1`)

Pure-Mathlib analytic properties of the Dirichlet series `L₂(w) = ∑ Λ(n)² n^{-w}` and the
prime-power defect `E₂(w) = ∑ Λ(n)(log n - Λ(n)) n^{-w}`:
1. `E2_LSeriesSummable`, `E2_differentiableAt` on `Re w > 1/2`, and uniform bound `E2_norm_le_of_re_ge`
   on `Re w ≥ 3/4`.
2. `L2_eq_deriv_logDeriv_sub_E2`: `L₂(w) = (ζ'/ζ)'(w) - E₂(w)` on `Re w > 1`.
3. `D_eq_mellin_integral` and `Q_eq_mellin_integral` via `MeasureTheory.integral_tsum`.
-/

set_option autoImplicit false

open scoped BigOperators ArithmeticFunction Topology
open Complex MeasureTheory Set Filter

namespace HardGapBarrier1.SubHorizonRS2

noncomputable section

/-- Dirichlet series `L₂(w) = ∑_{n ≥ 1} Λ(n)² n^{-w}`. -/
def L2 (w : ℂ) : ℂ :=
  LSeries (fun n : ℕ => ((Λ n ^ 2 : ℝ) : ℂ)) w

/-- Prime-power defect Dirichlet series `E₂(w) = ∑_{n ≥ 1} Λ(n)(log n - Λ(n)) n^{-w}`. -/
def E2 (w : ℂ) : ℂ :=
  LSeries (fun n : ℕ => ((Λ n * (Real.log n - Λ n) : ℝ) : ℂ)) w

/-- For `Re w > 1/2`, `E2` is `LSeriesSummable`. -/
lemma E2_LSeriesSummable {w : ℂ} (hw : (1 / 2 : ℝ) < w.re) :
    LSeriesSummable (fun n : ℕ => ((Λ n * (Real.log n - Λ n) : ℝ) : ℂ)) w := by
  set σ : ℝ := w.re with hσdef
  set ε : ℝ := (σ - 1 / 2) / 2 with hεdef
  have hε : 0 < ε := by rw [hεdef, hσdef]; linarith
  have hterm_norm : ∀ n : ℕ,
      ‖LSeries.term (fun n : ℕ => ((Λ n * (Real.log n - Λ n) : ℝ) : ℂ)) w n‖ =
        if n = 0 then 0 else Λ n * (Real.log n - Λ n) / (n : ℝ) ^ σ := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term]
    · simp only [hn, ↓reduceIte, LSeries.norm_term_eq, Complex.norm_real, Real.norm_eq_abs]
      rw [abs_of_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
        (sub_nonneg.mpr ArithmeticFunction.vonMangoldt_le_log))]
  have hlog_bd : ∃ C_l : ℝ, 0 < C_l ∧ ∀ p : ℕ, 2 ≤ p →
      Real.log p ^ 2 ≤ C_l * (p : ℝ) ^ (ε / 2) := by
    refine ⟨(4 / ε) ^ 2, by positivity, fun p hp => ?_⟩
    have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
    have h1 : Real.log ((p : ℝ) ^ (ε / 4)) ≤ (p : ℝ) ^ (ε / 4) := by
      have := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hp0 (ε / 4)); linarith
    rw [Real.log_rpow hp0] at h1
    have h2 : Real.log p ≤ (4 / ε) * (p : ℝ) ^ (ε / 4) := by
      calc Real.log p = (4 / ε) * ((ε / 4) * Real.log p) := by field_simp [hε.ne']
        _ ≤ (4 / ε) * (p : ℝ) ^ (ε / 4) := mul_le_mul_of_nonneg_left h1 (by positivity)
    have hsq := pow_le_pow_left₀ (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))) h2 2
    calc Real.log p ^ 2 ≤ (4 / ε) ^ 2 * ((p : ℝ) ^ (ε / 4)) ^ 2 := by nlinarith
      _ = (4 / ε) ^ 2 * (p : ℝ) ^ (ε / 2) := by
          rw [← Real.rpow_natCast ((p : ℝ) ^ (ε / 4)) 2, ← Real.rpow_mul hp0.le]; congr 2; ring
  obtain ⟨C_l, hCl_pos, hCl⟩ := hlog_bd
  have hsum_p : Summable (fun p : ℕ => ((p : ℝ) ^ (1 + ε / 2))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by linarith)
  set Bp : ℝ := ∑' p : ℕ, ((p : ℝ) ^ (1 + ε / 2))⁻¹
  have hBp_nn : 0 ≤ Bp := tsum_nonneg fun _ => by positivity
  set r : ℝ := (2 : ℝ) ^ (-(ε / 2))
  have hr_pos : 0 < r := Real.rpow_pos_of_pos two_pos _
  have hr_lt : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hsum_k : Summable (fun k : ℕ => (k : ℝ) * r ^ k) := by
    have hs_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr_pos
    have hs_lt : Real.sqrt r < 1 := by
      calc Real.sqrt r < Real.sqrt 1 := Real.sqrt_lt_sqrt hr_pos.le hr_lt
        _ = 1 := Real.sqrt_one
    have hlog_pos : 0 < Real.log (Real.sqrt r)⁻¹ := Real.log_pos ((one_lt_inv₀ hs_pos).mpr hs_lt)
    have hgeo := (summable_geometric_of_lt_one hs_pos.le hs_lt).mul_left (1 / Real.log (Real.sqrt r)⁻¹)
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_) hgeo
    have h1 : (k : ℝ) * Real.log (Real.sqrt r)⁻¹ ≤ ((Real.sqrt r)⁻¹) ^ k := by
      have he := Real.add_one_le_exp ((k : ℝ) * Real.log (Real.sqrt r)⁻¹)
      have hpow : Real.exp ((k : ℝ) * Real.log (Real.sqrt r)⁻¹) = ((Real.sqrt r)⁻¹) ^ k := by
        rw [← Real.log_pow, Real.exp_log (by positivity)]
      linarith
    have hk_le : (k : ℝ) ≤ (1 / Real.log (Real.sqrt r)⁻¹) * ((Real.sqrt r)⁻¹) ^ k := by
      have hcancel : (1 / Real.log (Real.sqrt r)⁻¹) * ((k : ℝ) * Real.log (Real.sqrt r)⁻¹) = (k : ℝ) := by
        rw [one_div, ← mul_assoc, mul_comm (Real.log (Real.sqrt r)⁻¹)⁻¹, mul_assoc,
          inv_mul_cancel₀ hlog_pos.ne', mul_one]
      calc (k : ℝ) = (1 / Real.log (Real.sqrt r)⁻¹) * ((k : ℝ) * Real.log (Real.sqrt r)⁻¹) := hcancel.symm
        _ ≤ (1 / Real.log (Real.sqrt r)⁻¹) * ((Real.sqrt r)⁻¹) ^ k :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
    have hsq : r ^ k = (Real.sqrt r) ^ k * (Real.sqrt r) ^ k := by
      rw [← mul_pow, Real.mul_self_sqrt hr_pos.le]
    calc (k : ℝ) * r ^ k
        ≤ ((1 / Real.log (Real.sqrt r)⁻¹) * ((Real.sqrt r)⁻¹) ^ k) * ((Real.sqrt r) ^ k * (Real.sqrt r) ^ k) := by
          rw [hsq]; exact mul_le_mul_of_nonneg_right hk_le (by positivity)
      _ = (1 / Real.log (Real.sqrt r)⁻¹) * (Real.sqrt r) ^ k := by
          rw [inv_pow]; field_simp [pow_ne_zero k hs_pos.ne']
  set Bk : ℝ := ∑' k : ℕ, (k : ℝ) * r ^ k
  have hBk_nn : 0 ≤ Bk := tsum_nonneg fun _ => by positivity
  have hbdd : ∀ N : ℕ,
      ∑ n ∈ Finset.range (N + 1),
        ‖LSeries.term (fun n : ℕ => ((Λ n * (Real.log n - Λ n) : ℝ) : ℂ)) w n‖ ≤
        C_l * Bp * Bk := by
    intro N
    have hIoc : ∑ n ∈ Finset.range (N + 1),
          ‖LSeries.term (fun n : ℕ => ((Λ n * (Real.log n - Λ n) : ℝ) : ℂ)) w n‖ =
        ∑ n ∈ Finset.Ioc 0 ⌊(N : ℝ)⌋₊, Λ n * (Real.log n - Λ n) / (n : ℝ) ^ σ := by
      rw [Nat.floor_natCast]
      have h0 : Finset.range (N + 1) = insert 0 (Finset.Ioc 0 N) := by
        ext n; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioc]; omega
      rw [h0, Finset.sum_insert (by simp), hterm_norm 0]
      simp only [↓reduceIte, zero_add]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn0 : n ≠ 0 := by have := (Finset.mem_Ioc.mp hn).1; omega
      rw [hterm_norm n]
      simp [hn0]
    rw [hIoc]
    have hvan : ∀ n ∈ Finset.Ioc 0 ⌊(N : ℝ)⌋₊,
        Λ n * (Real.log n - Λ n) / (n : ℝ) ^ σ ≠ 0 → IsPrimePow n := by
      intro n _ hne; by_contra hnot
      rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hnot] at hne; simp at hne
    rw [← Finset.sum_filter_of_ne hvan,
      Chebyshev.sum_PrimePow_eq_sum_sum (fun n => Λ n * (Real.log n - Λ n) / (n : ℝ) ^ σ)
        (Nat.cast_nonneg N)]
    have hinner : ∀ k ∈ Finset.Icc 1 ⌊Real.log (N : ℝ) / Real.log 2⌋₊,
        (∑ p ∈ Finset.Ioc 0 ⌊(N : ℝ) ^ ((1 : ℝ) / k)⌋₊ with p.Prime,
          Λ (p ^ k) * (Real.log ((p ^ k : ℕ) : ℝ) - Λ (p ^ k)) / ((p ^ k : ℕ) : ℝ) ^ σ) ≤
          C_l * Bp * ((k : ℝ) * r ^ k) := by
      intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      rcases eq_or_lt_of_le hk1 with rfl | hk2
      · rw [Finset.sum_eq_zero fun p hp => by
            simp [ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2]]
        positivity
      · have hk0 : k ≠ 0 := by omega
        have hk2' : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
        have hstep : ∑ p ∈ Finset.Ioc 0 ⌊(N : ℝ) ^ ((1 : ℝ) / k)⌋₊ with p.Prime,
            Λ (p ^ k) * (Real.log ((p ^ k : ℕ) : ℝ) - Λ (p ^ k)) / ((p ^ k : ℕ) : ℝ) ^ σ ≤
            ∑ p ∈ Finset.Ioc 0 ⌊(N : ℝ) ^ ((1 : ℝ) / k)⌋₊ with p.Prime,
              (C_l * ((k : ℝ) * r ^ k)) * ((p : ℝ) ^ (1 + ε / 2))⁻¹ := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hpp : p.Prime := (Finset.mem_filter.mp hp).2
          have hp2 : 2 ≤ p := hpp.two_le
          have hp2r : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
          have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
          have heq : Λ (p ^ k) * (Real.log ((p ^ k : ℕ) : ℝ) - Λ (p ^ k)) / ((p ^ k : ℕ) : ℝ) ^ σ =
              ((k : ℝ) - 1) * Real.log p ^ 2 / (p : ℝ) ^ ((k : ℝ) * σ) := by
            rw [ArithmeticFunction.vonMangoldt_apply_pow hk0,
              ArithmeticFunction.vonMangoldt_apply_prime hpp, Nat.cast_pow, Real.log_pow,
              ← Real.rpow_natCast (p : ℝ) k, ← Real.rpow_mul hp0.le]
            ring
          rw [heq]
          have hpow_ge : (p : ℝ) ^ (1 + ε) * (2 : ℝ) ^ ((k : ℝ) * (ε / 2)) ≤
              (p : ℝ) ^ ((k : ℝ) * σ) := by
            calc (p : ℝ) ^ (1 + ε) * (2 : ℝ) ^ ((k : ℝ) * (ε / 2))
                ≤ (p : ℝ) ^ (1 + ε) * (p : ℝ) ^ ((k : ℝ) * (ε / 2)) :=
                  mul_le_mul_of_nonneg_left
                    (Real.rpow_le_rpow two_pos.le hp2r (by positivity)) (by positivity)
              _ = (p : ℝ) ^ (1 + ε + (k : ℝ) * (ε / 2)) := (Real.rpow_add hp0 _ _).symm
              _ ≤ (p : ℝ) ^ ((k : ℝ) * σ) :=
                  Real.rpow_le_rpow_of_exponent_le (by linarith) (by
                    have hσeq : σ = 1 / 2 + 2 * ε := by rw [hεdef]; ring
                    rw [hσeq]; nlinarith)
          have hrk : r ^ k = ((2 : ℝ) ^ ((k : ℝ) * (ε / 2)))⁻¹ := by
            rw [show r = (2 : ℝ) ^ (-(ε / 2)) from rfl, ← Real.rpow_natCast _ k,
              ← Real.rpow_mul two_pos.le, show -(ε / 2) * (k : ℝ) = -((k : ℝ) * (ε / 2)) by ring,
              Real.rpow_neg two_pos.le]
          calc ((k : ℝ) - 1) * Real.log p ^ 2 / (p : ℝ) ^ ((k : ℝ) * σ)
              ≤ (k : ℝ) * (C_l * (p : ℝ) ^ (ε / 2)) /
                  ((p : ℝ) ^ (1 + ε) * (2 : ℝ) ^ ((k : ℝ) * (ε / 2))) :=
                div_le_div₀ (by positivity)
                  (mul_le_mul (by linarith) (hCl p hp2) (sq_nonneg _) (by positivity))
                  (by positivity) hpow_ge
            _ = (C_l * ((k : ℝ) * r ^ k)) * ((p : ℝ) ^ (1 + ε / 2))⁻¹ := by
                rw [hrk]
                have hp_div : (p : ℝ) ^ (ε / 2) / (p : ℝ) ^ (1 + ε) = ((p : ℝ) ^ (1 + ε / 2))⁻¹ := by
                  rw [← Real.rpow_sub hp0, show ε / 2 - (1 + ε) = -(1 + ε / 2) by ring,
                    Real.rpow_neg hp0.le]
                calc (k : ℝ) * (C_l * (p : ℝ) ^ (ε / 2)) /
                      ((p : ℝ) ^ (1 + ε) * (2 : ℝ) ^ ((k : ℝ) * (ε / 2)))
                    = C_l * ((k : ℝ) * ((2 : ℝ) ^ ((k : ℝ) * (ε / 2)))⁻¹) *
                        ((p : ℝ) ^ (ε / 2) / (p : ℝ) ^ (1 + ε)) := by ring
                  _ = (C_l * ((k : ℝ) * ((2 : ℝ) ^ ((k : ℝ) * (ε / 2)))⁻¹)) *
                        ((p : ℝ) ^ (1 + ε / 2))⁻¹ := by rw [hp_div]
        refine hstep.trans ?_
        rw [← Finset.mul_sum]
        have hs : (∑ p ∈ Finset.Ioc 0 ⌊(N : ℝ) ^ ((1 : ℝ) / k)⌋₊ with p.Prime,
            ((p : ℝ) ^ (1 + ε / 2))⁻¹) ≤ Bp :=
          hsum_p.sum_le_tsum _ fun _ _ => by positivity
        calc (C_l * ((k : ℝ) * r ^ k)) *
              (∑ p ∈ Finset.Ioc 0 ⌊(N : ℝ) ^ ((1 : ℝ) / k)⌋₊ with p.Prime,
                ((p : ℝ) ^ (1 + ε / 2))⁻¹)
            ≤ (C_l * ((k : ℝ) * r ^ k)) * Bp := mul_le_mul_of_nonneg_left hs (by positivity)
          _ = C_l * Bp * ((k : ℝ) * r ^ k) := by ring
    refine (Finset.sum_le_sum hinner).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left
      (hsum_k.sum_le_tsum _ fun _ _ => by positivity) (by positivity)
  have hnorm_sum : Summable (fun n : ℕ =>
      ‖LSeries.term (fun n : ℕ => ((Λ n * (Real.log n - Λ n) : ℝ) : ℂ)) w n‖) :=
    summable_of_sum_range_le (c := C_l * Bp * Bk) (fun _ => norm_nonneg _) (fun N => by
      rcases eq_or_ne N 0 with rfl | hN
      · simp; positivity
      · obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN
        exact hbdd M)
  exact hnorm_sum.of_norm

lemma E2_abscissa_le_half :
    LSeries.abscissaOfAbsConv (fun n : ℕ => ((Λ n * (Real.log n - Λ n) : ℝ) : ℂ)) ≤
      ((1 / 2 : ℝ) : EReal) :=
  LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy =>
    E2_LSeriesSummable (by simpa using hy)

lemma E2_differentiableAt {w : ℂ} (hw : (1 / 2 : ℝ) < w.re) : DifferentiableAt ℂ E2 w := by
  have hopen : IsOpen {s : ℂ | LSeries.abscissaOfAbsConv
      (fun n : ℕ => ((Λ n * (Real.log n - Λ n) : ℝ) : ℂ)) < (s.re : EReal)} :=
    isOpen_lt continuous_const (continuous_coe_real_ereal.comp Complex.continuous_re)
  have hmem : w ∈ {s : ℂ | LSeries.abscissaOfAbsConv
      (fun n : ℕ => ((Λ n * (Real.log n - Λ n) : ℝ) : ℂ)) < (s.re : EReal)} :=
    lt_of_le_of_lt E2_abscissa_le_half (EReal.coe_lt_coe_iff.mpr hw)
  exact (LSeries_differentiableOn _).differentiableAt (hopen.mem_nhds hmem)

lemma E2_norm_le_of_re_ge {w : ℂ} (hw : (3 / 4 : ℝ) ≤ w.re) :
    ‖E2 w‖ ≤ ∑' n : ℕ, ‖LSeries.term (fun n : ℕ => ((Λ n * (Real.log n - Λ n) : ℝ) : ℂ))
      ((3 / 4 : ℝ) : ℂ) n‖ := by
  have h34 := (E2_LSeriesSummable (w := ((3 / 4 : ℝ) : ℂ)) (by norm_num)).norm
  have hle : ∀ n : ℕ,
      ‖LSeries.term (fun n : ℕ => ((Λ n * (Real.log n - Λ n) : ℝ) : ℂ)) w n‖ ≤
      ‖LSeries.term (fun n : ℕ => ((Λ n * (Real.log n - Λ n) : ℝ) : ℂ)) ((3 / 4 : ℝ) : ℂ) n‖ := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term]
    · simp only [LSeries.norm_term_eq, hn, ↓reduceIte, Complex.ofReal_re]
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
      exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
        (Real.rpow_le_rpow_of_exponent_le hn1 hw)
  have hw_sum := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle h34
  exact (norm_tsum_le_tsum_norm hw_sum).trans (hw_sum.tsum_le_tsum hle h34)

lemma L2_LSeriesSummable {w : ℂ} (hw : 1 < w.re) :
    LSeriesSummable (fun n : ℕ => ((Λ n ^ 2 : ℝ) : ℂ)) w := by
  set ε : ℝ := (w.re - 1) / 2 with hεdef
  have hε : 0 < ε := by rw [hεdef]; linarith
  have hdom : Summable (fun n : ℕ => ((4 / ε) ^ 2) * ((n : ℝ) ^ (1 + ε))⁻¹) :=
    (Real.summable_nat_rpow_inv.mpr (by linarith)).mul_left _
  have hnorm : Summable (fun n : ℕ => ‖LSeries.term (fun n : ℕ => ((Λ n ^ 2 : ℝ) : ℂ)) w n‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hdom
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term]; positivity
    · have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
      simp only [LSeries.norm_term_eq, hn, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (sq_nonneg (Λ n))]
      have h1 : Real.log ((n : ℝ) ^ (ε / 2)) ≤ (n : ℝ) ^ (ε / 2) := by
        have := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn0 (ε / 2)); linarith
      rw [Real.log_rpow hn0] at h1
      have h2 : Real.log n ≤ (4 / ε) * (n : ℝ) ^ (ε / 2) := by
        have hnn : 0 ≤ (n : ℝ) ^ (ε / 2) := by positivity
        calc Real.log n = (2 / ε) * ((ε / 2) * Real.log n) := by field_simp [hε.ne']
          _ ≤ (2 / ε) * (n : ℝ) ^ (ε / 2) := mul_le_mul_of_nonneg_left h1 (by positivity)
          _ ≤ (4 / ε) * (n : ℝ) ^ (ε / 2) :=
              mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) hε.le) hnn
      have hΛ : Λ n ^ 2 ≤ (4 / ε) ^ 2 * (n : ℝ) ^ ε := by
        have hsq := pow_le_pow_left₀ ArithmeticFunction.vonMangoldt_nonneg
          (ArithmeticFunction.vonMangoldt_le_log.trans h2) 2
        calc Λ n ^ 2 ≤ (4 / ε) ^ 2 * ((n : ℝ) ^ (ε / 2)) ^ 2 := by nlinarith
          _ = (4 / ε) ^ 2 * (n : ℝ) ^ ε := by
              rw [← Real.rpow_natCast ((n : ℝ) ^ (ε / 2)) 2, ← Real.rpow_mul hn0.le]; congr 2; ring
      calc Λ n ^ 2 / (n : ℝ) ^ w.re
          ≤ ((4 / ε) ^ 2 * (n : ℝ) ^ ε) / (n : ℝ) ^ (1 + 2 * ε) :=
            div_le_div₀ (by positivity) hΛ (by positivity)
              (Real.rpow_le_rpow_of_exponent_le hn1 (by rw [hεdef]; linarith))
        _ = (4 / ε) ^ 2 * ((n : ℝ) ^ (1 + ε))⁻¹ := by
            rw [mul_div_assoc, ← Real.rpow_sub hn0, show ε - (1 + 2 * ε) = -(1 + ε) by ring,
              Real.rpow_neg hn0.le]
  exact hnorm.of_norm

/-- For `Re w > 1`, `L₂(w) = (ζ'/ζ)'(w) - E₂(w)`. -/
theorem L2_eq_deriv_logDeriv_sub_E2 {w : ℂ} (hw : 1 < w.re) :
    L2 w = deriv (logDeriv riemannZeta) w - E2 w := by
  have habs : LSeries.abscissaOfAbsConv (fun n : ℕ => ((Λ n : ℝ) : ℂ)) ≤ (1 : EReal) :=
    LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy =>
      ArithmeticFunction.LSeriesSummable_vonMangoldt (by simpa using hy)
  have hderiv := LSeries_deriv (lt_of_le_of_lt habs (EReal.coe_lt_coe_iff.mpr hw))
  have hev : LSeries (fun n : ℕ => ((Λ n : ℝ) : ℂ)) =ᶠ[𝓝 w] (fun s => -logDeriv riemannZeta s) := by
    have hopen : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds hw] with s hs
    rw [ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs]
    simp [logDeriv, neg_div]
  rw [hev.deriv_eq, show (fun s => -logDeriv riemannZeta s) = -logDeriv riemannZeta from rfl,
    deriv.neg] at hderiv
  have hlogMul : deriv (logDeriv riemannZeta) w =
      LSeries (LSeries.logMul (fun n : ℕ => ((Λ n : ℝ) : ℂ))) w := by
    linear_combination -hderiv
  have hadd : LSeries (LSeries.logMul (fun n : ℕ => ((Λ n : ℝ) : ℂ))) w = L2 w + E2 w := by
    unfold L2 E2 LSeries
    rw [← Summable.tsum_add (L2_LSeriesSummable hw) (E2_LSeriesSummable (by linarith))]
    refine tsum_congr fun n => ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term]
    · simp only [LSeries.term_of_ne_zero hn, LSeries.logMul]; push_cast; ring
  rw [hlogMul, hadd]; ring

lemma integrable_mellin_kernel {c : ℝ} (hc1 : -2 < c) (hc2 : c < 2) :
    Integrable (fun t : ℝ => 4 / (4 - ((c : ℂ) + (t : ℂ) * Complex.I) ^ 2)) := by
  have heq : (fun t : ℝ => 4 / (4 - ((c : ℂ) + (t : ℂ) * Complex.I) ^ 2)) =
      fun t => 1 / (((2 + c : ℝ) : ℂ) - Complex.I * ((-t : ℝ) : ℂ)) +
        1 / (((2 - c : ℝ) : ℂ) + Complex.I * ((-t : ℝ) : ℂ)) := by
    ext t
    have h1 : ((2 + c : ℝ) : ℂ) - Complex.I * ((-t : ℝ) : ℂ) ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    have h2 : ((2 - c : ℝ) : ℂ) + Complex.I * ((-t : ℝ) : ℂ) ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    have hfac : 4 - ((c : ℂ) + (t : ℂ) * Complex.I) ^ 2 =
        (((2 + c : ℝ) : ℂ) - Complex.I * ((-t : ℝ) : ℂ)) *
          (((2 - c : ℝ) : ℂ) + Complex.I * ((-t : ℝ) : ℂ)) := by push_cast; ring
    rw [hfac]; field_simp [h1, h2]; push_cast; ring
  rw [heq]
  exact (integrable_inv_prod_linear (by linarith) (by linarith)).comp_neg

/-- Generic Fubini-Mellin representation for `c ∈ (-2, 2)`, `1 < α + c`, `x > 0`. -/
theorem mellin_weighted_L2 {c α x : ℝ} (hc1 : -2 < c) (hc2 : c < 2)
    (hαc : 1 < α + c) (hx : 0 < x) :
    ((∑' n : ℕ, (Λ n ^ 2 / (n : ℝ) ^ α) * (montgomeryWeight x n) ^ 2 : ℝ) : ℂ) =
      (1 / (2 * Real.pi) : ℂ) *
        ∫ t : ℝ, (4 / (4 - ((c : ℂ) + (t : ℂ) * Complex.I) ^ 2)) *
          (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I) *
          L2 (((α + c : ℝ) : ℂ) + (t : ℂ) * Complex.I) := by
  let F : ℕ → ℝ → ℂ := fun n t =>
    if n = 0 then 0 else
      ((Λ n ^ 2 / (n : ℝ) ^ α : ℝ) : ℂ) *
        (4 / (4 - ((c : ℂ) + (t : ℂ) * Complex.I) ^ 2)) *
        ((x / (n : ℝ) : ℝ) : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I)
  have hker := integrable_mellin_kernel hc1 hc2
  have hsum_L2 := (L2_LSeriesSummable (w := ((α + c : ℝ) : ℂ)) (by simpa using hαc)).norm
  have hF_int : ∀ n : ℕ, Integrable (F n) := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [F]
    · have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hq : 0 < x / (n : ℝ) := div_pos hx hn0
      refine (hker.norm.const_mul (Λ n ^ 2 / (n : ℝ) ^ α * (x / (n : ℝ)) ^ c)).mono' ?_ ?_
      · simp only [F, hn, ↓reduceIte]
        have hcpow : Continuous (fun t : ℝ => ((x / (n : ℝ) : ℝ) : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I)) := by
          have hne : ((x / (n : ℝ) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq.ne'
          have heq : (fun t : ℝ => ((x / (n : ℝ) : ℝ) : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I)) =
              fun t : ℝ => Complex.exp (Complex.log ((x / (n : ℝ) : ℝ) : ℂ) * ((c : ℂ) + (t : ℂ) * Complex.I)) := by
            ext t; exact Complex.cpow_def_of_ne_zero hne _
          rw [heq]
          exact Complex.continuous_exp.comp
            (continuous_const.mul (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)))
        exact (aestronglyMeasurable_const.mul hker.aestronglyMeasurable).mul hcpow.aestronglyMeasurable
      · refine Eventually.of_forall fun t => ?_
        simp only [F, hn, ↓reduceIte, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (div_nonneg (sq_nonneg _) (Real.rpow_nonneg hn0.le _)),
          Complex.norm_cpow_eq_rpow_re_of_pos hq, add_re, ofReal_re, mul_re, I_re, mul_zero,
          ofReal_im, I_im, mul_one, sub_self, add_zero]
        exact le_of_eq (by ring)
  have hF_sum : Summable (fun n : ℕ => ∫ t : ℝ, ‖F n t‖) := by
    set K : ℝ := ∫ t : ℝ, ‖4 / (4 - ((c : ℂ) + (t : ℂ) * Complex.I) ^ 2)‖
    have hK_nn : 0 ≤ K := integral_nonneg fun _ => norm_nonneg _
    have hdom := hsum_L2.mul_left (x ^ c * K)
    refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
      (fun n => ?_) hdom
    rcases eq_or_ne n 0 with rfl | hn
    · simp [F]
    · have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hq : 0 < x / (n : ℝ) := div_pos hx hn0
      have hnorm : ∀ t : ℝ, ‖F n t‖ =
          (Λ n ^ 2 / (n : ℝ) ^ (α + c) * x ^ c) *
            ‖4 / (4 - ((c : ℂ) + (t : ℂ) * Complex.I) ^ 2)‖ := by
        intro t
        simp only [F, hn, ↓reduceIte, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (div_nonneg (sq_nonneg _) (Real.rpow_nonneg hn0.le _)),
          Complex.norm_cpow_eq_rpow_re_of_pos hq, add_re, ofReal_re, mul_re, I_re, mul_zero,
          ofReal_im, I_im, mul_one, sub_self, add_zero, Real.div_rpow hx.le hn0.le,
          Real.rpow_add hn0]
        ring
      simp_rw [hnorm]
      rw [integral_const_mul]
      simp only [LSeries.norm_term_eq, hn, ↓reduceIte, Complex.ofReal_re, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (Λ n))]
      exact le_of_eq (by dsimp only [K]; ring)
  have htsum_ne_top : (∑' n : ℕ, ∫⁻ t : ℝ, ‖F n t‖ₑ) ≠ ⊤ := by
    have hconv : ∀ n : ℕ, (∫⁻ t : ℝ, ‖F n t‖ₑ) = ENNReal.ofReal (∫ t : ℝ, ‖F n t‖) := fun n =>
      (ofReal_integral_norm_eq_lintegral_eNorm (hF_int n)).symm
    simp_rw [hconv]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => integral_nonneg fun _ => norm_nonneg _) hF_sum]
    exact ENNReal.ofReal_ne_top
  have hfub := MeasureTheory.integral_tsum (fun n => (hF_int n).aestronglyMeasurable) htsum_ne_top
  have hpoint : ∀ t : ℝ, (∑' n : ℕ, F n t) =
        (4 / (4 - ((c : ℂ) + (t : ℂ) * Complex.I) ^ 2)) *
          (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I) *
          L2 (((α + c : ℝ) : ℂ) + (t : ℂ) * Complex.I) := by
    intro t
    unfold L2 LSeries
    rw [← tsum_mul_left]
    refine tsum_congr fun n => ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp [F, LSeries.term]
    · have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      simp only [F, hn, ↓reduceIte, LSeries.term_of_ne_zero hn]
      have hdiv_cpow : ((x / (n : ℝ) : ℝ) : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I) =
          (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I) /
            (n : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I) := by
        have hq : 0 < x / (n : ℝ) := div_pos hx hn0
        rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hq.ne'),
          Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
          Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn),
          ← Complex.ofReal_natCast, ← Complex.ofReal_log hq.le, ← Complex.ofReal_log hx.le,
          ← Complex.ofReal_log hn0.le, Real.log_div hx.ne' hn0.ne', ← Complex.exp_sub]
        congr 1; push_cast; ring
      have hpow_n : (n : ℂ) ^ (((α + c : ℝ) : ℂ) + (t : ℂ) * Complex.I) =
          (((n : ℝ) ^ α : ℝ) : ℂ) * (n : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I) := by
        rw [← Complex.ofReal_natCast, Complex.ofReal_cpow hn0.le,
          ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hn0.ne')]
        congr 1; push_cast; ring
      rw [hdiv_cpow, hpow_n]; push_cast; ring
  have hterm : ∀ n : ℕ, (1 / (2 * Real.pi) : ℂ) * (∫ t : ℝ, F n t) =
        (((Λ n ^ 2 / (n : ℝ) ^ α) * (montgomeryWeight x n) ^ 2 : ℝ) : ℂ) := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [F]
    · have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hq : 0 < x / (n : ℝ) := div_pos hx hn0
      have hpull : ∫ t : ℝ, F n t = ((Λ n ^ 2 / (n : ℝ) ^ α : ℝ) : ℂ) *
          ∫ t : ℝ, (4 / (4 - ((c : ℂ) + (t : ℂ) * Complex.I) ^ 2)) *
            ((x / (n : ℝ) : ℝ) : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I) := by
        rw [← integral_const_mul]
        refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun t => ?_)
        simp only [F, hn, ↓reduceIte]; ring
      rw [hpull, mul_left_comm, mellin_montgomeryWeight hc1 hc2 hq]
      have hmin : min (x / (n : ℝ)) (x / (n : ℝ))⁻¹ = montgomeryWeight x n := by
        unfold montgomeryWeight; rw [inv_div, min_comm]
      rw [hmin]; push_cast; ring
  rw [Complex.ofReal_tsum]
  simp_rw [← hterm]
  rw [tsum_mul_left, hfub.symm]
  congr 1
  exact MeasureTheory.integral_congr_ae (Eventually.of_forall hpoint)

/-- Exact Mellin integral representation of `D(x)` on `Re s = 1`. -/
theorem D_eq_mellin_integral {x : ℝ} (hx : 0 < x) :
    (D x : ℂ) = (1 / (2 * Real.pi) : ℂ) *
      ∫ t : ℝ, (4 / (4 - ((1 : ℂ) + (t : ℂ) * Complex.I) ^ 2)) *
        (x : ℂ) ^ ((1 : ℂ) + (t : ℂ) * Complex.I) *
        L2 (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) := by
  have h := mellin_weighted_L2 (c := 1) (α := 1) (by norm_num) (by norm_num) (by norm_num) hx
  simp only [Real.rpow_one, show (1 : ℝ) + 1 = 2 by norm_num] at h
  simpa [D] using h

/-- Exact Mellin integral representation of `Q(x)` on `Re s = 3/2`. -/
theorem Q_eq_mellin_integral {x : ℝ} (hx : 0 < x) :
    (Q x : ℂ) = (1 / (2 * Real.pi) : ℂ) *
      ∫ t : ℝ, (4 / (4 - (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) ^ 2)) *
        (x : ℂ) ^ (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
        L2 (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) := by
  have h := mellin_weighted_L2 (c := 3 / 2) (α := 0) (by norm_num) (by norm_num) (by norm_num) hx
  simp only [Real.rpow_zero, div_one, zero_add] at h
  simpa [Q] using h

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `L₂(2) = (ζ'/ζ)'(2) - E₂(2)` and `E₂` is differentiable at `w = 1`. -/
example : L2 2 = deriv (logDeriv riemannZeta) 2 - E2 2 ∧ DifferentiableAt ℂ E2 1 :=
  ⟨L2_eq_deriv_logDeriv_sub_E2 (by norm_num), E2_differentiableAt (by norm_num)⟩

end HardGapBarrier1.SubHorizonRS2
