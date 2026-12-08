/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import HardGapBarrier1.T1_GoldenUnitarity
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Section — Complete Golden-Ratio Weight-Unitarity (`T2A_GoldenCompact`)

Closes open gap's compact golden-ratio weight-unitarity gap (`A ∈ [0, log 3 - 2 log φ]`)
purely analytically in 100% Mathlib-only Lean 4 (zero interval arithmetic, zero `sorry`,
standard axioms only):

For any `lam > 0` and `u ∈ (0, 1]`, writing `q = exp (-lam) ∈ (0, 1)`:
- For `j ≥ 1`, `1 / (u + j) ≤ 1 / j`, so `∑_{j ≥ 1} (j + 1) q^j / (u + j) ≤ q / (1 - q) - log (1 - q)`.
- For `j ≥ 0`, `exp (2 lam u) ≥ 1` and `1 / (j + 2 - u) ≥ 1 / (j + 2)`, so
  `exp (2 lam u) ∑_{j ≥ 0} (j + 1) q^{j + 2} / (j + 2 - u) ≥ q^2 / (1 - q) + log (1 - q) + q`.
- Subtracting yields the exact sharp linear envelope
  `u * ∑' j, w_lambda_term lam u j ≤ 1 + (-2 * log (1 - q)) * u`.
- At `lam = A + lambda_unit` (`A ≥ 0`), `q ≤ φ^{-2}` gives `1 - q ≥ φ^{-1}` and
  `-2 * log (1 - q) ≤ 2 * log φ = lambda_unit`, whence
  `exp (A * u) * w_lambda (A + lambda_unit) u ≤ exp (-lambda_unit * u) * (1 + lambda_unit * u) ≤ 1`.
-/

set_option autoImplicit false

open scoped BigOperators Topology
open Filter Set

namespace HardGapBarrier1.HadamardBFH

noncomputable section

/-- Positive-part upper series identity for `0 ≤ q < 1`:
`∑' k : ℕ, ((k + 2 : ℝ) / (k + 1 : ℝ)) * q ^ (k + 1) = q / (1 - q) - log (1 - q)`. -/
private lemma hasSum_pos_envelope {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    HasSum (fun k : ℕ => (((k + 1 : ℕ) : ℝ) + 1) / ((k : ℝ) + 1) * q ^ (k + 1))
      (q / (1 - q) - Real.log (1 - q)) := by
  have hgeo : HasSum (fun k : ℕ => q ^ (k + 1)) (q / (1 - q)) := by
    have h := (hasSum_geometric_of_lt_one hq0 hq1).mul_left q
    convert h using 1
    · ext k; rw [pow_succ']
    · ring
  have hlog : HasSum (fun k : ℕ => q ^ (k + 1) / ((k : ℝ) + 1)) (-Real.log (1 - q)) := by
    have habs : |q| < 1 := by rwa [abs_of_nonneg hq0]
    exact Real.hasSum_pow_div_log_of_abs_lt_one habs
  have hadd := hgeo.add hlog
  convert hadd using 1
  ext k
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  push_cast
  field_simp [hk1.ne']

/-- Negative-part lower series identity for `0 ≤ q < 1`:
`∑' j : ℕ, ((j + 1 : ℝ) / (j + 2 : ℝ)) * q ^ (j + 2) = q^2 / (1 - q) + log (1 - q) + q`. -/
private lemma hasSum_neg_envelope {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    HasSum (fun j : ℕ => ((j : ℝ) + 1) / ((j : ℝ) + 2) * q ^ (j + 2))
      (q ^ 2 / (1 - q) + Real.log (1 - q) + q) := by
  have hgeo : HasSum (fun j : ℕ => q ^ (j + 2)) (q ^ 2 / (1 - q)) := by
    have h := (hasSum_geometric_of_lt_one hq0 hq1).mul_left (q ^ 2)
    convert h using 1
    · ext j; rw [pow_add, mul_comm]
    · ring
  have hlog_full : HasSum (fun k : ℕ => q ^ (k + 1) / ((k : ℝ) + 1)) (-Real.log (1 - q)) := by
    have habs : |q| < 1 := by rwa [abs_of_nonneg hq0]
    exact Real.hasSum_pow_div_log_of_abs_lt_one habs
  have hlog_shift : HasSum (fun j : ℕ => q ^ (j + 2) / ((j : ℝ) + 2)) (-Real.log (1 - q) - q) := by
    have h1 := (hasSum_nat_add_iff' 1 (f := fun k : ℕ => q ^ (k + 1) / ((k : ℝ) + 1))).mpr hlog_full
    simp only [Finset.sum_range_one, Nat.cast_zero, zero_add, pow_one, div_one] at h1
    convert h1 using 1
    ext j
    push_cast
    ring_nf
  have hsub := hgeo.sub hlog_shift
  convert hsub using 1
  · ext j
    have hj2 : (0 : ℝ) < (j : ℝ) + 2 := by positivity
    field_simp [hj2.ne']
    ring
  · ring

/-- Sharp linear envelope for `w_lambda` valid for ALL `lam > 0` and ALL `u ∈ (0, 1]`:
`u * ∑' j, w_lambda_term lam u j ≤ 1 + (-2 * log (1 - exp (-lam))) * u`. -/
theorem u_mul_tsum_w_lambda_term_le_sharp {lam u : ℝ} (hlam : 0 < lam)
    (hu0 : 0 < u) (hu1 : u ≤ 1) :
    u * (∑' j : ℕ, w_lambda_term lam u j) ≤
      1 + (-2 * Real.log (1 - Real.exp (-lam))) * u := by
  set q : ℝ := Real.exp (-lam) with hq_def
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q < 1 := exp_neg_lt_one hlam
  have h1mq_pos : 0 < 1 - q := sub_pos.mpr hq1
  have hq_pow : ∀ j : ℕ, Real.exp (-(lam * (j : ℝ))) = q ^ j := fun j => by
    rw [hq_def, ← Real.exp_nat_mul]; congr 1; ring
  have hq_fac : Real.exp (-(2 * lam * (1 - u))) = q ^ 2 * Real.exp (2 * lam * u) := by
    rw [hq_def, sq, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  -- Define positive tail (j ≥ 1) and negative part (j ≥ 0)
  let P : ℕ → ℝ := fun k => (((k + 1 : ℕ) : ℝ) + 1) * q ^ (k + 1) / (u + ((k + 1 : ℕ) : ℝ))
  let N : ℕ → ℝ := fun j =>
    ((j : ℝ) + 1) * q ^ (j + 2) * Real.exp (2 * lam * u) / ((j : ℝ) + 2 - u)
  have hP_env := hasSum_pos_envelope hq0 hq1
  have hN_env := hasSum_neg_envelope hq0 hq1
  have hP_le : ∀ k : ℕ, P k ≤ (((k + 1 : ℕ) : ℝ) + 1) / ((k : ℝ) + 1) * q ^ (k + 1) := by
    intro k
    dsimp only [P]
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hden : (k : ℝ) + 1 ≤ u + ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
    have h1 : (((k + 1 : ℕ) : ℝ) + 1) / (u + ((k + 1 : ℕ) : ℝ)) ≤
        (((k + 1 : ℕ) : ℝ) + 1) / ((k : ℝ) + 1) :=
      div_le_div_of_nonneg_left (by positivity) hk1 hden
    calc
      (((k + 1 : ℕ) : ℝ) + 1) * q ^ (k + 1) / (u + ((k + 1 : ℕ) : ℝ))
          = ((((k + 1 : ℕ) : ℝ) + 1) / (u + ((k + 1 : ℕ) : ℝ))) * q ^ (k + 1) := by ring
      _ ≤ ((((k + 1 : ℕ) : ℝ) + 1) / ((k : ℝ) + 1)) * q ^ (k + 1) :=
            mul_le_mul_of_nonneg_right h1 (pow_nonneg hq0 _)
  have hP_summ : Summable P :=
    Summable.of_nonneg_of_le (fun k => by dsimp only [P]; positivity) hP_le hP_env.summable
  have hN_ge : ∀ j : ℕ, ((j : ℝ) + 1) / ((j : ℝ) + 2) * q ^ (j + 2) ≤ N j := by
    intro j
    dsimp only [N]
    have hden_pos : 0 < (j : ℝ) + 2 - u := by linarith
    have hden_le : (j : ℝ) + 2 - u ≤ (j : ℝ) + 2 := by linarith
    have hexp_ge : (1 : ℝ) ≤ Real.exp (2 * lam * u) :=
      Real.one_le_exp (by positivity)
    have hfrac : 1 / ((j : ℝ) + 2) ≤ 1 / ((j : ℝ) + 2 - u) :=
      one_div_le_one_div_of_le hden_pos hden_le
    calc
      ((j : ℝ) + 1) / ((j : ℝ) + 2) * q ^ (j + 2)
          = ((j : ℝ) + 1) * q ^ (j + 2) * (1 * (1 / ((j : ℝ) + 2))) := by ring
      _ ≤ ((j : ℝ) + 1) * q ^ (j + 2) * (Real.exp (2 * lam * u) * (1 / ((j : ℝ) + 2 - u))) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact mul_le_mul hexp_ge hfrac (by positivity) (by positivity)
      _ = ((j : ℝ) + 1) * q ^ (j + 2) * Real.exp (2 * lam * u) / ((j : ℝ) + 2 - u) := by ring
  have hN_summ : Summable N := by
    have hdom : Summable (fun j : ℕ => Real.exp (2 * lam * u) * q ^ (j + 2)) :=
      ((summable_geometric_of_lt_one hq0 hq1).mul_left (q ^ 2)).mul_left (Real.exp (2 * lam * u)) |>.congr fun j => by
        rw [pow_add]; ring
    refine Summable.of_nonneg_of_le (fun j => ?_) (fun j => ?_) hdom
    · dsimp only [N]
      have : 0 < (j : ℝ) + 2 - u := by linarith
      positivity
    · dsimp only [N]
      have hden_pos : 0 < (j : ℝ) + 2 - u := by linarith
      have hrat : ((j : ℝ) + 1) / ((j : ℝ) + 2 - u) ≤ 1 := by
        rw [div_le_one hden_pos]; linarith
      calc
        ((j : ℝ) + 1) * q ^ (j + 2) * Real.exp (2 * lam * u) / ((j : ℝ) + 2 - u)
            = (((j : ℝ) + 1) / ((j : ℝ) + 2 - u)) * (Real.exp (2 * lam * u) * q ^ (j + 2)) := by
                ring
        _ ≤ 1 * (Real.exp (2 * lam * u) * q ^ (j + 2)) :=
              mul_le_mul_of_nonneg_right hrat (by positivity)
        _ = Real.exp (2 * lam * u) * q ^ (j + 2) := one_mul _
  -- Decompose ∑' j, w_lambda_term lam u j = 1/u + (∑' k, P k) - (∑' j, N j)
  have hsumm_w := summable_w_lambda_term hlam hu0 hu1
  have hsplit : ∑' j : ℕ, w_lambda_term lam u j = 1 / u + (∑' k : ℕ, P k) - (∑' j : ℕ, N j) := by
    rw [hsumm_w.tsum_eq_zero_add, hN_summ.tsum_eq_zero_add]
    have h0 : w_lambda_term lam u 0 = 1 / u - N 0 := by
      unfold w_lambda_term
      dsimp only [N]
      rw [hq_pow 0, hq_fac]
      simp only [Nat.cast_zero, zero_add, pow_zero, mul_one, one_mul, add_zero]
    have hsucc : ∀ k : ℕ, w_lambda_term lam u (k + 1) = P k - N (k + 1) := by
      intro k
      unfold w_lambda_term
      dsimp only [P, N]
      rw [hq_pow (k + 1), hq_fac]
      have hpow : q ^ (k + 1) * q ^ 2 = q ^ (k + 1 + 2) := by rw [← pow_add]
      push_cast
      ring_nf
    have hN_tail_summ : Summable (fun k : ℕ => N (k + 1)) :=
      hN_summ.comp_injective Nat.succ_injective
    have htsum_tail : ∑' k : ℕ, w_lambda_term lam u (k + 1) =
        (∑' k : ℕ, P k) - ∑' k : ℕ, N (k + 1) := by
      rw [← hP_summ.tsum_sub hN_tail_summ]
      exact tsum_congr hsucc
    rw [h0, htsum_tail]
    ring
  -- Bound P from above and N from below
  have hP_tsum : ∑' k : ℕ, P k ≤ q / (1 - q) - Real.log (1 - q) := by
    rw [← hP_env.tsum_eq]
    exact hP_summ.tsum_le_tsum hP_le hP_env.summable
  have hN_tsum : q ^ 2 / (1 - q) + Real.log (1 - q) + q ≤ ∑' j : ℕ, N j := by
    rw [← hN_env.tsum_eq]
    exact hN_env.summable.tsum_le_tsum hN_ge hN_summ
  have hdiff_alg : (q / (1 - q) - Real.log (1 - q)) - (q ^ 2 / (1 - q) + Real.log (1 - q) + q) =
      -2 * Real.log (1 - q) := by
    have h1 : q / (1 - q) - q ^ 2 / (1 - q) = q := by
      field_simp [h1mq_pos.ne']
    linarith
  have hsum_le : ∑' j : ℕ, w_lambda_term lam u j ≤ 1 / u + (-2 * Real.log (1 - q)) := by
    rw [hsplit]
    linarith
  calc
    u * (∑' j : ℕ, w_lambda_term lam u j)
        ≤ u * (1 / u + (-2 * Real.log (1 - q))) :=
          mul_le_mul_of_nonneg_left hsum_le hu0.le
    _ = 1 + (-2 * Real.log (1 - q)) * u := by field_simp [hu0.ne']

/-- **Global Golden-Ratio Weight-Unitarity across ALL `A ≥ 0` and ALL `u ∈ (0, 1]`:**
`exp (A * u) * w_lambda (A + lambda_unit) u ≤ 1`.
Closes open gap's compact interval `A ∈ [0, log 3 - 2 log φ]` and unifies it with
`T1_GoldenUnitarity.global_weight_unitarity_golden_upper`. -/
theorem global_weight_unitarity_golden_all_A :
    ∀ A u : ℝ, 0 ≤ A → 0 < u → u ≤ 1 →
      Real.exp (A * u) * w_lambda (A + lambda_unit) u ≤ 1 := by
  intro A u hA hu0 hu1
  have hlam : 0 < A + lambda_unit := by linarith [lambda_unit_pos]
  unfold w_lambda
  have hmul : Real.exp (A * u) * (u * Real.exp (-((A + lambda_unit) * u)) *
      ∑' j : ℕ, w_lambda_term (A + lambda_unit) u j) =
      Real.exp (-(lambda_unit * u)) * (u * ∑' j : ℕ, w_lambda_term (A + lambda_unit) u j) := by
    have hexp : Real.exp (A * u) * Real.exp (-((A + lambda_unit) * u)) =
        Real.exp (-(lambda_unit * u)) := by
      rw [← Real.exp_add]; congr 1; ring
    calc
      Real.exp (A * u) * (u * Real.exp (-((A + lambda_unit) * u)) *
          ∑' j : ℕ, w_lambda_term (A + lambda_unit) u j)
          = (Real.exp (A * u) * Real.exp (-((A + lambda_unit) * u))) *
              (u * ∑' j : ℕ, w_lambda_term (A + lambda_unit) u j) := by ring
      _ = Real.exp (-(lambda_unit * u)) * (u * ∑' j : ℕ, w_lambda_term (A + lambda_unit) u j) := by
            rw [hexp]
  rw [hmul]
  have hsharp := u_mul_tsum_w_lambda_term_le_sharp hlam hu0 hu1
  -- Since A ≥ 0, exp(-(A + lambda_unit)) ≤ exp(-lambda_unit), hence 1 - q ≥ 1 / φ
  have hq_le : Real.exp (-(A + lambda_unit)) ≤ Real.exp (-lambda_unit) :=
    Real.exp_le_exp.mpr (by linarith)
  have h1mq_ge : 1 / Real.goldenRatio ≤ 1 - Real.exp (-(A + lambda_unit)) := by
    rw [← one_sub_exp_neg_lambda_unit]
    linarith
  have hlog_ge : -Real.log Real.goldenRatio ≤ Real.log (1 - Real.exp (-(A + lambda_unit))) := by
    have hφ : 0 < Real.goldenRatio := Real.goldenRatio_pos
    have h1 := Real.log_le_log (one_div_pos.mpr hφ) h1mq_ge
    rwa [one_div, Real.log_inv] at h1
  have hslope_le : -2 * Real.log (1 - Real.exp (-(A + lambda_unit))) ≤ lambda_unit := by
    have hlu : lambda_unit = 2 * Real.log Real.goldenRatio := rfl
    linarith
  have hlin : 1 + (-2 * Real.log (1 - Real.exp (-(A + lambda_unit)))) * u ≤
      1 + lambda_unit * u := by nlinarith
  have hexp_le : 1 + lambda_unit * u ≤ Real.exp (lambda_unit * u) := by
    linarith [Real.add_one_le_exp (lambda_unit * u)]
  calc
    Real.exp (-(lambda_unit * u)) * (u * ∑' j : ℕ, w_lambda_term (A + lambda_unit) u j)
        ≤ Real.exp (-(lambda_unit * u)) * Real.exp (lambda_unit * u) :=
          mul_le_mul_of_nonneg_left (le_trans hsharp (le_trans hlin hexp_le)) (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]

/-- Compact-branch corollary on `A ∈ [0, log 3 - 2 log φ]`:
`exp (A * u) * w_lambda (A + 2 log φ) u ≤ 1` for all `u ∈ (0, 1]`. -/
theorem global_weight_unitarity_golden_compact {A u : ℝ}
    (hA0 : 0 ≤ A) (_hA1 : A ≤ Real.log 3 - lambda_unit) (hu0 : 0 < u) (hu1 : u ≤ 1) :
    Real.exp (A * u) * w_lambda (A + lambda_unit) u ≤ 1 :=
  global_weight_unitarity_golden_all_A A u hA0 hu0 hu1

/-- Direct corollary: for every `lam ≥ lambda_unit = 2 log φ` and `u ∈ (0, 1]`,
`w_lambda lam u ≤ 1`. -/
theorem w_lambda_le_one_of_ge_lambda_unit {lam u : ℝ}
    (hlam : lambda_unit ≤ lam) (hu0 : 0 < u) (hu1 : u ≤ 1) :
    w_lambda lam u ≤ 1 := by
  set A : ℝ := lam - lambda_unit
  have hA : 0 ≤ A := sub_nonneg.mpr hlam
  have h := global_weight_unitarity_golden_all_A A u hA hu0 hu1
  have hlam_eq : A + lambda_unit = lam := sub_add_cancel lam lambda_unit
  rw [hlam_eq] at h
  have hexp_ge : 1 ≤ Real.exp (A * u) := Real.one_le_exp (by positivity)
  have hw_nn : 0 ≤ w_lambda lam u :=
    w_lambda_nonneg (lt_of_lt_of_le lambda_unit_pos hlam) hu0 hu1
  nlinarith

/-- **Exact Right Derivative of the Carneiro–Chandee Weight at `u = 0⁺`:**
For every `lam > 0`, `(w_lambda lam u - 1) / u → log(e^{-lam} / (1 - e^{-lam})²)` as `u → 0⁺`. -/
theorem tendsto_w_lambda_slope_zero {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun u : ℝ => (w_lambda lam u - 1) / u) (𝓝[>] (0 : ℝ))
      (𝓝 (Real.log (Real.exp (-lam) / (1 - Real.exp (-lam)) ^ 2))) := by
  set q : ℝ := Real.exp (-lam) with hq_def
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq_pos : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := exp_neg_lt_one hlam
  have h1mq_pos : 0 < 1 - q := sub_pos.mpr hq1
  let P : ℝ → ℕ → ℝ := fun u k => (((k + 1 : ℕ) : ℝ) + 1) * q ^ (k + 1) / (u + ((k + 1 : ℕ) : ℝ))
  let N : ℝ → ℕ → ℝ := fun u j =>
    ((j : ℝ) + 1) * q ^ (j + 2) * Real.exp (2 * lam * u) / ((j : ℝ) + 2 - u)
  have hP_env := hasSum_pos_envelope hq0 hq1
  have hN_env := hasSum_neg_envelope hq0 hq1
  have hIoo : Set.Ioo (0 : ℝ) (1 / 2) ∈ 𝓝[>] (0 : ℝ) :=
    Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)
  have hP_tend : Tendsto (fun u => ∑' k : ℕ, P u k) (𝓝[>] (0 : ℝ))
      (𝓝 (q / (1 - q) - Real.log (1 - q))) := by
    rw [← hP_env.tsum_eq]
    refine tendsto_tsum_of_dominated_convergence hP_env.summable (fun k => ?_) ?_
    · have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have h1 : Tendsto (fun u : ℝ => (((k + 1 : ℕ) : ℝ) + 1) * q ^ (k + 1) / (u + ((k + 1 : ℕ) : ℝ)))
          (𝓝[>] 0) (𝓝 ((((k + 1 : ℕ) : ℝ) + 1) * q ^ (k + 1) / (0 + ((k + 1 : ℕ) : ℝ)))) :=
        (tendsto_const_nhds.div (tendsto_nhdsWithin_of_tendsto_nhds (continuous_id.add continuous_const).continuousAt)
          (by push_cast; linarith))
      convert h1 using 1
      push_cast; ring
    · filter_upwards [hIoo] with u hu k
      dsimp only [P]
      have hu0 : 0 < u := hu.1
      have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hden : (k : ℝ) + 1 ≤ u + ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
      rw [Real.norm_of_nonneg (by positivity)]
      have h1 : (((k + 1 : ℕ) : ℝ) + 1) / (u + ((k + 1 : ℕ) : ℝ)) ≤
          (((k + 1 : ℕ) : ℝ) + 1) / ((k : ℝ) + 1) :=
        div_le_div_of_nonneg_left (by positivity) hk1 hden
      calc (((k + 1 : ℕ) : ℝ) + 1) * q ^ (k + 1) / (u + ((k + 1 : ℕ) : ℝ))
          = ((((k + 1 : ℕ) : ℝ) + 1) / (u + ((k + 1 : ℕ) : ℝ))) * q ^ (k + 1) := by ring
        _ ≤ ((((k + 1 : ℕ) : ℝ) + 1) / ((k : ℝ) + 1)) * q ^ (k + 1) :=
              mul_le_mul_of_nonneg_right h1 (pow_nonneg hq0 _)
  have hN_dom : Summable (fun j : ℕ => Real.exp lam * q ^ (j + 2)) :=
    ((summable_geometric_of_lt_one hq0 hq1).mul_left (q ^ 2)).mul_left (Real.exp lam) |>.congr fun j => by
      rw [pow_add]; ring
  have hN_tend : Tendsto (fun u => ∑' j : ℕ, N u j) (𝓝[>] (0 : ℝ))
      (𝓝 (q ^ 2 / (1 - q) + Real.log (1 - q) + q)) := by
    rw [← hN_env.tsum_eq]
    refine tendsto_tsum_of_dominated_convergence hN_dom (fun j => ?_) ?_
    · have hj2 : (0 : ℝ) < (j : ℝ) + 2 := by positivity
      have hnum : Tendsto (fun u : ℝ => ((j : ℝ) + 1) * q ^ (j + 2) * Real.exp (2 * lam * u))
          (𝓝[>] 0) (𝓝 (((j : ℝ) + 1) * q ^ (j + 2) * Real.exp (2 * lam * 0))) :=
        tendsto_const_nhds.mul (tendsto_nhdsWithin_of_tendsto_nhds
          (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousAt)
      have hden : Tendsto (fun u : ℝ => (j : ℝ) + 2 - u) (𝓝[>] 0) (𝓝 ((j : ℝ) + 2 - 0)) :=
        tendsto_nhdsWithin_of_tendsto_nhds (continuous_const.sub continuous_id).continuousAt
      have hq' := hnum.div hden (by linarith)
      convert hq' using 1
      simp only [mul_zero, Real.exp_zero, mul_one, sub_zero]; ring
    · filter_upwards [hIoo] with u hu j
      dsimp only [N]
      have hden_pos : 0 < (j : ℝ) + 2 - u := by linarith [hu.2]
      rw [Real.norm_of_nonneg (by positivity)]
      have hrat : ((j : ℝ) + 1) / ((j : ℝ) + 2 - u) ≤ 1 := by
        rw [div_le_one hden_pos]; linarith [hu.2]
      have hexp : Real.exp (2 * lam * u) ≤ Real.exp lam :=
        Real.exp_le_exp.mpr (by nlinarith [hu.2])
      calc ((j : ℝ) + 1) * q ^ (j + 2) * Real.exp (2 * lam * u) / ((j : ℝ) + 2 - u)
          = (((j : ℝ) + 1) / ((j : ℝ) + 2 - u)) * (Real.exp (2 * lam * u) * q ^ (j + 2)) := by ring
        _ ≤ 1 * (Real.exp lam * q ^ (j + 2)) :=
              mul_le_mul hrat (mul_le_mul_of_nonneg_right hexp (pow_nonneg hq0 _)) (by positivity) zero_le_one
        _ = Real.exp lam * q ^ (j + 2) := one_mul _
  have hexp_slope : Tendsto (fun u : ℝ => (Real.exp (-(lam * u)) - 1) / u) (𝓝[>] (0 : ℝ)) (𝓝 (-lam)) := by
    have hd : HasDerivAt (fun u : ℝ => Real.exp (-(lam * u))) (-lam) 0 := by
      have h1 : HasDerivAt (fun u : ℝ => (-lam) * u) (-lam) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-lam)
      have h2 : HasDerivAt (fun u : ℝ => Real.exp ((-lam) * u)) (Real.exp ((-lam) * 0) * (-lam)) 0 :=
        h1.exp
      convert h2 using 1
      · ext u; congr 1; ring
      · simp
    have hts : Tendsto (slope (fun u : ℝ => Real.exp (-(lam * u))) 0) (𝓝[>] (0 : ℝ)) (𝓝 (-lam)) :=
      (hasDerivAt_iff_tendsto_slope.mp hd).mono_left
        (nhdsWithin_mono (0 : ℝ) (fun x (hx : 0 < x) => ne_of_gt hx))
    refine hts.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u _
    simp [slope_def_field, mul_zero, Real.exp_zero]
  have hexp_zero : Tendsto (fun u : ℝ => Real.exp (-(lam * u))) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have hc : Continuous (fun u : ℝ => Real.exp (-(lam * u))) := by fun_prop
    have ht : Tendsto (fun u : ℝ => Real.exp (-(lam * u))) (𝓝[>] (0 : ℝ)) (𝓝 (Real.exp (-(lam * 0)))) :=
      tendsto_nhdsWithin_of_tendsto_nhds (hc.tendsto (0 : ℝ))
    simpa [mul_zero, Real.exp_zero] using ht
  have hcomb : Tendsto (fun u : ℝ =>
      (Real.exp (-(lam * u)) - 1) / u + Real.exp (-(lam * u)) * ((∑' k : ℕ, P u k) - ∑' j : ℕ, N u j))
      (𝓝[>] (0 : ℝ))
      (𝓝 (-lam + 1 * ((q / (1 - q) - Real.log (1 - q)) - (q ^ 2 / (1 - q) + Real.log (1 - q) + q)))) :=
    hexp_slope.add (hexp_zero.mul (hP_tend.sub hN_tend))
  have hlim_eq : -lam + 1 * ((q / (1 - q) - Real.log (1 - q)) - (q ^ 2 / (1 - q) + Real.log (1 - q) + q)) =
      Real.log (q / (1 - q) ^ 2) := by
    have h1 : q / (1 - q) - q ^ 2 / (1 - q) = q := by field_simp [h1mq_pos.ne']
    rw [Real.log_div hq_pos.ne' (pow_ne_zero 2 h1mq_pos.ne'), Real.log_pow, hq_def, Real.log_exp]
    push_cast; linarith
  rw [hlim_eq] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [hIoo] with u hu
  have hu0 : 0 < u := hu.1
  have hu1 : u ≤ 1 := by linarith [hu.2]
  have hq_pow : ∀ j : ℕ, Real.exp (-(lam * (j : ℝ))) = q ^ j := fun j => by
    rw [hq_def, ← Real.exp_nat_mul]; congr 1; ring
  have hq_fac : Real.exp (-(2 * lam * (1 - u))) = q ^ 2 * Real.exp (2 * lam * u) := by
    rw [hq_def, sq, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hP_summ : Summable (P u) := by
    refine Summable.of_nonneg_of_le (fun k => by dsimp only [P]; positivity) (fun k => ?_) hP_env.summable
    dsimp only [P]
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hden : (k : ℝ) + 1 ≤ u + ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
    have h1 : (((k + 1 : ℕ) : ℝ) + 1) / (u + ((k + 1 : ℕ) : ℝ)) ≤
        (((k + 1 : ℕ) : ℝ) + 1) / ((k : ℝ) + 1) :=
      div_le_div_of_nonneg_left (by positivity) hk1 hden
    calc (((k + 1 : ℕ) : ℝ) + 1) * q ^ (k + 1) / (u + ((k + 1 : ℕ) : ℝ))
        = ((((k + 1 : ℕ) : ℝ) + 1) / (u + ((k + 1 : ℕ) : ℝ))) * q ^ (k + 1) := by ring
      _ ≤ ((((k + 1 : ℕ) : ℝ) + 1) / ((k : ℝ) + 1)) * q ^ (k + 1) :=
            mul_le_mul_of_nonneg_right h1 (pow_nonneg hq0 _)
  have hN_summ : Summable (N u) := by
    refine Summable.of_nonneg_of_le (fun j => ?_) (fun j => ?_) hN_dom
    · dsimp only [N]
      have hden_pos : 0 < (j : ℝ) + 2 - u := by linarith
      positivity
    · dsimp only [N]
      have hden_pos : 0 < (j : ℝ) + 2 - u := by linarith
      have hrat : ((j : ℝ) + 1) / ((j : ℝ) + 2 - u) ≤ 1 := by rw [div_le_one hden_pos]; linarith
      have hexp : Real.exp (2 * lam * u) ≤ Real.exp lam := Real.exp_le_exp.mpr (by nlinarith [hu.2])
      calc ((j : ℝ) + 1) * q ^ (j + 2) * Real.exp (2 * lam * u) / ((j : ℝ) + 2 - u)
          = (((j : ℝ) + 1) / ((j : ℝ) + 2 - u)) * (Real.exp (2 * lam * u) * q ^ (j + 2)) := by ring
        _ ≤ 1 * (Real.exp lam * q ^ (j + 2)) :=
              mul_le_mul hrat (mul_le_mul_of_nonneg_right hexp (pow_nonneg hq0 _)) (by positivity) zero_le_one
        _ = Real.exp lam * q ^ (j + 2) := one_mul _
  have hsumm_w := summable_w_lambda_term hlam hu0 hu1
  have hsplit : ∑' j : ℕ, w_lambda_term lam u j = 1 / u + (∑' k : ℕ, P u k) - ∑' j : ℕ, N u j := by
    rw [hsumm_w.tsum_eq_zero_add, hN_summ.tsum_eq_zero_add]
    have h0 : w_lambda_term lam u 0 = 1 / u - N u 0 := by
      unfold w_lambda_term; dsimp only [N]; rw [hq_pow 0, hq_fac]
      simp only [Nat.cast_zero, zero_add, pow_zero, mul_one, one_mul, add_zero]
    have hsucc : ∀ k : ℕ, w_lambda_term lam u (k + 1) = P u k - N u (k + 1) := by
      intro k; unfold w_lambda_term; dsimp only [P, N]; rw [hq_pow (k + 1), hq_fac]
      have hpow : q ^ (k + 1) * q ^ 2 = q ^ (k + 1 + 2) := by rw [← pow_add]
      push_cast
      calc (((k : ℝ) + 1) + 1) * q ^ (k + 1) * (1 / (u + ((k : ℝ) + 1)) - q ^ 2 * Real.exp (2 * lam * u) / (((k : ℝ) + 1) + 2 - u))
          = (((k : ℝ) + 1) + 1) * q ^ (k + 1) / (u + ((k : ℝ) + 1)) -
              (((k : ℝ) + 1) + 1) * (q ^ (k + 1) * q ^ 2) * Real.exp (2 * lam * u) / (((k : ℝ) + 1) + 2 - u) := by ring
        _ = (((k : ℝ) + 1) + 1) * q ^ (k + 1) / (u + ((k : ℝ) + 1)) -
              (((k : ℝ) + 1) + 1) * q ^ (k + 1 + 2) * Real.exp (2 * lam * u) / (((k : ℝ) + 1) + 2 - u) := by rw [hpow]
    have hN_tail_summ : Summable (fun k : ℕ => N u (k + 1)) :=
      hN_summ.comp_injective Nat.succ_injective
    have htsum_tail : ∑' k : ℕ, w_lambda_term lam u (k + 1) = (∑' k : ℕ, P u k) - ∑' k : ℕ, N u (k + 1) := by
      rw [← hP_summ.tsum_sub hN_tail_summ]
      exact tsum_congr hsucc
    rw [h0, htsum_tail]; ring
  unfold w_lambda
  rw [hsplit]
  field_simp [hu0.ne']
  ring

/-- Vanishing right derivative `w'_{lambda_unit}(0⁺) = 0` at the golden-ratio threshold
`lambda_unit = 2 log φ`. -/
theorem tendsto_w_lambda_slope_zero_golden :
    Tendsto (fun u : ℝ => (w_lambda lambda_unit u - 1) / u) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  simpa [w_deriv_zero_at_lambda_unit] using tendsto_w_lambda_slope_zero lambda_unit_pos

end

/-! ## Concrete Non-Vacuity Witnesses -/

/-- Concrete non-vacuity witness at `A = 0` (the critical golden-ratio endpoint) and
`A = 1 / 20 ∈ [0, log 3 - 2 log φ]`, `u = 1 / 2`. -/
example :
    w_lambda lambda_unit (1 / 2) ≤ 1 ∧
    Real.exp ((1 / 20 : ℝ) * (1 / 2)) * w_lambda ((1 / 20 : ℝ) + lambda_unit) (1 / 2) ≤ 1 := by
  refine ⟨?_, global_weight_unitarity_golden_all_A (1 / 20) (1 / 2) (by norm_num) (by norm_num) (by norm_num)⟩
  have h := global_weight_unitarity_golden_all_A 0 (1 / 2) le_rfl (by norm_num) (by norm_num)
  simpa using h

end HardGapBarrier1.HadamardBFH
