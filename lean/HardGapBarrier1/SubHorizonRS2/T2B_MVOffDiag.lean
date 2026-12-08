/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import HardGapBarrier1.SubHorizonRS2.T2B_MellinD
import FormalMath.MV.Final
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Section (`standalone formalization`) — Montgomery–Vaughan Off-Diagonal `L¹([0, 1])` Bound (`T2B_MVOffDiag`)

Proves the off-diagonal mean-square discrepancy of the literal prime sum
`S(x, t) = ∑_{n ≥ 1} (Λ(n) / √n) min(n/x, x/n) n^{-i t}` directly from the already-formalized
unconditional `Zeta23.MV.mvDiag_thirteen` (`MVDiag 13`) and `T2B_MellinD` (`Q_eq_main_add_error`,
`D_eq_log_add_error`):
1. `S_summable`, `continuous_S`, and uniform convergence of finite truncations `S_trunc N x t → S x t`.
2. `mv_offdiag_pointwise` (unconditional!):
   `|(∫ t in T..(2*T), ‖S x t‖²) - T * D x| ≤ 26 * (Q x + D x)` for all `x > 0`, `T ∈ ℝ`.
3. `mv_offdiag_l1_bound` (under `RiemannHypothesis`, `X = T / π`):
   `∫₀¹ |(1 / (T log X)) ∫_T^{2T} ‖S(X^α, t)‖² dt - D(X^α) / log X| dα`
   `≤ (104 / (3 π)) / log X + C / (log X)²`.
-/

set_option autoImplicit false

open scoped BigOperators ArithmeticFunction ComplexConjugate Topology
open Complex MeasureTheory Set Filter

namespace HardGapBarrier1.SubHorizonRS2

noncomputable section

/-! ## 1. Prime Sum `S(x, t)` and Uniform Convergence -/

/-- Prime sum coefficient `a_n(x) = (Λ(n) / √n) min(n/x, x/n)` (zero at `n = 0, 1`). -/
def primeCoeff (x : ℝ) (n : ℕ) : ℝ :=
  (Λ n / Real.sqrt n) * montgomeryWeight x n

/-- Literal Montgomery prime Dirichlet series `S(x, t) = ∑_{n ≥ 1} a_n(x) e^{-i t log n}`. -/
def S (x t : ℝ) : ℂ :=
  ∑' n : ℕ, (primeCoeff x n : ℂ) * Complex.exp (-((t * Real.log n : ℝ) : ℂ) * Complex.I)

/-- Finite truncation `S_N(x, t) = ∑_{n < N} a_n(x) e^{-i t log n}`. -/
def S_trunc (N : ℕ) (x t : ℝ) : ℂ :=
  ∑ n ∈ Finset.range N, (primeCoeff x n : ℂ) * Complex.exp (-((t * Real.log n : ℝ) : ℂ) * Complex.I)

lemma primeCoeff_zero (x : ℝ) : primeCoeff x 0 = 0 := by simp [primeCoeff]

lemma primeCoeff_one (x : ℝ) : primeCoeff x 1 = 0 := by simp [primeCoeff]

lemma primeCoeff_nonneg {x : ℝ} (hx : 0 < x) (n : ℕ) : 0 ≤ primeCoeff x n :=
  mul_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.sqrt_nonneg _))
    (montgomeryWeight_nonneg hx n)

lemma primeCoeff_sq_eq (x : ℝ) (n : ℕ) :
    (primeCoeff x n) ^ 2 = (Λ n ^ 2 / (n : ℝ)) * (montgomeryWeight x n) ^ 2 := by
  unfold primeCoeff
  rw [mul_pow, div_pow, Real.sq_sqrt (Nat.cast_nonneg n)]

lemma nat_mul_primeCoeff_sq_eq (x : ℝ) (n : ℕ) :
    (n : ℝ) * (primeCoeff x n) ^ 2 = Λ n ^ 2 * (montgomeryWeight x n) ^ 2 := by
  rw [primeCoeff_sq_eq]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    field_simp [hn0]

/-- Equivalence with `n^{-i t}` for every `n ≥ 1`. -/
lemma exp_neg_mul_log_eq_cpow {n : ℕ} (hn : 0 < n) (t : ℝ) :
    Complex.exp (-((t * Real.log n : ℝ) : ℂ) * Complex.I) =
      ((n : ℂ) ^ (-(t : ℂ) * Complex.I)) := by
  have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn.ne'),
    ← Complex.ofReal_natCast, ← Complex.ofReal_log hn0.le]
  congr 1; push_cast; ring

private lemma primeCoeff_le_bound {x : ℝ} (hx : 0 < x) (n : ℕ) :
    primeCoeff x n ≤ (8 * x) * ((n : ℝ) ^ ((11 : ℝ) / 8))⁻¹ := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [primeCoeff_zero]
  have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have h1 : Real.log ((n : ℝ) ^ ((1 : ℝ) / 8)) ≤ (n : ℝ) ^ ((1 : ℝ) / 8) := by
    have := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn0 ((1 : ℝ) / 8)); linarith
  rw [Real.log_rpow hn0] at h1
  have hlog : Λ n ≤ 8 * (n : ℝ) ^ ((1 : ℝ) / 8) :=
    ArithmeticFunction.vonMangoldt_le_log.trans (by linarith)
  have h32 : Real.sqrt n * (n : ℝ) = (n : ℝ) ^ ((3 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow]
    conv_lhs => rw [show (n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) = (n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ (1 : ℝ) by rw [Real.rpow_one]]
    rw [← Real.rpow_add hn0]; norm_num
  calc primeCoeff x n
      ≤ (8 * (n : ℝ) ^ ((1 : ℝ) / 8) / Real.sqrt n) * (x / (n : ℝ)) :=
        mul_le_mul (div_le_div_of_nonneg_right hlog (Real.sqrt_nonneg _)) (montgomeryWeight_le_div n)
          (montgomeryWeight_nonneg hx n) (by positivity)
    _ = (8 * x) * ((n : ℝ) ^ ((1 : ℝ) / 8) / (Real.sqrt n * (n : ℝ))) := by ring
    _ = (8 * x) * ((n : ℝ) ^ ((11 : ℝ) / 8))⁻¹ := by
        congr 1; rw [h32, ← Real.rpow_sub hn0, show (1 : ℝ) / 8 - 3 / 2 = -((11 : ℝ) / 8) by norm_num,
          Real.rpow_neg hn0.le]

/-- Summability of `primeCoeff x`: `a_n(x) ≤ 8 x n^{-11/8}` for all `n ≥ 1`. -/
lemma primeCoeff_summable {x : ℝ} (hx : 0 < x) : Summable (primeCoeff x) :=
  Summable.of_nonneg_of_le (primeCoeff_nonneg hx) (primeCoeff_le_bound hx)
    ((Real.summable_nat_rpow_inv.mpr (by norm_num)).mul_left _)

lemma S_summable {x : ℝ} (hx : 0 < x) (t : ℝ) :
    Summable (fun n : ℕ => (primeCoeff x n : ℂ) * Complex.exp (-((t * Real.log n : ℝ) : ℂ) * Complex.I)) := by
  refine Summable.of_norm ((primeCoeff_summable hx).congr fun n => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (primeCoeff_nonneg hx n),
    show -((t * Real.log n : ℝ) : ℂ) * Complex.I = ((-(t * Real.log n) : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one]

lemma continuous_S {x : ℝ} (hx : 0 < x) : Continuous (S x) := by
  refine continuous_tsum (fun n => ?_) (primeCoeff_summable hx) (fun n t => ?_)
  · exact continuous_const.mul (Complex.continuous_exp.comp
      (((Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)).neg).mul continuous_const))
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (primeCoeff_nonneg hx n),
      show -((t * Real.log n : ℝ) : ℂ) * Complex.I = ((-(t * Real.log n) : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one]

lemma norm_S_trunc_le {x : ℝ} (hx : 0 < x) (N : ℕ) (t : ℝ) :
    ‖S_trunc N x t‖ ≤ ∑' n : ℕ, primeCoeff x n := by
  calc ‖S_trunc N x t‖
      ≤ ∑ n ∈ Finset.range N,
          ‖(primeCoeff x n : ℂ) * Complex.exp (-((t * Real.log n : ℝ) : ℂ) * Complex.I)‖ :=
        norm_sum_le _ _
    _ = ∑ n ∈ Finset.range N, primeCoeff x n := by
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (primeCoeff_nonneg hx n),
          show -((t * Real.log n : ℝ) : ℂ) * Complex.I = ((-(t * Real.log n) : ℝ) : ℂ) * Complex.I by
            push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one]
    _ ≤ ∑' n : ℕ, primeCoeff x n :=
        (primeCoeff_summable hx).sum_le_tsum _ fun n _ => primeCoeff_nonneg hx n

/-- Continuity of `x ↦ ∫_T^{2T} ‖S x t‖² dt` on `(0, ∞)` (via uniform `tsum` bound on compact boxes). -/
lemma continuousOn_S_l2_integral (T : ℝ) :
    ContinuousOn (fun x : ℝ => ∫ t in T..(2 * T), ‖S x t‖ ^ 2) (Ioi (0 : ℝ)) := by
  -- Show `(x, t) ↦ S x t` is continuous on `Ioi 0 × ℝ`, hence `x ↦ ∫_T^{2T} ‖S x t‖² dt` is continuous.
  intro x₀ hx₀
  have hx₀pos : 0 < x₀ := mem_Ioi.mp hx₀
  have hnbhd : Ioo (x₀ / 2) (2 * x₀) ∈ 𝓝 x₀ := Ioo_mem_nhds (by linarith) (by linarith)
  have hS_cont : ContinuousOn (fun p : ℝ × ℝ => S p.1 p.2) (Ioo (x₀ / 2) (2 * x₀) ×ˢ univ) := by
    have hmaj : Summable (fun n : ℕ => (8 * (2 * x₀)) * ((n : ℝ) ^ ((11 : ℝ) / 8))⁻¹) :=
      (Real.summable_nat_rpow_inv.mpr (by norm_num)).mul_left _
    refine continuousOn_tsum (fun n => ?_) hmaj (fun n p hp => ?_)
    · have hw_c : ContinuousOn (fun p : ℝ × ℝ => montgomeryWeight p.1 n) (Ioo (x₀ / 2) (2 * x₀) ×ˢ univ) :=
        ((continuousOn_const (c := (n : ℝ))).div continuous_fst.continuousOn
          fun p hp => (by linarith [hp.1.1] : p.1 ≠ 0)).inf
          (continuous_fst.continuousOn.div_const (n : ℝ))
      have hc1 : ContinuousOn (fun p : ℝ × ℝ => (primeCoeff p.1 n : ℂ)) (Ioo (x₀ / 2) (2 * x₀) ×ˢ univ) :=
        Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul hw_c)
      have hc2 : ContinuousOn (fun p : ℝ × ℝ =>
          Complex.exp (-((p.2 * Real.log n : ℝ) : ℂ) * Complex.I)) (Ioo (x₀ / 2) (2 * x₀) ×ˢ univ) :=
        (Complex.continuous_exp.comp
          (((Complex.continuous_ofReal.comp (continuous_snd.mul continuous_const)).neg).mul continuous_const)).continuousOn
      exact hc1.mul hc2
    · have hp1 : 0 < p.1 := by linarith [hp.1.1]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (primeCoeff_nonneg hp1 n),
        show -((p.2 * Real.log n : ℝ) : ℂ) * Complex.I = ((-(p.2 * Real.log n) : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact (primeCoeff_le_bound hp1 n).trans (mul_le_mul_of_nonneg_right (by linarith [hp.1.2]) (by positivity))
  have hnorm_cont : ContinuousOn (fun p : ℝ × ℝ => ‖S p.1 p.2‖ ^ 2) (Ioo (x₀ / 2) (2 * x₀) ×ˢ univ) :=
    (hS_cont.norm).pow 2
  have hcontAt : ContinuousAt (fun x : ℝ => ∫ t in T..(2 * T), ‖S x t‖ ^ 2) x₀ := by
    have hcomp : IsCompact (uIcc T (2 * T)) := isCompact_uIcc
    have hsub : Ioo (x₀ / 2) (2 * x₀) ×ˢ uIcc T (2 * T) ⊆ Ioo (x₀ / 2) (2 * x₀) ×ˢ univ :=
      Set.prod_mono subset_rfl (subset_univ _)
    have hcont_box := hnorm_cont.mono hsub
    -- Bound on compact box `[3x₀/4, 3x₀/2] × uIcc T (2T)` and apply dominated convergence
    have hK_sub : Icc (3 * x₀ / 4) (3 * x₀ / 2) ×ˢ uIcc T (2 * T) ⊆ Ioo (x₀ / 2) (2 * x₀) ×ˢ uIcc T (2 * T) :=
      Set.prod_mono (fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩) subset_rfl
    obtain ⟨B, hB⟩ := (isCompact_Icc.prod hcomp).exists_bound_of_continuousOn (hcont_box.mono hK_sub)
    refine intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ => max B 0) ?_ ?_
      intervalIntegrable_const ?_
    · filter_upwards [Ioo_mem_nhds (by linarith : 3 * x₀ / 4 < x₀) (by linarith : x₀ < 3 * x₀ / 2)] with x hx
      exact ((continuous_S (by linarith [hx.1])).norm.pow 2).aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhds (by linarith : 3 * x₀ / 4 < x₀) (by linarith : x₀ < 3 * x₀ / 2)] with x hx
      refine Eventually.of_forall fun t ht => ?_
      have ht' : t ∈ uIcc T (2 * T) := Set.uIoc_subset_uIcc ht
      exact (hB (x, t) ⟨⟨hx.1.le, hx.2.le⟩, ht'⟩).trans (le_max_left _ _)
    · refine Eventually.of_forall fun t ht => ?_
      have ht' : t ∈ uIcc T (2 * T) := Set.uIoc_subset_uIcc ht
      have hopen : IsOpen (Ioo (x₀ / 2) (2 * x₀) ×ˢ (univ : Set ℝ)) := isOpen_Ioo.prod isOpen_univ
      have hc := hnorm_cont.continuousAt (x := (x₀, t))
        (hopen.mem_nhds ⟨⟨by linarith, by linarith⟩, mem_univ t⟩)
      exact ContinuousAt.comp (f := fun x : ℝ => (x, t)) (g := fun p : ℝ × ℝ => ‖S p.1 p.2‖ ^ 2)
        hc (continuousAt_id.prodMk continuousAt_const)
  exact hcontAt.continuousWithinAt

/-! ## 2. Exact Montgomery–Vaughan Off-Diagonal Bound via `Zeta23.MV.mvDiag_thirteen` -/

/-- Frequency separation for `freq k = log(k + 1)`: `1 / (k + 2) ≤ |log(k + 1) - log(j + 1)|` (`j ≠ k`). -/
private lemma log_nat_succ_sep {N : ℕ} (k j : Fin N) (hkj : k ≠ j) :
    (1 : ℝ) / ((k.1 + 2 : ℕ) : ℝ) ≤ |Real.log ((k.1 + 1 : ℕ) : ℝ) - Real.log ((j.1 + 1 : ℕ) : ℝ)| := by
  have hk0 : (0 : ℝ) < ((k.1 + 1 : ℕ) : ℝ) := by positivity
  have hj0 : (0 : ℝ) < ((j.1 + 1 : ℕ) : ℝ) := by positivity
  have hne : k.1 ≠ j.1 := fun h => hkj (Fin.ext h)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hge : ((k.1 + 2 : ℕ) : ℝ) ≤ ((j.1 + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : k.1 + 2 ≤ j.1 + 1)
    have hlog : Real.log (((k.1 + 2 : ℕ) : ℝ) / ((k.1 + 1 : ℕ) : ℝ)) ≤
        Real.log ((j.1 + 1 : ℕ) : ℝ) - Real.log ((k.1 + 1 : ℕ) : ℝ) := by
      rw [Real.log_div (by positivity) hk0.ne']
      exact sub_le_sub_right (Real.log_le_log (by positivity) hge) _
    have hlow : (1 : ℝ) / ((k.1 + 2 : ℕ) : ℝ) ≤
        Real.log (((k.1 + 2 : ℕ) : ℝ) / ((k.1 + 1 : ℕ) : ℝ)) := by
      have h1 := Real.one_sub_inv_le_log_of_pos (div_pos (by positivity : (0 : ℝ) < ((k.1 + 2 : ℕ) : ℝ)) hk0)
      rw [inv_div] at h1
      have heq : (1 : ℝ) - ((k.1 + 1 : ℕ) : ℝ) / ((k.1 + 2 : ℕ) : ℝ) = (1 : ℝ) / ((k.1 + 2 : ℕ) : ℝ) := by
        have h2 : ((k.1 + 2 : ℕ) : ℝ) ≠ 0 := by positivity
        push_cast; field_simp [h2]; ring
      linarith
    have hpos2 : (0 : ℝ) < 1 / ((k.1 + 2 : ℕ) : ℝ) := by positivity
    rw [abs_sub_comm, abs_of_nonneg (by linarith [hlow, hlog, hpos2] : 0 ≤ Real.log ((j.1 + 1 : ℕ) : ℝ) - Real.log ((k.1 + 1 : ℕ) : ℝ))]
    linarith
  · have hle : ((j.1 + 1 : ℕ) : ℝ) ≤ ((k.1 : ℕ) : ℝ) := by exact_mod_cast (by omega : j.1 + 1 ≤ k.1)
    have hk_pos : (0 : ℝ) < (k.1 : ℝ) := by exact_mod_cast (by omega : 0 < k.1)
    have hlog : Real.log (((k.1 + 1 : ℕ) : ℝ) / (k.1 : ℝ)) ≤
        Real.log ((k.1 + 1 : ℕ) : ℝ) - Real.log ((j.1 + 1 : ℕ) : ℝ) := by
      rw [Real.log_div hk0.ne' hk_pos.ne']
      exact sub_le_sub_left (Real.log_le_log hj0 hle) _
    have hlow : (1 : ℝ) / ((k.1 + 2 : ℕ) : ℝ) ≤ Real.log (((k.1 + 1 : ℕ) : ℝ) / (k.1 : ℝ)) := by
      have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hk0 hk_pos)
      rw [inv_div] at h1
      have heq : (1 : ℝ) - (k.1 : ℝ) / ((k.1 + 1 : ℕ) : ℝ) = (1 : ℝ) / ((k.1 + 1 : ℕ) : ℝ) := by
        push_cast; field_simp [hk0.ne']; ring
      have hmon : (1 : ℝ) / ((k.1 + 2 : ℕ) : ℝ) ≤ (1 : ℝ) / ((k.1 + 1 : ℕ) : ℝ) :=
        div_le_div_of_nonneg_left zero_le_one hk0 (by exact_mod_cast (by omega : k.1 + 1 ≤ k.1 + 2))
      linarith
    have hpos2 : (0 : ℝ) < 1 / ((k.1 + 2 : ℕ) : ℝ) := by positivity
    rw [abs_of_nonneg (by linarith [hlow, hlog, hpos2])]
    linarith

private lemma integral_exp_neg_mul_I {ω : ℝ} (hω : ω ≠ 0) (T : ℝ) :
    ∫ t in T..(2 * T), Complex.exp (-((t * ω : ℝ) : ℂ) * Complex.I) =
      Complex.I * (Complex.exp (-((2 * T * ω : ℝ) : ℂ) * Complex.I) -
        Complex.exp (-((T * ω : ℝ) : ℂ) * Complex.I)) / (ω : ℂ) := by
  let c : ℂ := -((ω : ℂ) * Complex.I)
  have hc : c ≠ 0 := neg_ne_zero.mpr (mul_ne_zero (Complex.ofReal_ne_zero.mpr hω) Complex.I_ne_zero)
  have hprim : ∀ t ∈ uIcc T (2 * T),
      HasDerivAt (fun u : ℝ => Complex.exp (c * (u : ℂ)) / c) (Complex.exp (c * (t : ℂ))) t := by
    intro t _
    have h1 : HasDerivAt (fun u : ℝ => c * (u : ℂ)) c t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul c
    convert (h1.cexp).div_const c using 1; field_simp [hc]
  have heq : (fun t : ℝ => Complex.exp (-((t * ω : ℝ) : ℂ) * Complex.I)) =
      fun t : ℝ => Complex.exp (c * (t : ℂ)) := by
    ext t; congr 1; dsimp only [c]; push_cast; ring
  rw [heq, intervalIntegral.integral_eq_sub_of_hasDerivAt hprim
    ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable T (2 * T))]
  have h2T : c * ((2 * T : ℝ) : ℂ) = -((2 * T * ω : ℝ) : ℂ) * Complex.I := by dsimp only [c]; push_cast; ring
  have hT : c * (T : ℂ) = -((T * ω : ℝ) : ℂ) * Complex.I := by dsimp only [c]; push_cast; ring
  rw [h2T, hT]
  dsimp only [c]
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have hωc : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
  set E : ℂ := Complex.exp (-((2 * T * ω : ℝ) : ℂ) * Complex.I) -
    Complex.exp (-((T * ω : ℝ) : ℂ) * Complex.I)
  rw [show Complex.exp (-((2 * T * ω : ℝ) : ℂ) * Complex.I) / -((ω : ℂ) * Complex.I) -
      Complex.exp (-((T * ω : ℝ) : ℂ) * Complex.I) / -((ω : ℂ) * Complex.I) =
      E / -((ω : ℂ) * Complex.I) by rw [sub_div]]
  field_simp [hωc, Complex.I_ne_zero]
  linear_combination -E * hI

/-- Finite-truncation Montgomery–Vaughan off-diagonal bound using `Zeta23.MV.mvDiag_thirteen`. -/
lemma mv_offdiag_trunc {x : ℝ} (_hx : 0 < x) (T : ℝ) (N : ℕ) :
    |(∫ t in T..(2 * T), ‖S_trunc (N + 1) x t‖ ^ 2) -
        T * ∑ n ∈ Finset.range (N + 1), (primeCoeff x n) ^ 2| ≤
      26 * ∑ n ∈ Finset.range (N + 1), ((n : ℝ) + 1) * (primeCoeff x n) ^ 2 := by
  -- Shift `range (N + 1)` to `Fin N` via `k ↦ k.1 + 1` since `primeCoeff x 0 = 0`
  let a : Fin N → ℝ := fun k => primeCoeff x (k.1 + 1)
  let freq : Fin N → ℝ := fun k => Real.log ((k.1 + 1 : ℕ) : ℝ)
  let δ : Fin N → ℝ := fun k => 1 / ((k.1 + 2 : ℕ) : ℝ)
  have hS_eq : ∀ t : ℝ, S_trunc (N + 1) x t =
      ∑ k : Fin N, (a k : ℂ) * Complex.exp (-((t * freq k : ℝ) : ℂ) * Complex.I) := by
    intro t
    unfold S_trunc
    rw [Finset.sum_range_succ', primeCoeff_zero, Complex.ofReal_zero, zero_mul, add_zero,
      ← Fin.sum_univ_eq_sum_range]
  have hdiag_eq : ∑ n ∈ Finset.range (N + 1), (primeCoeff x n) ^ 2 = ∑ k : Fin N, (a k) ^ 2 := by
    rw [Finset.sum_range_succ', primeCoeff_zero, zero_pow two_ne_zero, add_zero,
      ← Fin.sum_univ_eq_sum_range]
  have hwt_eq : ∑ n ∈ Finset.range (N + 1), ((n : ℝ) + 1) * (primeCoeff x n) ^ 2 =
      ∑ k : Fin N, ((k.1 + 2 : ℕ) : ℝ) * (a k) ^ 2 := by
    rw [Finset.sum_range_succ', primeCoeff_zero, zero_pow two_ne_zero, mul_zero, add_zero,
      ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ => ?_; push_cast; ring
  -- Expand `‖S_trunc‖² = Re ∑_k ∑_j a_k a_j exp(-i t (freq k - freq j))`
  have hexp : ∀ t : ℝ, ((‖S_trunc (N + 1) x t‖ ^ 2 : ℝ) : ℂ) =
      ∑ k : Fin N, ∑ j : Fin N, ((a k * a j : ℝ) : ℂ) *
        Complex.exp (-((t * (freq k - freq j) : ℝ) : ℂ) * Complex.I) := by
    intro t
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, hS_eq t, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I, mul_neg, neg_mul, neg_neg]
    have hmul : (a k : ℂ) * Complex.exp (-(((t * freq k : ℝ) : ℂ) * Complex.I)) *
        ((a j : ℂ) * Complex.exp (((t * freq j : ℝ) : ℂ) * Complex.I)) =
        ((a k * a j : ℝ) : ℂ) *
          (Complex.exp (-(((t * freq k : ℝ) : ℂ) * Complex.I)) *
            Complex.exp (((t * freq j : ℝ) : ℂ) * Complex.I)) := by push_cast; ring
    rw [hmul, ← Complex.exp_add]; congr 2; push_cast; ring
  have hint_c : (((∫ t in T..(2 * T), ‖S_trunc (N + 1) x t‖ ^ 2 : ℝ) : ℂ)) =
      ∑ k : Fin N, ∑ j : Fin N, ((a k * a j : ℝ) : ℂ) *
        ∫ t in T..(2 * T), Complex.exp (-((t * (freq k - freq j) : ℝ) : ℂ) * Complex.I) := by
    have hsum_int : ∀ {ι : Type} (s : Finset ι) (f : ι → ℝ → ℂ),
        (∀ i ∈ s, IntervalIntegrable (f i) volume T (2 * T)) →
        IntervalIntegrable (fun t => ∑ i ∈ s, f i t) volume T (2 * T) ∧
          ∫ t in T..(2 * T), ∑ i ∈ s, f i t = ∑ i ∈ s, ∫ t in T..(2 * T), f i t := by
      intro ι s f hf
      induction s using Finset.cons_induction with
      | empty => exact ⟨intervalIntegrable_const, by simp⟩
      | cons b s hb ih =>
        obtain ⟨hs_int, hs_eq⟩ := ih fun i hi => hf i (Finset.mem_cons_of_mem hi)
        simp_rw [Finset.sum_cons]
        exact ⟨(hf b (Finset.mem_cons_self b s)).add hs_int,
          by rw [intervalIntegral.integral_add (hf b (Finset.mem_cons_self b s)) hs_int, hs_eq]⟩
    have hterm : ∀ k j : Fin N, IntervalIntegrable (fun t : ℝ => ((a k * a j : ℝ) : ℂ) *
        Complex.exp (-((t * (freq k - freq j) : ℝ) : ℂ) * Complex.I)) volume T (2 * T) := fun k j =>
      (continuous_const.mul (Complex.continuous_exp.comp
        (((Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)).neg).mul continuous_const))).intervalIntegrable T (2 * T)
    rw [← intervalIntegral.integral_ofReal]; simp_rw [hexp]
    refine (hsum_int (ι := Fin N) Finset.univ (fun k t => ∑ j : Fin N, ((a k * a j : ℝ) : ℂ) *
        Complex.exp (-((t * (freq k - freq j) : ℝ) : ℂ) * Complex.I))
      (fun k _ => (hsum_int (ι := Fin N) Finset.univ _ (fun j _ => hterm k j)).1)).2.trans ?_
    refine Finset.sum_congr rfl fun k _ => (hsum_int (ι := Fin N) Finset.univ _ (fun j _ => hterm k j)).2.trans ?_
    exact Finset.sum_congr rfl fun j _ => intervalIntegral.integral_const_mul _ _
  -- Split diagonal (`k = j`) and off-diagonal (`k ≠ j`)
  let x2T : Fin N → ℂ := fun k => (a k : ℂ) * Complex.exp (-((2 * T * freq k : ℝ) : ℂ) * Complex.I)
  let xT : Fin N → ℂ := fun k => (a k : ℂ) * Complex.exp (-((T * freq k : ℝ) : ℂ) * Complex.I)
  have hfreq_inj : Function.Injective freq := by
    intro k j h
    have h1 := Real.log_injOn_pos (by positivity : (0 : ℝ) < ((k.1 + 1 : ℕ) : ℝ))
      (by positivity : (0 : ℝ) < ((j.1 + 1 : ℕ) : ℝ)) h
    exact Fin.ext (by exact_mod_cast Nat.succ_injective (by exact_mod_cast h1))
  have hdiff_eq : (((∫ t in T..(2 * T), ‖S_trunc (N + 1) x t‖ ^ 2) -
        T * ∑ n ∈ Finset.range (N + 1), (primeCoeff x n) ^ 2 : ℝ) : ℂ) =
      Complex.I * (∑ k : Fin N, ∑ j : Fin N,
        if k = j then (0 : ℂ) else x2T k * conj (x2T j) / ((freq k - freq j : ℝ) : ℂ)) -
      Complex.I * (∑ k : Fin N, ∑ j : Fin N,
        if k = j then (0 : ℂ) else xT k * conj (xT j) / ((freq k - freq j : ℝ) : ℂ)) := by
    rw [Complex.ofReal_sub, hint_c, hdiag_eq, Complex.ofReal_mul, Complex.ofReal_sum]
    conv_lhs => rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    conv_rhs => rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    have hdiag_term : (T : ℂ) * ((a k ^ 2 : ℝ) : ℂ) =
        ∑ j : Fin N, if k = j then ((a k * a j : ℝ) : ℂ) *
          ∫ t in T..(2 * T), Complex.exp (-((t * (freq k - freq j) : ℝ) : ℂ) * Complex.I) else 0 := by
      rw [Finset.sum_ite_eq Finset.univ k]
      simp only [Finset.mem_univ, ↓reduceIte, sub_self, mul_zero, Complex.ofReal_zero, neg_zero,
        zero_mul, Complex.exp_zero, intervalIntegral.integral_const, Complex.real_smul, mul_one]
      push_cast; ring
    rw [hdiag_term, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hkj : k = j
    · subst hkj; simp
    · simp only [hkj, ↓reduceIte, sub_zero]
      have hω : freq k - freq j ≠ 0 := sub_ne_zero.mpr (fun h => hkj (hfreq_inj h))
      rw [integral_exp_neg_mul_I hω T]
      dsimp only [x2T, xT]
      simp only [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_neg, Complex.conj_I,
        mul_neg, neg_mul, neg_neg]
      have he1 : Complex.exp (-(((2 * T * (freq k - freq j) : ℝ) : ℂ) * Complex.I)) =
          Complex.exp (-(((2 * T * freq k : ℝ) : ℂ) * Complex.I)) *
            Complex.exp (((2 * T * freq j : ℝ) : ℂ) * Complex.I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      have he2 : Complex.exp (-(((T * (freq k - freq j) : ℝ) : ℂ) * Complex.I)) =
          Complex.exp (-(((T * freq k : ℝ) : ℂ) * Complex.I)) *
            Complex.exp (((T * freq j : ℝ) : ℂ) * Complex.I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [he1, he2]; push_cast; ring
  -- Apply `Zeta23.MV.mvDiag_thirteen` to `x2T` and `xT`
  have hδ_pos : ∀ k : Fin N, 0 < δ k := fun k => by dsimp only [δ]; positivity
  have hsep : ∀ k j : Fin N, k ≠ j → δ k ≤ |freq k - freq j| := fun k j hkj => log_nat_succ_sep k j hkj
  have hmv2T := Zeta23.MV.mvDiag_thirteen (Fin N) freq δ x2T hfreq_inj hδ_pos hsep
  have hmvT := Zeta23.MV.mvDiag_thirteen (Fin N) freq δ xT hfreq_inj hδ_pos hsep
  have hN2_eq : ∀ (y : Fin N → ℂ), (∀ k, ‖y k‖ = |a k|) →
      ∑ k : Fin N, ‖y k‖ ^ 2 / δ k = ∑ k : Fin N, ((k.1 + 2 : ℕ) : ℝ) * (a k) ^ 2 := by
    intro y hy
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hy k, sq_abs]; dsimp only [δ]; field_simp
  have hN2_2T := hN2_eq x2T fun k => by
    dsimp only [x2T]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      show -((2 * T * freq k : ℝ) : ℂ) * Complex.I = ((-(2 * T * freq k) : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hN2_T := hN2_eq xT fun k => by
    dsimp only [xT]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      show -((T * freq k : ℝ) : ℂ) * Complex.I = ((-(T * freq k) : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one]
  rw [hN2_2T] at hmv2T
  rw [hN2_T] at hmvT
  have habs : |(∫ t in T..(2 * T), ‖S_trunc (N + 1) x t‖ ^ 2) -
        T * ∑ n ∈ Finset.range (N + 1), (primeCoeff x n) ^ 2| =
      ‖(((∫ t in T..(2 * T), ‖S_trunc (N + 1) x t‖ ^ 2) -
        T * ∑ n ∈ Finset.range (N + 1), (primeCoeff x n) ^ 2 : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  rw [habs, hdiff_eq, hwt_eq]
  calc ‖Complex.I * _ - Complex.I * _‖
      ≤ ‖Complex.I * (∑ k : Fin N, ∑ j : Fin N,
          if k = j then (0 : ℂ) else x2T k * conj (x2T j) / ((freq k - freq j : ℝ) : ℂ))‖ +
        ‖Complex.I * (∑ k : Fin N, ∑ j : Fin N,
          if k = j then (0 : ℂ) else xT k * conj (xT j) / ((freq k - freq j : ℝ) : ℂ))‖ :=
        norm_sub_le _ _
    _ = ‖∑ k : Fin N, ∑ j : Fin N,
          if k = j then (0 : ℂ) else x2T k * conj (x2T j) / ((freq k - freq j : ℝ) : ℂ)‖ +
        ‖∑ k : Fin N, ∑ j : Fin N,
          if k = j then (0 : ℂ) else xT k * conj (xT j) / ((freq k - freq j : ℝ) : ℂ)‖ := by
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul, one_mul]
    _ ≤ 13 * (∑ k : Fin N, ((k.1 + 2 : ℕ) : ℝ) * (a k) ^ 2) +
        13 * (∑ k : Fin N, ((k.1 + 2 : ℕ) : ℝ) * (a k) ^ 2) := add_le_add hmv2T hmvT
    _ = 26 * ∑ k : Fin N, ((k.1 + 2 : ℕ) : ℝ) * (a k) ^ 2 := by ring

/-- **Unconditional Pointwise Montgomery–Vaughan Off-Diagonal Bound (`mv_offdiag_pointwise`):**
For all `x > 0` and `T : ℝ`, `|(∫_T^{2T} ‖S(x, t)‖² dt) - T * D(x)| ≤ 26 * (Q(x) + D(x))`. -/
theorem mv_offdiag_pointwise {x : ℝ} (hx : 0 < x) (T : ℝ) :
    |(∫ t in T..(2 * T), ‖S x t‖ ^ 2) - T * D x| ≤ 26 * (Q x + D x) := by
  set M : ℝ := ∑' n : ℕ, primeCoeff x n
  have hM_nn : 0 ≤ M := tsum_nonneg (primeCoeff_nonneg hx)
  -- 1. `∫_T^{2T} ‖S_trunc (N+1) x t‖² → ∫_T^{2T} ‖S x t‖²`
  have hlim_int : Tendsto (fun N : ℕ => ∫ t in T..(2 * T), ‖S_trunc (N + 1) x t‖ ^ 2)
      atTop (𝓝 (∫ t in T..(2 * T), ‖S x t‖ ^ 2)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => M ^ 2) ?_ ?_
      intervalIntegrable_const ?_
    · refine Eventually.of_forall fun N => ?_
      have hc : Continuous (fun t : ℝ => S_trunc (N + 1) x t) := by
        unfold S_trunc
        refine Finset.induction_on (Finset.range (N + 1)) continuous_const fun a s _ ih => ?_
        simp_rw [Finset.sum_insert ‹a ∉ s›]
        exact (continuous_const.mul (Complex.continuous_exp.comp
          (((Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)).neg).mul continuous_const))).add ih
      exact (hc.norm.pow 2).aestronglyMeasurable
    · refine Eventually.of_forall fun N => Eventually.of_forall fun t _ => ?_
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_S_trunc_le hx (N + 1) t) 2
    · refine Eventually.of_forall fun t _ => ?_
      have hs := (S_summable hx t).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
      exact (hs.norm).pow 2
  -- 2. Partial sums converge to `D x` and `Q x + D x`
  have hlim_D : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range (N + 1), (primeCoeff x n) ^ 2)
      atTop (𝓝 (D x)) := by
    have heq : (fun n : ℕ => (primeCoeff x n) ^ 2) =
        fun n => (Λ n ^ 2 / (n : ℝ)) * (montgomeryWeight x n) ^ 2 := funext (primeCoeff_sq_eq x)
    rw [heq]
    exact (D_summable hx).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hlim_QD : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range (N + 1), ((n : ℝ) + 1) * (primeCoeff x n) ^ 2)
      atTop (𝓝 (Q x + D x)) := by
    have heq : (fun n : ℕ => ((n : ℝ) + 1) * (primeCoeff x n) ^ 2) =
        fun n => Λ n ^ 2 * (montgomeryWeight x n) ^ 2 +
          (Λ n ^ 2 / (n : ℝ)) * (montgomeryWeight x n) ^ 2 := by
      ext n
      rw [add_mul, one_mul, nat_mul_primeCoeff_sq_eq, primeCoeff_sq_eq]
    rw [heq]
    have hsum : HasSum (fun n : ℕ => Λ n ^ 2 * (montgomeryWeight x n) ^ 2 +
        (Λ n ^ 2 / (n : ℝ)) * (montgomeryWeight x n) ^ 2) (Q x + D x) :=
      (Q_summable hx).hasSum.add (D_summable hx).hasSum
    exact hsum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  exact le_of_tendsto_of_tendsto ((hlim_int.sub (hlim_D.const_mul T)).abs) (hlim_QD.const_mul 26)
    (Eventually.of_forall fun N => mv_offdiag_trunc hx T N)

/-! ## 3. `L¹([0, 1])` Off-Diagonal Bound `(104 / (3 π)) / log X + O((log X)⁻²)` -/

/-- **Main Off-Diagonal `L¹([0, 1])` Theorem (`mv_offdiag_l1_bound`):**
Under `RiemannHypothesis`, at `X = T / π` (`T ≥ 2 π`),
`∫₀¹ |(1 / (T log X)) ∫_T^{2T} ‖S(X^α, t)‖² dt - D(X^α) / log X| dα`
`≤ (104 / (3 π)) / log X + C / (log X)²`. -/
theorem mv_offdiag_l1_bound (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 * Real.pi ≤ T →
      (∫ α in (0 : ℝ)..1,
        |(1 / (T * Real.log (T / Real.pi))) * (∫ t in T..(2 * T), ‖S ((T / Real.pi) ^ α) t‖ ^ 2) -
          D ((T / Real.pi) ^ α) / Real.log (T / Real.pi)|) ≤
        (104 / (3 * Real.pi)) / Real.log (T / Real.pi) + C / (Real.log (T / Real.pi)) ^ 2 := by
  obtain ⟨C_Q, hCQ, hQ⟩ := Q_eq_main_add_error hRH
  obtain ⟨C_D, hCD, hD⟩ := D_eq_log_add_error hRH
  -- Combined bound: for all `x ≥ 1`, `Q x + D x ≤ (4 / 3) x log x + K₁ x`
  set K₁ : ℝ := 8 / 9 + C_Q + C_D + 1
  have hQD_le : ∀ x : ℝ, 1 ≤ x → Q x + D x ≤ (4 / 3 : ℝ) * x * Real.log x + K₁ * x := by
    intro x hx
    have hq := (abs_le.mp (hQ x hx)).2
    have hd := (abs_le.mp (hD x hx)).2
    have hx34 : x ^ ((3 / 4 : ℝ)) ≤ x := by
      calc x ^ ((3 / 4 : ℝ)) ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
        _ = x := Real.rpow_one x
    have hxneg : x ^ (-(1 / 4 : ℝ)) ≤ x := by
      calc x ^ (-(1 / 4 : ℝ)) ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
        _ = x := Real.rpow_one x
    have hlogx : Real.log x ≤ x := by linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < x)]
    dsimp only [K₁]; nlinarith
  refine ⟨26 * K₁ / Real.pi + 1, by positivity, fun T hT => ?_⟩
  set X : ℝ := T / Real.pi with hXdef
  have hX2 : 2 ≤ X := by
    rw [hXdef, le_div_iff₀ Real.pi_pos]; linarith
  have hX0 : 0 < X := by linarith
  have hT0 : 0 < T := by linarith [Real.pi_pos]
  have hlX : 0 < Real.log X := Real.log_pos (by linarith)
  have hT_eq : T = Real.pi * X := by rw [hXdef]; field_simp [Real.pi_pos.ne']
  -- Integrability of LHS integrand
  have hcont_f : ContinuousOn (fun α : ℝ =>
      |(1 / (T * Real.log X)) * (∫ t in T..(2 * T), ‖S (X ^ α) t‖ ^ 2) - D (X ^ α) / Real.log X|)
      (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    have hpow : ContinuousOn (fun α : ℝ => X ^ α) (Icc 0 1) :=
      (continuous_const.rpow continuous_id (fun _ => Or.inl hX0.ne')).continuousOn
    have hmaps : MapsTo (fun α : ℝ => X ^ α) (Icc 0 1) (Ioi 0) :=
      fun α _ => Real.rpow_pos_of_pos hX0 α
    exact ((continuousOn_const.mul ((continuousOn_S_l2_integral T).comp hpow hmaps)).sub
      ((continuousOn_D.comp hpow hmaps).div_const (Real.log X))).abs
  have hcont_g : ContinuousOn (fun α : ℝ =>
      (104 / (3 * Real.pi) + 26 * K₁ / (Real.pi * Real.log X)) * Real.exp (Real.log X * (α - 1)))
      (uIcc 0 1) :=
    (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_id.sub continuous_const)))).continuousOn
  have hmono : (∫ α in (0 : ℝ)..1,
      |(1 / (T * Real.log X)) * (∫ t in T..(2 * T), ‖S (X ^ α) t‖ ^ 2) - D (X ^ α) / Real.log X|) ≤
      ∫ α in (0 : ℝ)..1,
        (104 / (3 * Real.pi) + 26 * K₁ / (Real.pi * Real.log X)) *
          Real.exp (Real.log X * (α - 1)) := by
    refine intervalIntegral.integral_mono_on zero_le_one
      hcont_f.intervalIntegrable hcont_g.intervalIntegrable fun α hα => ?_
    have hx1 : 1 ≤ X ^ α := Real.one_le_rpow (by linarith) hα.1
    have hx0 : 0 < X ^ α := by linarith
    have hrew : (1 / (T * Real.log X)) * (∫ t in T..(2 * T), ‖S (X ^ α) t‖ ^ 2) - D (X ^ α) / Real.log X =
        ((∫ t in T..(2 * T), ‖S (X ^ α) t‖ ^ 2) - T * D (X ^ α)) / (T * Real.log X) := by
      field_simp [hT0.ne', hlX.ne']
    rw [hrew, abs_div, abs_of_pos (mul_pos hT0 hlX)]
    have hmv := mv_offdiag_pointwise hx0 T
    have hqd := hQD_le (X ^ α) hx1
    rw [Real.log_rpow hX0 α] at hqd
    have hα1 : α * Real.log X ≤ Real.log X := by nlinarith [hα.2]
    have hnum : 26 * (Q (X ^ α) + D (X ^ α)) ≤
        (104 / 3 * Real.log X + 26 * K₁) * X ^ α := by nlinarith
    have hexp_eq : X ^ α / X = Real.exp (Real.log X * (α - 1)) := by
      rw [Real.rpow_def_of_pos hX0, div_eq_mul_inv,
        show X⁻¹ = Real.exp (-Real.log X) by rw [Real.exp_neg, Real.exp_log hX0], ← Real.exp_add]
      congr 1; ring
    calc |(∫ t in T..(2 * T), ‖S (X ^ α) t‖ ^ 2) - T * D (X ^ α)| / (T * Real.log X)
        ≤ (26 * (Q (X ^ α) + D (X ^ α))) / (T * Real.log X) :=
          div_le_div_of_nonneg_right hmv (mul_pos hT0 hlX).le
      _ ≤ ((104 / 3 * Real.log X + 26 * K₁) * X ^ α) / (Real.pi * X * Real.log X) := by
          rw [← hT_eq]; exact div_le_div_of_nonneg_right hnum (mul_pos hT0 hlX).le
      _ = (104 / (3 * Real.pi) + 26 * K₁ / (Real.pi * Real.log X)) * (X ^ α / X) := by
          field_simp [Real.pi_pos.ne', hX0.ne', hlX.ne']
      _ = (104 / (3 * Real.pi) + 26 * K₁ / (Real.pi * Real.log X)) *
            Real.exp (Real.log X * (α - 1)) := by rw [hexp_eq]
  -- Evaluate `∫₀¹ exp(log X * (α - 1)) dα = (1 - X⁻¹) / log X ≤ 1 / log X`
  have heval : (∫ α in (0 : ℝ)..1, Real.exp (Real.log X * (α - 1))) ≤ 1 / Real.log X := by
    have hprim : ∀ α ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun u : ℝ => Real.exp (Real.log X * (u - 1)) / Real.log X)
          (Real.exp (Real.log X * (α - 1))) α := by
      intro α _
      have h1 : HasDerivAt (fun u : ℝ => Real.log X * (u - 1)) (Real.log X) α := by
        simpa using ((hasDerivAt_id α).sub_const 1).const_mul (Real.log X)
      convert (h1.exp).div_const (Real.log X) using 1; field_simp [hlX.ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim
      ((Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))).intervalIntegrable 0 1)]
    simp only [sub_self, mul_zero, Real.exp_zero, zero_sub]
    have hpos : 0 ≤ Real.exp (Real.log X * -1) / Real.log X := by positivity
    linarith
  rw [intervalIntegral.integral_const_mul] at hmono
  calc (∫ α in (0 : ℝ)..1,
        |(1 / (T * Real.log X)) * (∫ t in T..(2 * T), ‖S (X ^ α) t‖ ^ 2) - D (X ^ α) / Real.log X|)
      ≤ (104 / (3 * Real.pi) + 26 * K₁ / (Real.pi * Real.log X)) *
          (∫ α in (0 : ℝ)..1, Real.exp (Real.log X * (α - 1))) := hmono
    _ ≤ (104 / (3 * Real.pi) + 26 * K₁ / (Real.pi * Real.log X)) * (1 / Real.log X) :=
        mul_le_mul_of_nonneg_left heval (by positivity)
    _ = (104 / (3 * Real.pi)) / Real.log X + (26 * K₁ / Real.pi) / (Real.log X) ^ 2 := by
        field_simp [Real.pi_pos.ne', hlX.ne']
    _ ≤ (104 / (3 * Real.pi)) / Real.log X + (26 * K₁ / Real.pi + 1) / (Real.log X) ^ 2 := by
        gcongr; linarith

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `mv_offdiag_pointwise` holds unconditionally at `x = 1, T = 0` and
`mv_offdiag_l1_bound` discharges the `(104 / (3 π)) / log X` off-diagonal budget under RH. -/
example :
    |(∫ t in (0 : ℝ)..(2 * 0), ‖S 1 t‖ ^ 2) - 0 * D 1| ≤ 26 * (Q 1 + D 1) ∧
    (RiemannHypothesis → ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 * Real.pi ≤ T →
      (∫ α in (0 : ℝ)..1,
        |(1 / (T * Real.log (T / Real.pi))) * (∫ t in T..(2 * T), ‖S ((T / Real.pi) ^ α) t‖ ^ 2) -
          D ((T / Real.pi) ^ α) / Real.log (T / Real.pi)|) ≤
        (104 / (3 * Real.pi)) / Real.log (T / Real.pi) + C / (Real.log (T / Real.pi)) ^ 2) :=
  ⟨mv_offdiag_pointwise one_pos 0, mv_offdiag_l1_bound⟩

end HardGapBarrier1.SubHorizonRS2
