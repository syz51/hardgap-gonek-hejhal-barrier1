/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
/-
Section (`standalone formalization`): Dyadic Pair-Correlation Explicit Formula (Part 3).
Pure-Mathlib Lean 4 (`v4.36.0`), zero `sorry`, zero custom axioms.

Proves the oscillatory integration-by-parts bounds on `[T, 2T]` for:
1. `norm_integral_log_mul_G_prime_le`: `‖∫_T^{2T} log(t / (2π)) * G_prime t dt‖ ≤ C * log T`.
2. `cross_term_pointwise_bound`: `|2 Re ∫_T^{2T} (-S x t) * conj(M x t) dt| ≤ C * log T`
   uniformly in `x ≥ 1` and `T ≥ 4π`.
-/
import HardGapBarrier1.SubHorizonRS2.T2B_DyadicExplicitPart2c
import HardGapBarrier1.SubHorizonRS2.T2B_MVOffDiag

set_option autoImplicit false

namespace HardGapBarrier1.SubHorizonRS2

open Complex MeasureTheory Filter Topology Set
open scoped Real ArithmeticFunction BigOperators

noncomputable section

/-! ## 1. Oscillatory Integration by Parts Helpers -/

private lemma intervalIntegrable_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun t => ∑ i ∈ s, f i t) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [intervalIntegrable_const]
  | insert a s ha ih =>
    have hsum : (fun t => ∑ i ∈ insert a s, f i t) = fun t => f a t + ∑ i ∈ s, f i t := by
      ext t; exact Finset.sum_insert ha
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Oscillatory exponential bound: `‖∫_T^{2T} e^{i ω t} dt‖ ≤ 2 / |ω|` for `ω ≠ 0`. -/
private lemma norm_integral_cexp_freq_le {ω T : ℝ} (hω : ω ≠ 0) :
    ‖∫ t in T..(2 * T), Complex.exp (Complex.I * ((t * ω : ℝ) : ℂ))‖ ≤ 2 / |ω| := by
  have hd : ∀ t ∈ uIcc T (2 * T), HasDerivAt
      (fun u : ℝ => (Complex.I * (ω : ℂ))⁻¹ * Complex.exp (Complex.I * ((u * ω : ℝ) : ℂ)))
      (Complex.exp (Complex.I * ((t * ω : ℝ) : ℂ))) t := by
    intro t _
    have harg : HasDerivAt (fun u : ℝ => Complex.I * ((u * ω : ℝ) : ℂ)) (Complex.I * (ω : ℂ)) t := by
      have h1 : HasDerivAt (fun u : ℝ => ((u * ω : ℝ) : ℂ)) (ω : ℂ) t := by
        simpa using ((hasDerivAt_id t).mul_const ω).ofReal_comp
      simpa using h1.const_mul Complex.I
    have h2 := harg.cexp.const_mul (Complex.I * (ω : ℂ))⁻¹
    convert h2 using 1; field_simp [Complex.I_ne_zero, Complex.ofReal_ne_zero.mpr hω]
  have hint : IntervalIntegrable (fun t : ℝ => Complex.exp (Complex.I * ((t * ω : ℝ) : ℂ))) volume T (2 * T) :=
    (Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)))).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint, ← mul_sub, norm_mul, norm_inv,
    norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, ← div_eq_inv_mul]
  refine div_le_div_of_nonneg_right ?_ (abs_nonneg ω)
  have hu : ∀ a : ℝ, ‖Complex.exp (Complex.I * ((a : ℝ) : ℂ))‖ = 1 := fun a => by
    rw [show Complex.I * ((a : ℝ) : ℂ) = ((a : ℝ) : ℂ) * Complex.I by ring, Complex.norm_exp_ofReal_mul_I]
  exact (norm_sub_le _ _).trans (by rw [hu, hu]; norm_num)

/-- Log-weighted oscillatory IBP: for `ω ≠ 0` and `4π ≤ T`,
`‖∫_T^{2T} log(t / (2π)) · e^{i ω t} dt‖ ≤ (4 * log T) / |ω|`. -/
private lemma norm_integral_log_mul_cexp_freq_le {ω T : ℝ} (hω : ω ≠ 0) (hT : 4 * Real.pi ≤ T) :
    ‖∫ t in T..(2 * T), ((Real.log (t / (2 * Real.pi)) : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((t * ω : ℝ) : ℂ))‖ ≤ (4 * Real.log T) / |ω| := by
  have hT0 : 0 < T := by linarith [Real.pi_pos]
  have hTle : T ≤ 2 * T := by linarith
  have hlogT1 : (1 : ℝ) ≤ Real.log T := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9, Real.pi_gt_three])
  let u : ℝ → ℂ := fun t => (Real.log (t / (2 * Real.pi)) : ℂ)
  let u' : ℝ → ℂ := fun t => ((t⁻¹ : ℝ) : ℂ)
  let v : ℝ → ℂ := fun t => (Complex.I * (ω : ℂ))⁻¹ * Complex.exp (Complex.I * ((t * ω : ℝ) : ℂ))
  let v' : ℝ → ℂ := fun t => Complex.exp (Complex.I * ((t * ω : ℝ) : ℂ))
  have hdu : ∀ t ∈ uIcc T (2 * T), HasDerivAt u (u' t) t := by
    intro t ht; rw [uIcc_of_le hTle] at ht
    have ht0 : 0 < t := by linarith [ht.1]
    have h1 : HasDerivAt (fun s : ℝ => Real.log (s / (2 * Real.pi))) t⁻¹ t := by
      have hdiv : HasDerivAt (fun s : ℝ => s / (2 * Real.pi)) (1 / (2 * Real.pi)) t :=
        (hasDerivAt_id t).div_const (2 * Real.pi)
      convert hdiv.log (div_ne_zero ht0.ne' (by positivity)) using 1
      field_simp [ht0.ne', Real.pi_ne_zero]
    exact h1.ofReal_comp
  have hdv : ∀ t ∈ uIcc T (2 * T), HasDerivAt v (v' t) t := by
    intro t _
    have harg : HasDerivAt (fun s : ℝ => Complex.I * ((s * ω : ℝ) : ℂ)) (Complex.I * (ω : ℂ)) t := by
      have h1 : HasDerivAt (fun s : ℝ => ((s * ω : ℝ) : ℂ)) (ω : ℂ) t := by
        simpa using ((hasDerivAt_id t).mul_const ω).ofReal_comp
      simpa using h1.const_mul Complex.I
    have h2 := harg.cexp.const_mul (Complex.I * (ω : ℂ))⁻¹
    convert h2 using 1; dsimp only [v']; field_simp [Complex.I_ne_zero, Complex.ofReal_ne_zero.mpr hω]
  have hint_u' : IntervalIntegrable u' volume T (2 * T) :=
    ((Complex.continuous_ofReal.comp_continuousOn (continuousOn_id.inv₀ fun t ht => by
      dsimp; linarith [ht.1])).intervalIntegrable_of_Icc hTle)
  have hint_v' : IntervalIntegrable v' volume T (2 * T) :=
    (Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)))).intervalIntegrable _ _
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hdu hdv hint_u' hint_v'
  change ‖∫ t in T..(2 * T), u t * v' t‖ ≤ (4 * Real.log T) / |ω|
  rw [hibp]
  have hv_norm : ∀ t : ℝ, ‖v t‖ = 1 / |ω| := fun t => by
    dsimp only [v]
    rw [norm_mul, norm_inv, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      show Complex.I * ((t * ω : ℝ) : ℂ) = ((t * ω : ℝ) : ℂ) * Complex.I by ring,
      Complex.norm_exp_ofReal_mul_I, mul_one, one_div]
  have hu_le : ∀ t : ℝ, T ≤ t → t ≤ 2 * T → ‖u t‖ ≤ Real.log T := fun t ht1 ht2 => by
    dsimp only [u]; rw [Complex.norm_real, Real.norm_eq_abs]
    have hlo : 1 ≤ t / (2 * Real.pi) := by rw [one_le_div (by positivity)]; linarith [Real.pi_pos]
    have hhi : t / (2 * Real.pi) ≤ T := by rw [div_le_iff₀ (by positivity)]; nlinarith [Real.pi_gt_three]
    rw [abs_of_nonneg (Real.log_nonneg hlo)]
    exact Real.log_le_log (by positivity) hhi
  have hbd1 : ‖u (2 * T) * v (2 * T) - u T * v T‖ ≤ (2 * Real.log T) / |ω| := by
    calc ‖u (2 * T) * v (2 * T) - u T * v T‖
        ≤ ‖u (2 * T) * v (2 * T)‖ + ‖u T * v T‖ := norm_sub_le _ _
      _ = ‖u (2 * T)‖ * (1 / |ω|) + ‖u T‖ * (1 / |ω|) := by
          rw [norm_mul (u (2 * T)) (v (2 * T)), norm_mul (u T) (v T), hv_norm, hv_norm]
      _ ≤ Real.log T * (1 / |ω|) + Real.log T * (1 / |ω|) :=
          add_le_add (mul_le_mul_of_nonneg_right (hu_le (2 * T) hTle le_rfl) (by positivity))
            (mul_le_mul_of_nonneg_right (hu_le T le_rfl hTle) (by positivity))
      _ = (2 * Real.log T) / |ω| := by ring
  have hbd2 : ‖∫ t in T..(2 * T), u' t * v t‖ ≤ Real.log 2 / |ω| := by
    calc ‖∫ t in T..(2 * T), u' t * v t‖
        ≤ ∫ t in T..(2 * T), ‖u' t * v t‖ := intervalIntegral.norm_integral_le_integral_norm hTle
      _ = ∫ t in T..(2 * T), (1 / |ω|) * t⁻¹ := by
          refine intervalIntegral.integral_congr fun t ht => ?_
          rw [uIcc_of_le hTle] at ht
          dsimp only [u']; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr (by linarith [ht.1])), hv_norm]; ring
      _ = (1 / |ω|) * ∫ t in T..(2 * T), t⁻¹ := intervalIntegral.integral_const_mul _ _
      _ = (1 / |ω|) * Real.log (2 * T / T) := by
          rw [integral_inv_of_pos hT0 (by linarith)]
      _ = Real.log 2 / |ω| := by rw [mul_div_cancel_right₀ _ hT0.ne']; ring
  have hlog2 : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) (by linarith [Real.pi_gt_three])
  calc ‖u (2 * T) * v (2 * T) - u T * v T - ∫ t in T..(2 * T), u' t * v t‖
      ≤ ‖u (2 * T) * v (2 * T) - u T * v T‖ + ‖∫ t in T..(2 * T), u' t * v t‖ := norm_sub_le _ _
    _ ≤ (2 * Real.log T) / |ω| + Real.log 2 / |ω| := add_le_add hbd1 hbd2
    _ ≤ (4 * Real.log T) / |ω| := by
        rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) (abs_nonneg ω)

/-! ## 2. Archimedean and Cross-Term Pointwise Bounds on `[T, 2T]` -/

/-- Universal bound `x⁻¹ * primeCoeff x n ≤ Λ(n) / n^{3/2}` for all `x > 0` and `n : ℕ`. -/
private lemma inv_mul_primeCoeff_le {x : ℝ} (hx : 0 < x) (n : ℕ) :
    x⁻¹ * primeCoeff x n ≤ Λ n / (n : ℝ) ^ ((3 : ℝ) / 2) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [primeCoeff]
  · have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
    have hmw : x⁻¹ * montgomeryWeight x n ≤ (n : ℝ)⁻¹ := by
      unfold montgomeryWeight
      rcases le_or_gt (n : ℝ) x with hnx | hnx
      · rw [min_eq_left (by rw [div_le_div_iff₀ hx hn]; nlinarith)]
        rw [inv_mul_eq_div, div_div, div_le_iff₀ (by positivity)]
        rw [mul_comm, ← div_eq_mul_inv, le_div_iff₀ hn]; nlinarith
      · rw [min_eq_right (by rw [div_le_div_iff₀ hn hx]; nlinarith)]
        rw [← mul_div_assoc, inv_mul_cancel₀ hx.ne', one_div]
    have hpow32 : Real.sqrt (n : ℝ) * (n : ℝ) = (n : ℝ) ^ ((3 : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, show (3 : ℝ) / 2 = 1 / 2 + 1 by norm_num, Real.rpow_add hn, Real.rpow_one]
    unfold primeCoeff
    calc x⁻¹ * (Λ n / Real.sqrt n * montgomeryWeight x n)
        = (Λ n / Real.sqrt n) * (x⁻¹ * montgomeryWeight x n) := by ring
      _ ≤ (Λ n / Real.sqrt n) * (n : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_left hmw (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.sqrt_nonneg _))
      _ = Λ n / (n : ℝ) ^ ((3 : ℝ) / 2) := by rw [← hpow32]; field_simp [(Real.sqrt_pos.mpr hn).ne', hn.ne']

/-- Termwise IBP bound on `∫_T^{2T} log(t / (2π)) * G_prime t dt = O(log T)`. -/
lemma norm_integral_log_mul_G_prime_le :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 4 * Real.pi ≤ T →
      ‖∫ t in T..(2 * T), ((Real.log (t / (2 * Real.pi)) : ℝ) : ℂ) * G_prime t‖ ≤ C * Real.log T := by
  let G_abs : ℝ := ∑' n : ℕ, Λ n / (n : ℝ) ^ ((3 : ℝ) / 2)
  have hGabs_nn : 0 ≤ G_abs := tsum_nonneg fun _ => div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)
  refine ⟨(4 / Real.log 2) * G_abs + 1, by positivity, fun T hT => ?_⟩
  have hT0 : 0 < T := by linarith [Real.pi_pos]
  have hTle : T ≤ 2 * T := by linarith
  have hlogT0 : 0 ≤ Real.log T := Real.log_nonneg (by linarith [Real.pi_gt_three])
  let fN : ℕ → ℝ → ℂ := fun N t =>
    ((Real.log (t / (2 * Real.pi)) : ℝ) : ℂ) *
      ∑ n ∈ Finset.range N, ((Λ n / (n : ℝ) ^ ((3 : ℝ) / 2) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((t * Real.log n : ℝ) : ℂ))
  have htend : Tendsto (fun N : ℕ => ∫ t in T..(2 * T), fN N t) atTop
      (𝓝 (∫ t in T..(2 * T), ((Real.log (t / (2 * Real.pi)) : ℝ) : ℂ) * G_prime t)) := by
    rw [intervalIntegral.integral_of_le hTle]
    have hfn_eq : (fun N => ∫ t in T..(2 * T), fN N t) = fun N => ∫ t in Ioc T (2 * T), fN N t := by
      ext N; exact intervalIntegral.integral_of_le hTle
    rw [hfn_eq]
    have hdom : IntegrableOn (fun _ : ℝ => Real.log T * G_abs) (Ioc T (2 * T)) :=
      integrableOn_const (hs := measure_Ioc_lt_top.ne)
    refine tendsto_integral_of_dominated_convergence (fun _ => Real.log T * G_abs) (fun N => ?_) hdom (fun N => ?_) ?_
    · have hc : ContinuousOn (fN N) (Icc T (2 * T)) := by
        refine (Complex.continuous_ofReal.comp_continuousOn
          (ContinuousOn.log (continuousOn_id.div_const _) fun t ht => div_ne_zero (by dsimp; linarith [ht.1]) (by positivity))).mul ?_
        exact (continuous_finsetSum _ fun n _ => continuous_const.mul (Complex.continuous_exp.comp
          (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_id.mul continuous_const))))).continuousOn
      exact (hc.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    · refine ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => ?_
      dsimp only [fN]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hlog_le : |Real.log (t / (2 * Real.pi))| ≤ Real.log T := by
        have hlo : 1 ≤ t / (2 * Real.pi) := by rw [one_le_div (by positivity)]; linarith [ht.1, Real.pi_pos]
        have hhi : t / (2 * Real.pi) ≤ T := by rw [div_le_iff₀ (by positivity)]; nlinarith [ht.2, Real.pi_gt_three]
        rw [abs_of_nonneg (Real.log_nonneg hlo)]; exact Real.log_le_log (by positivity) hhi
      have hsum_le : ‖∑ n ∈ Finset.range N, ((Λ n / (n : ℝ) ^ ((3 : ℝ) / 2) : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((t * Real.log n : ℝ) : ℂ))‖ ≤ G_abs := by
        calc ‖∑ n ∈ Finset.range N, ((Λ n / (n : ℝ) ^ ((3 : ℝ) / 2) : ℝ) : ℂ) *
              Complex.exp (Complex.I * ((t * Real.log n : ℝ) : ℂ))‖
            ≤ ∑ n ∈ Finset.range N, ‖((Λ n / (n : ℝ) ^ ((3 : ℝ) / 2) : ℝ) : ℂ) *
                Complex.exp (Complex.I * ((t * Real.log n : ℝ) : ℂ))‖ := norm_sum_le _ _
          _ = ∑ n ∈ Finset.range N, Λ n / (n : ℝ) ^ ((3 : ℝ) / 2) := by
              refine Finset.sum_congr rfl fun n _ => ?_
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
                abs_of_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)),
                show Complex.I * ((t * Real.log n : ℝ) : ℂ) = ((t * Real.log n : ℝ) : ℂ) * Complex.I by ring,
                Complex.norm_exp_ofReal_mul_I, mul_one]
          _ ≤ G_abs := G_prime_abs_summable.sum_le_tsum _ fun _ _ => div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)
      exact mul_le_mul hlog_le hsum_le (norm_nonneg _) hlogT0
    · refine ae_restrict_of_forall_mem measurableSet_Ioc fun t _ => ?_
      exact tendsto_const_nhds.mul (G_prime_summable t).hasSum.tendsto_sum_nat
  have hbd_N : ∀ N : ℕ, ‖∫ t in T..(2 * T), fN N t‖ ≤ (4 / Real.log 2) * G_abs * Real.log T := by
    intro N
    have hsplit : ∫ t in T..(2 * T), fN N t = ∑ n ∈ Finset.range N,
        ((Λ n / (n : ℝ) ^ ((3 : ℝ) / 2) : ℝ) : ℂ) *
          ∫ t in T..(2 * T), ((Real.log (t / (2 * Real.pi)) : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((t * Real.log n : ℝ) : ℂ)) := by
      have hterm_int : ∀ n : ℕ, IntervalIntegrable
          (fun t : ℝ => ((Λ n / (n : ℝ) ^ ((3 : ℝ) / 2) : ℝ) : ℂ) *
            (((Real.log (t / (2 * Real.pi)) : ℝ) : ℂ) * Complex.exp (Complex.I * ((t * Real.log n : ℝ) : ℂ))))
          volume T (2 * T) := fun n => by
        refine (ContinuousOn.mul continuousOn_const ((Complex.continuous_ofReal.comp_continuousOn
          (ContinuousOn.log (continuousOn_id.div_const _) fun t ht => div_ne_zero (by dsimp; linarith [ht.1]) (by positivity))).mul
          (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
            (continuous_id.mul continuous_const)))).continuousOn)).intervalIntegrable_of_Icc hTle
      have hrew : fN N = fun t => ∑ n ∈ Finset.range N, ((Λ n / (n : ℝ) ^ ((3 : ℝ) / 2) : ℝ) : ℂ) *
          (((Real.log (t / (2 * Real.pi)) : ℝ) : ℂ) * Complex.exp (Complex.I * ((t * Real.log n : ℝ) : ℂ))) := by
        ext t; dsimp only [fN]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ => by ring
      rw [hrew]
      have hfin : ∀ s : Finset ℕ, ∫ t in T..(2 * T), ∑ n ∈ s, ((Λ n / (n : ℝ) ^ ((3 : ℝ) / 2) : ℝ) : ℂ) *
            (((Real.log (t / (2 * Real.pi)) : ℝ) : ℂ) * Complex.exp (Complex.I * ((t * Real.log n : ℝ) : ℂ))) =
          ∑ n ∈ s, ((Λ n / (n : ℝ) ^ ((3 : ℝ) / 2) : ℝ) : ℂ) *
            ∫ t in T..(2 * T), ((Real.log (t / (2 * Real.pi)) : ℝ) : ℂ) *
              Complex.exp (Complex.I * ((t * Real.log n : ℝ) : ℂ)) := by
        intro s; induction s using Finset.cons_induction with
        | empty => simp
        | cons a s ha ih =>
          simp only [Finset.sum_cons]
          rw [intervalIntegral.integral_add (hterm_int a)
            (intervalIntegrable_finset_sum s fun n _ => hterm_int n),
            intervalIntegral.integral_const_mul, ih]
      exact hfin (Finset.range N)
    rw [hsplit]
    calc ‖∑ n ∈ Finset.range N, ((Λ n / (n : ℝ) ^ ((3 : ℝ) / 2) : ℝ) : ℂ) *
            ∫ t in T..(2 * T), ((Real.log (t / (2 * Real.pi)) : ℝ) : ℂ) *
              Complex.exp (Complex.I * ((t * Real.log n : ℝ) : ℂ))‖
        ≤ ∑ n ∈ Finset.range N, (Λ n / (n : ℝ) ^ ((3 : ℝ) / 2)) * ((4 * Real.log T) / Real.log 2) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
          rcases lt_or_ge n 2 with hn2 | hn2
          · have hΛ0 : Λ n = 0 := by interval_cases n <;> simp
            simp [hΛ0]
          · have hlogn : Real.log 2 ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast hn2)
            have hlogn_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le (Real.log_pos one_lt_two) hlogn
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity))]
            refine mul_le_mul_of_nonneg_left ((norm_integral_log_mul_cexp_freq_le hlogn_pos.ne' hT).trans ?_)
              (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity))
            rw [abs_of_pos hlogn_pos]
            exact div_le_div_of_nonneg_left (by positivity) (Real.log_pos one_lt_two) hlogn
      _ = ((4 * Real.log T) / Real.log 2) * ∑ n ∈ Finset.range N, Λ n / (n : ℝ) ^ ((3 : ℝ) / 2) := by
          rw [← Finset.sum_mul, mul_comm]
      _ ≤ ((4 * Real.log T) / Real.log 2) * G_abs :=
          mul_le_mul_of_nonneg_left (G_prime_abs_summable.sum_le_tsum _ fun _ _ =>
            div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)) (by positivity)
      _ = (4 / Real.log 2) * G_abs * Real.log T := by ring
  have hlim := le_of_tendsto (continuous_norm.tendsto _ |>.comp htend) (Eventually.of_forall hbd_N)
  nlinarith

/-- Cross-term pointwise bound on `[T, 2T]`: `|2 Re ∫_T^{2T} (-S x t) * conj(M x t) dt| ≤ C * log T`
uniformly for ALL `x ≥ 1` and `T ≥ 4π`! -/
lemma cross_term_pointwise_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ x T : ℝ, 1 ≤ x → 4 * Real.pi ≤ T →
      |2 * (∫ t in T..(2 * T), (-S x t) * starRingEnd ℂ (M x t)).re| ≤ C * Real.log T := by
  let G_abs : ℝ := ∑' n : ℕ, Λ n / (n : ℝ) ^ ((3 : ℝ) / 2)
  have hGabs_nn : 0 ≤ G_abs := tsum_nonneg fun _ => div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)
  refine ⟨2 * ((4 / Real.log 2) * G_abs + G_abs ^ 2 / Real.log 2 + 1), by positivity, fun x T hx hT => ?_⟩
  have hx0 : 0 < x := by linarith
  have hT0 : 0 < T := by linarith [Real.pi_pos]
  have hTle : T ≤ 2 * T := by linarith
  have hlogT1 : (1 : ℝ) ≤ Real.log T := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9, Real.pi_gt_three])
  have hpc_sum : x⁻¹ * (∑' n : ℕ, primeCoeff x n) ≤ G_abs := by
    rw [← tsum_mul_left]
    exact ((primeCoeff_summable hx0).mul_left x⁻¹).tsum_le_tsum (inv_mul_primeCoeff_le hx0) G_prime_abs_summable
  have hpartA : ‖(x⁻¹ : ℂ) * ∫ t in T..(2 * T), S x t * ((Real.log (t / (2 * Real.pi)) : ℝ) : ℂ)‖ ≤
      (4 / Real.log 2) * G_abs * Real.log T := by
    let fN : ℕ → ℝ → ℂ := fun N t => S_trunc N x t * ((Real.log (t / (2 * Real.pi)) : ℝ) : ℂ)
    have htend : Tendsto (fun N : ℕ => (x⁻¹ : ℂ) * ∫ t in T..(2 * T), fN N t) atTop
        (𝓝 ((x⁻¹ : ℂ) * ∫ t in T..(2 * T), S x t * ((Real.log (t / (2 * Real.pi)) : ℝ) : ℂ))) := by
      refine tendsto_const_nhds.mul ?_
      rw [intervalIntegral.integral_of_le hTle]
      have hfn_eq : (fun N => ∫ t in T..(2 * T), fN N t) = fun N => ∫ t in Ioc T (2 * T), fN N t := by
        ext N; exact intervalIntegral.integral_of_le hTle
      rw [hfn_eq]
      have hdom : IntegrableOn (fun _ : ℝ => (∑' n : ℕ, primeCoeff x n) * Real.log T) (Ioc T (2 * T)) :=
        integrableOn_const (hs := measure_Ioc_lt_top.ne)
      refine tendsto_integral_of_dominated_convergence _ (fun N => ?_) hdom (fun N => ?_) ?_
      · have hc : ContinuousOn (fN N) (Icc T (2 * T)) :=
          ((continuous_finsetSum _ fun n _ => continuous_const.mul (Complex.continuous_exp.comp
            ((Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)).neg.mul continuous_const))).continuousOn).mul
            (Complex.continuous_ofReal.comp_continuousOn (ContinuousOn.log (continuousOn_id.div_const _)
              fun t ht => div_ne_zero (by dsimp; linarith [ht.1]) (by positivity)))
        exact (hc.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
      · refine ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => ?_
        dsimp only [fN, S_trunc]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hlog_le : |Real.log (t / (2 * Real.pi))| ≤ Real.log T := by
          have hlo : 1 ≤ t / (2 * Real.pi) := by rw [one_le_div (by positivity)]; linarith [ht.1, Real.pi_pos]
          have hhi : t / (2 * Real.pi) ≤ T := by rw [div_le_iff₀ (by positivity)]; nlinarith [ht.2, Real.pi_gt_three]
          rw [abs_of_nonneg (Real.log_nonneg hlo)]; exact Real.log_le_log (by positivity) hhi
        have hS_le : ‖∑ n ∈ Finset.range N, (primeCoeff x n : ℂ) * Complex.exp (-((t * Real.log n : ℝ) : ℂ) * Complex.I)‖ ≤
            ∑' n : ℕ, primeCoeff x n := by
          calc ‖∑ n ∈ Finset.range N, (primeCoeff x n : ℂ) * Complex.exp (-((t * Real.log n : ℝ) : ℂ) * Complex.I)‖
              ≤ ∑ n ∈ Finset.range N, primeCoeff x n := by
                refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
                rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (primeCoeff_nonneg hx0 n),
                  show -((t * Real.log n : ℝ) : ℂ) * Complex.I = ((-(t * Real.log n) : ℝ) : ℂ) * Complex.I by push_cast; ring,
                  Complex.norm_exp_ofReal_mul_I, mul_one]
            _ ≤ ∑' n : ℕ, primeCoeff x n := (primeCoeff_summable hx0).sum_le_tsum _ fun _ _ => primeCoeff_nonneg hx0 _
        exact mul_le_mul hS_le hlog_le (abs_nonneg _) (tsum_nonneg fun _ => primeCoeff_nonneg hx0 _)
      · refine ae_restrict_of_forall_mem measurableSet_Ioc fun t _ => ?_
        exact (S_summable hx0 t).hasSum.tendsto_sum_nat.mul tendsto_const_nhds
    have hbd_N : ∀ N : ℕ, ‖(x⁻¹ : ℂ) * ∫ t in T..(2 * T), fN N t‖ ≤ (4 / Real.log 2) * G_abs * Real.log T := by
      intro N
      have hterm_int : ∀ n : ℕ, IntervalIntegrable (fun t : ℝ => (primeCoeff x n : ℂ) *
          (((Real.log (t / (2 * Real.pi)) : ℝ) : ℂ) * Complex.exp (Complex.I * ((t * (-Real.log n) : ℝ) : ℂ))))
          volume T (2 * T) := fun n =>
        (ContinuousOn.mul continuousOn_const ((Complex.continuous_ofReal.comp_continuousOn
          (ContinuousOn.log (continuousOn_id.div_const _) fun t ht => div_ne_zero (by dsimp; linarith [ht.1]) (by positivity))).mul
          (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
            (continuous_id.mul continuous_const)))).continuousOn)).intervalIntegrable_of_Icc hTle
      have hrew : fN N = fun t => ∑ n ∈ Finset.range N, (primeCoeff x n : ℂ) *
          (((Real.log (t / (2 * Real.pi)) : ℝ) : ℂ) * Complex.exp (Complex.I * ((t * (-Real.log n) : ℝ) : ℂ))) := by
        ext t; dsimp only [fN, S_trunc]; rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun n _ => ?_
        have hexp : Complex.exp (-((t * Real.log n : ℝ) : ℂ) * Complex.I) =
            Complex.exp (Complex.I * ((t * (-Real.log n) : ℝ) : ℂ)) := by congr 1; push_cast; ring
        rw [hexp]; ring
      rw [hrew]
      have hfin : ∀ s : Finset ℕ, ∫ t in T..(2 * T), ∑ n ∈ s, (primeCoeff x n : ℂ) *
            (((Real.log (t / (2 * Real.pi)) : ℝ) : ℂ) * Complex.exp (Complex.I * ((t * (-Real.log n) : ℝ) : ℂ))) =
          ∑ n ∈ s, (primeCoeff x n : ℂ) * ∫ t in T..(2 * T), ((Real.log (t / (2 * Real.pi)) : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((t * (-Real.log n) : ℝ) : ℂ)) := by
        intro s; induction s using Finset.cons_induction with
        | empty => simp
        | cons a s ha ih =>
          simp only [Finset.sum_cons]
          rw [intervalIntegral.integral_add (hterm_int a)
            (intervalIntegrable_finset_sum s fun n _ => hterm_int n),
            intervalIntegral.integral_const_mul, ih]
      rw [hfin, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0]
      calc x⁻¹ * ‖∑ n ∈ Finset.range N, (primeCoeff x n : ℂ) *
              ∫ t in T..(2 * T), ((Real.log (t / (2 * Real.pi)) : ℝ) : ℂ) *
                Complex.exp (Complex.I * ((t * (-Real.log n) : ℝ) : ℂ))‖
          ≤ x⁻¹ * ∑ n ∈ Finset.range N, primeCoeff x n * ((4 * Real.log T) / Real.log 2) := by
            refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)) (by positivity)
            rcases lt_or_ge n 2 with hn2 | hn2
            · have hΛ0 : Λ n = 0 := by interval_cases n <;> simp
              simp [primeCoeff, hΛ0]
            · have hlogn : Real.log 2 ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast hn2)
              have hlogn_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le (Real.log_pos one_lt_two) hlogn
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (primeCoeff_nonneg hx0 n)]
              refine mul_le_mul_of_nonneg_left ((norm_integral_log_mul_cexp_freq_le (neg_ne_zero.mpr hlogn_pos.ne') hT).trans ?_)
                (primeCoeff_nonneg hx0 n)
              rw [abs_neg, abs_of_pos hlogn_pos]
              exact div_le_div_of_nonneg_left (by positivity) (Real.log_pos one_lt_two) hlogn
        _ = ((4 * Real.log T) / Real.log 2) * (x⁻¹ * ∑ n ∈ Finset.range N, primeCoeff x n) := by
            rw [← Finset.sum_mul]; ring
        _ ≤ ((4 * Real.log T) / Real.log 2) * (x⁻¹ * ∑' n : ℕ, primeCoeff x n) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              ((primeCoeff_summable hx0).sum_le_tsum _ fun _ _ => primeCoeff_nonneg hx0 _) (by positivity)) (by positivity)
        _ ≤ ((4 * Real.log T) / Real.log 2) * G_abs := mul_le_mul_of_nonneg_left hpc_sum (by positivity)
        _ = (4 / Real.log 2) * G_abs * Real.log T := by ring
    exact le_of_tendsto (continuous_norm.tendsto _ |>.comp htend) (Eventually.of_forall hbd_N)
  have hpartB : ‖(x⁻¹ : ℂ) * ∫ t in T..(2 * T), S x t * starRingEnd ℂ (G_prime t)‖ ≤ G_abs ^ 2 / Real.log 2 := by
    let G_trunc : ℕ → ℝ → ℂ := fun N t =>
      ∑ m ∈ Finset.range N, ((Λ m / (m : ℝ) ^ ((3 : ℝ) / 2) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((t * (-Real.log m) : ℝ) : ℂ))
    have hGconj : ∀ t : ℝ, Tendsto (fun N : ℕ => G_trunc N t) atTop (𝓝 (starRingEnd ℂ (G_prime t))) := fun t => by
      have h1 := (Complex.continuous_conj.tendsto _).comp (G_prime_summable t).hasSum.tendsto_sum_nat
      refine h1.congr fun N => ?_
      dsimp only [G_trunc, Function.comp_def]
      rw [map_sum]; refine Finset.sum_congr rfl fun m _ => ?_
      rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]; congr 2
      rw [map_mul, Complex.conj_I, Complex.conj_ofReal]; push_cast; ring
    have htend : Tendsto (fun N : ℕ => (x⁻¹ : ℂ) * ∫ t in T..(2 * T), S_trunc N x t * G_trunc N t) atTop
        (𝓝 ((x⁻¹ : ℂ) * ∫ t in T..(2 * T), S x t * starRingEnd ℂ (G_prime t))) := by
      refine tendsto_const_nhds.mul ?_
      rw [intervalIntegral.integral_of_le hTle]
      have hfn_eq : (fun N => ∫ t in T..(2 * T), S_trunc N x t * G_trunc N t) =
          fun N => ∫ t in Ioc T (2 * T), S_trunc N x t * G_trunc N t := by ext N; exact intervalIntegral.integral_of_le hTle
      rw [hfn_eq]
      have hdom : IntegrableOn (fun _ : ℝ => (∑' n : ℕ, primeCoeff x n) * G_abs) (Ioc T (2 * T)) :=
        integrableOn_const (hs := measure_Ioc_lt_top.ne)
      refine tendsto_integral_of_dominated_convergence _ (fun N => ?_) hdom (fun N => ?_) ?_
      · have hc : Continuous (fun t : ℝ => S_trunc N x t * G_trunc N t) :=
          (continuous_finsetSum _ fun n _ => continuous_const.mul (Complex.continuous_exp.comp
            ((Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)).neg.mul continuous_const))).mul
          (continuous_finsetSum _ fun m _ => continuous_const.mul (Complex.continuous_exp.comp
            (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)))))
        exact hc.aestronglyMeasurable
      · refine ae_restrict_of_forall_mem measurableSet_Ioc fun t _ => ?_
        rw [norm_mul]
        have hS_le : ‖S_trunc N x t‖ ≤ ∑' n : ℕ, primeCoeff x n := by
          dsimp only [S_trunc]
          calc ‖∑ n ∈ Finset.range N, (primeCoeff x n : ℂ) * Complex.exp (-((t * Real.log n : ℝ) : ℂ) * Complex.I)‖
              ≤ ∑ n ∈ Finset.range N, primeCoeff x n := (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => by
                rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (primeCoeff_nonneg hx0 n),
                  show -((t * Real.log n : ℝ) : ℂ) * Complex.I = ((-(t * Real.log n) : ℝ) : ℂ) * Complex.I by push_cast; ring,
                  Complex.norm_exp_ofReal_mul_I, mul_one])
            _ ≤ ∑' n : ℕ, primeCoeff x n := (primeCoeff_summable hx0).sum_le_tsum _ fun _ _ => primeCoeff_nonneg hx0 _
        have hG_le : ‖G_trunc N t‖ ≤ G_abs := by
          dsimp only [G_trunc]
          calc ‖∑ m ∈ Finset.range N, ((Λ m / (m : ℝ) ^ ((3 : ℝ) / 2) : ℝ) : ℂ) *
                Complex.exp (Complex.I * ((t * (-Real.log m) : ℝ) : ℂ))‖
              ≤ ∑ m ∈ Finset.range N, Λ m / (m : ℝ) ^ ((3 : ℝ) / 2) := (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => by
                rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
                  abs_of_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)),
                  show Complex.I * ((t * (-Real.log m) : ℝ) : ℂ) = ((t * (-Real.log m) : ℝ) : ℂ) * Complex.I by ring,
                  Complex.norm_exp_ofReal_mul_I, mul_one])
            _ ≤ G_abs := G_prime_abs_summable.sum_le_tsum _ fun _ _ => div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)
        exact mul_le_mul hS_le hG_le (norm_nonneg _) (tsum_nonneg fun _ => primeCoeff_nonneg hx0 _)
      · refine ae_restrict_of_forall_mem measurableSet_Ioc fun t _ => ?_
        exact (S_summable hx0 t).hasSum.tendsto_sum_nat.mul (hGconj t)
    have hbd_N : ∀ N : ℕ, ‖(x⁻¹ : ℂ) * ∫ t in T..(2 * T), S_trunc N x t * G_trunc N t‖ ≤ G_abs ^ 2 / Real.log 2 := by
      intro N
      let term : ℕ × ℕ → ℝ → ℂ := fun p t =>
        ((primeCoeff x p.1 * (Λ p.2 / (p.2 : ℝ) ^ ((3 : ℝ) / 2)) : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((t * (-(Real.log p.1 + Real.log p.2)) : ℝ) : ℂ))
      have hterm_int : ∀ p : ℕ × ℕ, IntervalIntegrable (term p) volume T (2 * T) := fun p =>
        (continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul
          (Complex.continuous_ofReal.comp (continuous_id.mul continuous_const))))).intervalIntegrable _ _
      have hrew : (fun t => S_trunc N x t * G_trunc N t) = fun t => ∑ p ∈ Finset.range N ×ˢ Finset.range N, term p t := by
        ext t; dsimp only [S_trunc, G_trunc, term]
        rw [Finset.sum_mul_sum, Finset.sum_product]
        refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => ?_
        have hexp : Complex.exp (-((t * Real.log n : ℝ) : ℂ) * Complex.I) *
            Complex.exp (Complex.I * ((t * (-Real.log m) : ℝ) : ℂ)) =
            Complex.exp (Complex.I * ((t * (-(Real.log n + Real.log m)) : ℝ) : ℂ)) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        have hcoeff : (primeCoeff x n : ℂ) * ((Λ m / (m : ℝ) ^ ((3 : ℝ) / 2) : ℝ) : ℂ) =
            ((primeCoeff x n * (Λ m / (m : ℝ) ^ ((3 : ℝ) / 2)) : ℝ) : ℂ) := by rw [Complex.ofReal_mul]
        calc (primeCoeff x n : ℂ) * Complex.exp (-((t * Real.log n : ℝ) : ℂ) * Complex.I) *
              (((Λ m / (m : ℝ) ^ ((3 : ℝ) / 2) : ℝ) : ℂ) * Complex.exp (Complex.I * ((t * (-Real.log m) : ℝ) : ℂ)))
            = ((primeCoeff x n : ℂ) * ((Λ m / (m : ℝ) ^ ((3 : ℝ) / 2) : ℝ) : ℂ)) *
              (Complex.exp (-((t * Real.log n : ℝ) : ℂ) * Complex.I) * Complex.exp (Complex.I * ((t * (-Real.log m) : ℝ) : ℂ))) := by ring
          _ = _ := by rw [hcoeff, hexp]
      rw [hrew]
      have hfin : ∀ s : Finset (ℕ × ℕ), ∫ t in T..(2 * T), ∑ p ∈ s, term p t = ∑ p ∈ s, ∫ t in T..(2 * T), term p t := by
        intro s; induction s using Finset.cons_induction with
        | empty => simp
        | cons a s ha ih =>
          simp only [Finset.sum_cons]
          rw [intervalIntegral.integral_add (hterm_int a)
            (intervalIntegrable_finset_sum s fun p _ => hterm_int p), ih]
      rw [hfin, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0]
      calc x⁻¹ * ‖∑ p ∈ Finset.range N ×ˢ Finset.range N, ∫ t in T..(2 * T), term p t‖
          ≤ x⁻¹ * ∑ p ∈ Finset.range N ×ˢ Finset.range N,
              (primeCoeff x p.1 * (Λ p.2 / (p.2 : ℝ) ^ ((3 : ℝ) / 2))) * (1 / Real.log 2) := by
            refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)) (by positivity)
            dsimp only [term]; rw [intervalIntegral.integral_const_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (mul_nonneg (primeCoeff_nonneg hx0 p.1) (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)))]
            rcases lt_or_ge p.1 2 with h1 | h1
            · have hΛ0 : Λ p.1 = 0 := by interval_cases p.1 <;> simp
              simp [primeCoeff, hΛ0]
            · rcases lt_or_ge p.2 2 with h2 | h2
              · have hΛ0 : Λ p.2 = 0 := by interval_cases p.2 <;> simp
                simp [hΛ0]
              · have hlog1 : Real.log 2 ≤ Real.log (p.1 : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast h1)
                have hlog2 : Real.log 2 ≤ Real.log (p.2 : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast h2)
                have hsum_pos : 0 < Real.log (p.1 : ℝ) + Real.log (p.2 : ℝ) := by linarith [Real.log_pos one_lt_two]
                refine mul_le_mul_of_nonneg_left ((norm_integral_cexp_freq_le (neg_ne_zero.mpr hsum_pos.ne')).trans ?_)
                  (mul_nonneg (primeCoeff_nonneg hx0 p.1) (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)))
                rw [abs_neg, abs_of_pos hsum_pos]
                rw [div_le_div_iff₀ hsum_pos (Real.log_pos one_lt_two)]; linarith
        _ = (1 / Real.log 2) * ((x⁻¹ * ∑ n ∈ Finset.range N, primeCoeff x n) *
              (∑ m ∈ Finset.range N, Λ m / (m : ℝ) ^ ((3 : ℝ) / 2))) := by
            rw [← Finset.sum_mul, Finset.sum_product]; dsimp only; rw [← Finset.sum_mul_sum]; ring
        _ ≤ (1 / Real.log 2) * (G_abs * G_abs) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ ?_ (Finset.sum_nonneg fun _ _ =>
              div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)) hGabs_nn) (by positivity)
            · exact (mul_le_mul_of_nonneg_left ((primeCoeff_summable hx0).sum_le_tsum _ fun _ _ =>
                primeCoeff_nonneg hx0 _) (by positivity)).trans hpc_sum
            · exact G_prime_abs_summable.sum_le_tsum _ fun _ _ => div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)
        _ = G_abs ^ 2 / Real.log 2 := by ring
    exact le_of_tendsto (continuous_norm.tendsto _ |>.comp htend) (Eventually.of_forall hbd_N)
  have hintA : IntervalIntegrable (fun t : ℝ => S x t * ((Real.log (t / (2 * Real.pi)) : ℝ) : ℂ)) volume T (2 * T) :=
    ((continuous_S hx0).continuousOn.mul (Complex.continuous_ofReal.comp_continuousOn
      (ContinuousOn.log (continuousOn_id.div_const _) fun t ht => div_ne_zero (by dsimp; linarith [ht.1]) (by positivity)))).intervalIntegrable_of_Icc hTle
  have hintB : IntervalIntegrable (fun t : ℝ => S x t * starRingEnd ℂ (G_prime t)) volume T (2 * T) :=
    ((continuous_S hx0).mul (Complex.continuous_conj.comp continuous_G_prime)).intervalIntegrable _ _
  have hrewrite : ∫ t in T..(2 * T), (-S x t) * starRingEnd ℂ (M x t) =
      -((x⁻¹ : ℂ) * ∫ t in T..(2 * T), S x t * ((Real.log (t / (2 * Real.pi)) : ℝ) : ℂ)) +
      (x⁻¹ : ℂ) * ∫ t in T..(2 * T), S x t * starRingEnd ℂ (G_prime t) := by
    have hfun : (fun t : ℝ => (-S x t) * starRingEnd ℂ (M x t)) =
        fun t => (x⁻¹ : ℂ) * (S x t * starRingEnd ℂ (G_prime t) -
          S x t * ((Real.log (t / (2 * Real.pi)) : ℝ) : ℂ)) := by
      ext t; unfold M; rw [map_mul, map_inv₀, Complex.conj_ofReal, map_sub, Complex.conj_ofReal]; ring
    rw [hfun, intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hintB hintA]; ring
  calc |2 * (∫ t in T..(2 * T), (-S x t) * starRingEnd ℂ (M x t)).re|
      = 2 * |(∫ t in T..(2 * T), (-S x t) * starRingEnd ℂ (M x t)).re| := by rw [abs_mul, abs_of_pos two_pos]
    _ ≤ 2 * ‖∫ t in T..(2 * T), (-S x t) * starRingEnd ℂ (M x t)‖ :=
        mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by norm_num)
    _ ≤ 2 * (‖(x⁻¹ : ℂ) * ∫ t in T..(2 * T), S x t * ((Real.log (t / (2 * Real.pi)) : ℝ) : ℂ)‖ +
          ‖(x⁻¹ : ℂ) * ∫ t in T..(2 * T), S x t * starRingEnd ℂ (G_prime t)‖) := by
        rw [hrewrite]; exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (by rw [norm_neg])) (by norm_num)
    _ ≤ 2 * ((4 / Real.log 2) * G_abs * Real.log T + G_abs ^ 2 / Real.log 2) :=
        mul_le_mul_of_nonneg_left (add_le_add hpartA hpartB) (by norm_num)
    _ ≤ 2 * ((4 / Real.log 2) * G_abs + G_abs ^ 2 / Real.log 2 + 1) * Real.log T := by
        nlinarith [show 0 ≤ G_abs ^ 2 / Real.log 2 by positivity]

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `norm_integral_log_mul_G_prime_le` and `cross_term_pointwise_bound`
hold unconditionally. -/
example : (∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 4 * Real.pi ≤ T →
      ‖∫ t in T..(2 * T), ((Real.log (t / (2 * Real.pi)) : ℝ) : ℂ) * G_prime t‖ ≤ C * Real.log T) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ x T : ℝ, 1 ≤ x → 4 * Real.pi ≤ T →
      |2 * (∫ t in T..(2 * T), (-S x t) * starRingEnd ℂ (M x t)).re| ≤ C * Real.log T) :=
  ⟨norm_integral_log_mul_G_prime_le, cross_term_pointwise_bound⟩

end HardGapBarrier1.SubHorizonRS2
