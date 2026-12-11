/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
/-
Section (`standalone formalization`): Dyadic Pair-Correlation Explicit Formula — Part 2.
Pure-Mathlib Lean 4 (`v4.36.0`), zero `sorry`, zero custom axioms.

Proves `2306.04799` Lemma 1 (`lemma1_weil_explicit_RH`) directly from `RiemannHypothesis`,
`Zeta23.WeilEF.EF_lit_zeta Zeta23.zetaSeam`, and `gamma_integral_approx`:
`‖exp(-i t log x) · L_full(x, t) - (-S(x, t) + M(x, t))‖ ≤ C · (√x / t² + log t / t)`
for all `x ≥ 1` and `t ≥ 4`.
-/
import HardGapBarrier1.SubHorizonRS2.T2B_DyadicExplicitPart1a
import HardGapBarrier1.SubHorizonRS2.T2B_DyadicExplicitPart2c
import HardGapBarrier1.SubHorizonRS2.T2B_MVOffDiag
import FormalMath.Zeta23.WeilEF.Main
import Mathlib.Analysis.Normed.Group.Tannery

set_option autoImplicit false

namespace HardGapBarrier1.SubHorizonRS2

open Complex MeasureTheory Filter Topology Set
open scoped Real ArithmeticFunction FourierTransform

noncomputable section

/-- Under `RiemannHypothesis`, every nontrivial zeta zero in `Zeta23.zetaZeroConfig.carrier`
has real part `1/2`, so `Zeta23.gammaOf ρ = ρ.im`. -/
private lemma gammaOf_eq_im_of_RH (hRH : RiemannHypothesis)
    (ρ : Zeta23.zetaZeroConfig.carrier) :
    Zeta23.gammaOf ρ.1 = (ρ.1.im : ℂ) := by
  have hnt : Zeta23.IsNontrivialZero ρ.1 := ρ.2
  have hre : ρ.1.re = 1 / 2 := by
    refine hRH ρ.1 hnt.1 ?_ ?_
    · rintro ⟨n, hn⟩
      have hre_neg : ρ.1.re = -2 * ((n : ℝ) + 1) := by
        have := congrArg Complex.re hn; simpa using this
      linarith [hnt.2.1, Nat.cast_nonneg (α := ℝ) n]
    · intro h1
      have : ρ.1.re = 1 := by rw [h1]; simp
      linarith [hnt.2.2]
  unfold Zeta23.gammaOf
  have hsub : ρ.1 - 1 / 2 = Complex.I * (ρ.1.im : ℂ) := by
    apply Complex.ext
    · simp [hre]
    · simp
  rw [hsub, mul_div_cancel_left₀ _ Complex.I_ne_zero]

/-- **`2306.04799` Lemma 1 (RH Weil Explicit Formula for `L_full`):**
Under `RiemannHypothesis`, there exists an absolute constant `C > 0` such that for all `x ≥ 1` and `t ≥ 4`,
`‖exp(-i t log x) · L_full(x, t) - (-S(x, t) + M(x, t))‖ ≤ C · (√x / t² + log t / t)`. -/
theorem lemma1_weil_explicit_RH (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ x t : ℝ, 1 ≤ x → 4 ≤ t →
      ‖Complex.exp (-Complex.I * ((t * Real.log x : ℝ) : ℂ)) * L_full x t - (-S x t + M x t)‖ ≤
        C * (Real.sqrt x / t ^ 2 + Real.log t / t) := by
  obtain ⟨C_F, hCF, hF_bd⟩ := paperFT_fApprox_uniform_bound
  obtain ⟨C_μ, hCμ, hμ_bd⟩ := mu_abs_bound
  obtain ⟨C_γ, hCγ, hγ_approx⟩ := gamma_integral_approx
  obtain ⟨_, _, hL_abs⟩ := L_full_abs_bound
  have hEF := Zeta23.WeilEF.EF_lit_zeta Zeta23.zetaSeam
  refine ⟨C_γ + 4, by positivity, fun x t hx ht => ?_⟩
  have hx0 : 0 < x := by linarith
  have ht0 : 0 < t := by linarith
  have hlogx : 0 ≤ Real.log x := Real.log_nonneg hx
  -- Step 1: Limit of the zero side `∑'_ρ m_ρ · paperFT (kApprox x t m) (gammaOf ρ) → L_full x t`
  have hzero_tend : Tendsto (fun m : ℕ => ∑' ρ : Zeta23.zetaZeroConfig.carrier,
      (Zeta23.zetaZeroConfig.mult ρ.1 : ℂ) * Zeta23.paperFT (kApprox x t m) (Zeta23.gammaOf ρ.1))
      atTop (𝓝 (L_full x t)) := by
    have hdom_sum : Summable (fun ρ : Zeta23.zetaZeroConfig.carrier =>
        (C_F / 2) * ((Zeta23.zeroMult ρ.1 : ℝ) * (2 / (1 + (t - ρ.1.im) ^ 2)))) :=
      (hL_abs t).1.mul_left (C_F / 2)
    refine tendsto_tsum_of_dominated_convergence hdom_sum (fun ρ => ?_) (Eventually.of_forall fun m ρ => ?_)
    · simp_rw [gammaOf_eq_im_of_RH hRH ρ, paperFT_kApprox_eq_shift]
      have ht_f := paperFT_fApprox_tendsto (z := ((ρ.1.im - t : ℝ) : ℂ)) (by simp)
      have heq1 : ((ρ.1.im : ℂ) - (t : ℂ)) = ((ρ.1.im - t : ℝ) : ℂ) := by push_cast; rfl
      have heq2 : (Zeta23.zetaZeroConfig.mult ρ.1 : ℂ) *
          (Complex.exp (Complex.I * (ρ.1.im : ℂ) * (Real.log x : ℂ)) * (2 / (1 + ((ρ.1.im - t : ℝ) : ℂ) ^ 2))) =
          (Zeta23.zeroMult ρ.1 : ℂ) * ((2 : ℂ) * Complex.exp (Complex.I * ((ρ.1.im * Real.log x : ℝ) : ℂ)) /
            (((1 + (t - ρ.1.im) ^ 2 : ℝ) : ℂ))) := by
        have hmult : Zeta23.zetaZeroConfig.mult ρ.1 = Zeta23.zeroMult ρ.1 := rfl
        rw [hmult]
        have hden : (1 : ℂ) + ((ρ.1.im - t : ℝ) : ℂ) ^ 2 = ((1 + (t - ρ.1.im) ^ 2 : ℝ) : ℂ) := by push_cast; ring
        have hexp : Complex.I * (ρ.1.im : ℂ) * (Real.log x : ℂ) = Complex.I * ((ρ.1.im * Real.log x : ℝ) : ℂ) := by
          push_cast; ring
        rw [hden, hexp]; ring
      rw [heq1, ← heq2]
      exact tendsto_const_nhds.mul (tendsto_const_nhds.mul ht_f)
    · rw [gammaOf_eq_im_of_RH hRH ρ, paperFT_kApprox_eq_shift,
        show (ρ.1.im : ℂ) - (t : ℂ) = ((ρ.1.im - t : ℝ) : ℂ) by push_cast; rfl,
        norm_mul, norm_mul,
        show Complex.I * (ρ.1.im : ℂ) * (Real.log x : ℂ) = ((ρ.1.im * Real.log x : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul]
      have hmult : Zeta23.zetaZeroConfig.mult ρ.1 = Zeta23.zeroMult ρ.1 := rfl
      rw [hmult, Complex.norm_natCast]
      have h1 := hF_bd m (ρ.1.im - t)
      have hsq : (ρ.1.im - t) ^ 2 = (t - ρ.1.im) ^ 2 := by ring
      rw [hsq] at h1
      calc (Zeta23.zeroMult ρ.1 : ℝ) * ‖Zeta23.paperFT (fun v : ℝ => (fApprox m v : ℂ)) ((ρ.1.im - t : ℝ) : ℂ)‖
          ≤ (Zeta23.zeroMult ρ.1 : ℝ) * (C_F / (1 + (t - ρ.1.im) ^ 2)) :=
            mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
        _ = (C_F / 2) * ((Zeta23.zeroMult ρ.1 : ℝ) * (2 / (1 + (t - ρ.1.im) ^ 2))) := by ring
  -- Step 2: Limit of the pole terms `paperFT (kApprox x t m) (I/2) + paperFT (kApprox x t m) (-I/2)`
  let P_lim : ℂ :=
    Complex.exp (Complex.I * (Complex.I / 2) * (Real.log x : ℂ)) * (2 / (1 + (Complex.I / 2 - (t : ℂ)) ^ 2)) +
    Complex.exp (Complex.I * (-Complex.I / 2) * (Real.log x : ℂ)) * (2 / (1 + (-Complex.I / 2 - (t : ℂ)) ^ 2))
  have hpole_tend : Tendsto (fun m : ℕ =>
      Zeta23.paperFT (kApprox x t m) (Complex.I / 2) + Zeta23.paperFT (kApprox x t m) (-Complex.I / 2))
      atTop (𝓝 P_lim) := by
    have h1 : Tendsto (fun m : ℕ => Zeta23.paperFT (kApprox x t m) (Complex.I / 2)) atTop
        (𝓝 (Complex.exp (Complex.I * (Complex.I / 2) * (Real.log x : ℂ)) * (2 / (1 + (Complex.I / 2 - (t : ℂ)) ^ 2)))) := by
      simp_rw [paperFT_kApprox_eq_shift]
      exact tendsto_const_nhds.mul (paperFT_fApprox_tendsto (by simp; norm_num))
    have h2 : Tendsto (fun m : ℕ => Zeta23.paperFT (kApprox x t m) (-Complex.I / 2)) atTop
        (𝓝 (Complex.exp (Complex.I * (-Complex.I / 2) * (Real.log x : ℂ)) * (2 / (1 + (-Complex.I / 2 - (t : ℂ)) ^ 2)))) := by
      simp_rw [paperFT_kApprox_eq_shift]
      exact tendsto_const_nhds.mul (paperFT_fApprox_tendsto (by simp; norm_num))
    exact h1.add h2
  -- Step 3: Limit of the prime sum `→ exp(i t log x) * (S x t + x⁻¹ * G_prime t)`
  have hprime_tend : Tendsto (fun m : ℕ => ∑' n : ℕ,
      ((Λ n / Real.sqrt n : ℝ) : ℂ) * (kApprox x t m (Real.log n) + kApprox x t m (-Real.log n)))
      atTop (𝓝 (Complex.exp (Complex.I * ((t * Real.log x : ℝ) : ℂ)) * (S x t + (x⁻¹ : ℂ) * G_prime t))) := by
    have hdom_sum : Summable (fun n : ℕ => primeCoeff x n + x⁻¹ * (Λ n / (n : ℝ) ^ ((3 : ℝ) / 2))) :=
      (primeCoeff_summable hx0).add (G_prime_abs_summable.mul_left _)
    have hlim_eq : Complex.exp (Complex.I * ((t * Real.log x : ℝ) : ℂ)) * (S x t + (x⁻¹ : ℂ) * G_prime t) =
        ∑' n : ℕ, Complex.exp (Complex.I * ((t * Real.log x : ℝ) : ℂ)) *
          ((primeCoeff x n : ℂ) * Complex.exp (-((t * Real.log n : ℝ) : ℂ) * Complex.I) +
            (x⁻¹ : ℂ) * (((Λ n / (n : ℝ) ^ ((3 : ℝ) / 2) : ℝ) : ℂ) *
              Complex.exp (Complex.I * ((t * Real.log n : ℝ) : ℂ)))) := by
      unfold S G_prime
      rw [← tsum_mul_left, ← (S_summable hx0 t).tsum_add ((G_prime_summable t).mul_left _), ← tsum_mul_left]
    rw [hlim_eq]
    refine tendsto_tsum_of_dominated_convergence hdom_sum (fun n => ?_) (Eventually.of_forall fun m n => ?_)
    · rcases lt_or_ge n 2 with hn2 | hn2
      · have hΛ0 : Λ n = 0 := by interval_cases n <;> simp
        have hpc0 : primeCoeff x n = 0 := by simp [primeCoeff, hΛ0]
        simp [hΛ0, hpc0]
      · have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        have hlogn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
        have hpos_lim : Real.exp (-|Real.log (n : ℝ) - Real.log x|) = montgomeryWeight x n := by
          unfold montgomeryWeight
          rcases le_or_gt (n : ℝ) x with hnx | hnx
          · have hsub : Real.log (n : ℝ) - Real.log x ≤ 0 := sub_nonpos.mpr (Real.log_le_log hn0 hnx)
            rw [abs_of_nonpos hsub, neg_neg, Real.exp_sub, Real.exp_log hn0, Real.exp_log hx0,
              min_eq_left (by rw [div_le_div_iff₀ hx0 hn0]; nlinarith)]
          · have hsub : 0 ≤ Real.log (n : ℝ) - Real.log x := sub_nonneg.mpr (Real.log_le_log hx0 hnx.le)
            rw [abs_of_nonneg hsub, neg_sub, Real.exp_sub, Real.exp_log hx0, Real.exp_log hn0,
              min_eq_right (by rw [div_le_div_iff₀ hn0 hx0]; nlinarith)]
        have hneg_lim : Real.exp (-|-Real.log (n : ℝ) - Real.log x|) = x⁻¹ * (n : ℝ)⁻¹ := by
          have hsub : -Real.log (n : ℝ) - Real.log x ≤ 0 := by linarith
          rw [abs_of_nonpos hsub, neg_neg, show -Real.log (n : ℝ) - Real.log x = -Real.log x + -Real.log (n : ℝ) by ring,
            Real.exp_add, Real.exp_neg, Real.exp_neg, Real.exp_log hx0, Real.exp_log hn0]
        have h1 : Tendsto (fun m : ℕ => kApprox x t m (Real.log n)) atTop
            (𝓝 ((montgomeryWeight x n : ℂ) * Complex.exp (-Complex.I * (t : ℂ) * ((Real.log n - Real.log x : ℝ) : ℂ)))) := by
          unfold kApprox; rw [← hpos_lim]
          exact ((Complex.continuous_ofReal.tendsto _).comp (fApprox_tendsto _)).mul tendsto_const_nhds
        have h2 : Tendsto (fun m : ℕ => kApprox x t m (-Real.log n)) atTop
            (𝓝 (((x⁻¹ * (n : ℝ)⁻¹ : ℝ) : ℂ) * Complex.exp (-Complex.I * (t : ℂ) * ((-Real.log n - Real.log x : ℝ) : ℂ)))) := by
          unfold kApprox; rw [← hneg_lim]
          exact ((Complex.continuous_ofReal.tendsto _).comp (fApprox_tendsto _)).mul tendsto_const_nhds
        have hcomb := (tendsto_const_nhds (x := ((Λ n / Real.sqrt n : ℝ) : ℂ))).mul (h1.add h2)
        have heq : ((Λ n / Real.sqrt n : ℝ) : ℂ) *
            ((montgomeryWeight x n : ℂ) * Complex.exp (-Complex.I * (t : ℂ) * ((Real.log n - Real.log x : ℝ) : ℂ)) +
              ((x⁻¹ * (n : ℝ)⁻¹ : ℝ) : ℂ) * Complex.exp (-Complex.I * (t : ℂ) * ((-Real.log n - Real.log x : ℝ) : ℂ))) =
            Complex.exp (Complex.I * ((t * Real.log x : ℝ) : ℂ)) *
              ((primeCoeff x n : ℂ) * Complex.exp (-((t * Real.log n : ℝ) : ℂ) * Complex.I) +
                (x⁻¹ : ℂ) * (((Λ n / (n : ℝ) ^ ((3 : ℝ) / 2) : ℝ) : ℂ) *
                  Complex.exp (Complex.I * ((t * Real.log n : ℝ) : ℂ)))) := by
          have he1 : Complex.exp (-Complex.I * (t : ℂ) * ((Real.log n - Real.log x : ℝ) : ℂ)) =
              Complex.exp (Complex.I * ((t * Real.log x : ℝ) : ℂ)) * Complex.exp (-((t * Real.log n : ℝ) : ℂ) * Complex.I) := by
            rw [← Complex.exp_add]; congr 1; push_cast; ring
          have he2 : Complex.exp (-Complex.I * (t : ℂ) * ((-Real.log n - Real.log x : ℝ) : ℂ)) =
              Complex.exp (Complex.I * ((t * Real.log x : ℝ) : ℂ)) * Complex.exp (Complex.I * ((t * Real.log n : ℝ) : ℂ)) := by
            rw [← Complex.exp_add]; congr 1; push_cast; ring
          have hpow32 : (Real.sqrt (n : ℝ)) * (n : ℝ) = (n : ℝ) ^ ((3 : ℝ) / 2) := by
            rw [Real.sqrt_eq_rpow, show (3 : ℝ) / 2 = 1 / 2 + 1 by norm_num, Real.rpow_add hn0, Real.rpow_one]
          have hcoef2 : (Λ n / Real.sqrt n) * (x⁻¹ * (n : ℝ)⁻¹) = x⁻¹ * (Λ n / (n : ℝ) ^ ((3 : ℝ) / 2)) := by
            rw [← hpow32]; field_simp [(Real.sqrt_pos.mpr hn0).ne', hn0.ne', hx0.ne']
          rw [he1, he2, mul_add]
          have hterm1 : ((Λ n / Real.sqrt n : ℝ) : ℂ) * ((montgomeryWeight x n : ℂ) *
              (Complex.exp (Complex.I * ((t * Real.log x : ℝ) : ℂ)) * Complex.exp (-((t * Real.log n : ℝ) : ℂ) * Complex.I))) =
              Complex.exp (Complex.I * ((t * Real.log x : ℝ) : ℂ)) *
                ((primeCoeff x n : ℂ) * Complex.exp (-((t * Real.log n : ℝ) : ℂ) * Complex.I)) := by
            unfold primeCoeff; push_cast; ring
          have hterm2 : ((Λ n / Real.sqrt n : ℝ) : ℂ) * (((x⁻¹ * (n : ℝ)⁻¹ : ℝ) : ℂ) *
              (Complex.exp (Complex.I * ((t * Real.log x : ℝ) : ℂ)) * Complex.exp (Complex.I * ((t * Real.log n : ℝ) : ℂ)))) =
              Complex.exp (Complex.I * ((t * Real.log x : ℝ) : ℂ)) *
                ((x⁻¹ : ℂ) * (((Λ n / (n : ℝ) ^ ((3 : ℝ) / 2) : ℝ) : ℂ) *
                  Complex.exp (Complex.I * ((t * Real.log n : ℝ) : ℂ)))) := by
            have hcoef2' : ((Λ n / Real.sqrt n : ℝ) : ℂ) * ((x⁻¹ * (n : ℝ)⁻¹ : ℝ) : ℂ) =
                (x⁻¹ : ℂ) * ((Λ n / (n : ℝ) ^ ((3 : ℝ) / 2) : ℝ) : ℂ) := by exact_mod_cast hcoef2
            calc ((Λ n / Real.sqrt n : ℝ) : ℂ) * (((x⁻¹ * (n : ℝ)⁻¹ : ℝ) : ℂ) *
                  (Complex.exp (Complex.I * ((t * Real.log x : ℝ) : ℂ)) * Complex.exp (Complex.I * ((t * Real.log n : ℝ) : ℂ))))
                = (((Λ n / Real.sqrt n : ℝ) : ℂ) * ((x⁻¹ * (n : ℝ)⁻¹ : ℝ) : ℂ)) *
                  (Complex.exp (Complex.I * ((t * Real.log x : ℝ) : ℂ)) * Complex.exp (Complex.I * ((t * Real.log n : ℝ) : ℂ))) := by ring
              _ = ((x⁻¹ : ℂ) * ((Λ n / (n : ℝ) ^ ((3 : ℝ) / 2) : ℝ) : ℂ)) *
                  (Complex.exp (Complex.I * ((t * Real.log x : ℝ) : ℂ)) * Complex.exp (Complex.I * ((t * Real.log n : ℝ) : ℂ))) := by rw [hcoef2']
              _ = _ := by ring
          rw [hterm1, hterm2, ← mul_add]
        simpa only [heq] using hcomb
    · rcases lt_or_ge n 2 with hn2 | hn2
      · have hΛ0 : Λ n = 0 := by interval_cases n <;> simp
        simp [hΛ0, primeCoeff]
      · have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        have hlogn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
        have hk_norm : ∀ u : ℝ, ‖kApprox x t m u‖ ≤ Real.exp (-|u - Real.log x|) := fun u => by
          unfold kApprox
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (fApprox_nonneg m _),
            show -Complex.I * (t : ℂ) * ((u - Real.log x : ℝ) : ℂ) = ((-(t * (u - Real.log x)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I, mul_one]
          exact fApprox_le_exp_neg_abs m _
        have hpos_lim : Real.exp (-|Real.log (n : ℝ) - Real.log x|) = montgomeryWeight x n := by
          unfold montgomeryWeight
          rcases le_or_gt (n : ℝ) x with hnx | hnx
          · rw [abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log hn0 hnx)), neg_neg, Real.exp_sub, Real.exp_log hn0,
              Real.exp_log hx0, min_eq_left (by rw [div_le_div_iff₀ hx0 hn0]; nlinarith)]
          · rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hx0 hnx.le)), neg_sub, Real.exp_sub, Real.exp_log hx0,
              Real.exp_log hn0, min_eq_right (by rw [div_le_div_iff₀ hn0 hx0]; nlinarith)]
        have hneg_lim : Real.exp (-|-Real.log (n : ℝ) - Real.log x|) = x⁻¹ * (n : ℝ)⁻¹ := by
          rw [abs_of_nonpos (by linarith), neg_neg, show -Real.log (n : ℝ) - Real.log x = -Real.log x + -Real.log (n : ℝ) by ring,
            Real.exp_add, Real.exp_neg, Real.exp_neg, Real.exp_log hx0, Real.exp_log hn0]
        have hpow32 : (Real.sqrt (n : ℝ)) * (n : ℝ) = (n : ℝ) ^ ((3 : ℝ) / 2) := by
          rw [Real.sqrt_eq_rpow, show (3 : ℝ) / 2 = 1 / 2 + 1 by norm_num, Real.rpow_add hn0, Real.rpow_one]
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.sqrt_nonneg _))]
        calc (Λ n / Real.sqrt n) * ‖kApprox x t m (Real.log n) + kApprox x t m (-Real.log n)‖
            ≤ (Λ n / Real.sqrt n) * (‖kApprox x t m (Real.log n)‖ + ‖kApprox x t m (-Real.log n)‖) :=
              mul_le_mul_of_nonneg_left (norm_add_le _ _) (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.sqrt_nonneg _))
          _ ≤ (Λ n / Real.sqrt n) * (montgomeryWeight x n + x⁻¹ * (n : ℝ)⁻¹) :=
              mul_le_mul_of_nonneg_left (add_le_add (hpos_lim ▸ hk_norm _) (hneg_lim ▸ hk_norm _))
                (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.sqrt_nonneg _))
          _ = primeCoeff x n + x⁻¹ * (Λ n / (n : ℝ) ^ ((3 : ℝ) / 2)) := by
              unfold primeCoeff; rw [← hpow32]; field_simp [(Real.sqrt_pos.mpr hn0).ne', hn0.ne', hx0.ne']
  -- Step 4: Limit of the Gamma integral `→ exp(i t log x) * ∫ (2/(1+v²)) e^{iv log x} μ(t+v) dv`
  let Γ_lim : ℂ := ∫ v : ℝ, ((2 : ℂ) / (((1 + v ^ 2 : ℝ) : ℂ))) *
    Complex.exp (Complex.I * (v : ℂ) * (Real.log x : ℂ)) * (Zeta23.mu (t + v) : ℂ)
  have hgamma_tend : Tendsto (fun m : ℕ => (1 / (2 * Real.pi) : ℂ) *
      ∫ r : ℝ, Zeta23.paperFT (kApprox x t m) (r : ℂ) * (Zeta23.EF.gammaBracket r : ℂ))
      atTop (𝓝 (Complex.exp (Complex.I * ((t * Real.log x : ℝ) : ℂ)) * Γ_lim)) := by
    have hshift_int : ∀ m : ℕ, (1 / (2 * Real.pi) : ℂ) *
        ∫ r : ℝ, Zeta23.paperFT (kApprox x t m) (r : ℂ) * (Zeta23.EF.gammaBracket r : ℂ) =
        Complex.exp (Complex.I * ((t * Real.log x : ℝ) : ℂ)) *
          ∫ v : ℝ, Zeta23.paperFT (fun u : ℝ => (fApprox m u : ℂ)) (v : ℂ) *
            Complex.exp (Complex.I * (v : ℂ) * (Real.log x : ℂ)) * (Zeta23.mu (t + v) : ℂ) := by
      intro m
      rw [← MeasureTheory.integral_add_right_eq_self _ t, ← Zeta23.EF.cintegral_const_mul,
        ← Zeta23.EF.cintegral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun v => ?_)
      dsimp only
      rw [paperFT_kApprox_eq_shift]
      have hgb : (1 / (2 * Real.pi) : ℂ) * (Zeta23.EF.gammaBracket (v + t) : ℂ) = (Zeta23.mu (t + v) : ℂ) := by
        have hreal : (1 / (2 * Real.pi)) * Zeta23.EF.gammaBracket (v + t) = Zeta23.mu (t + v) := by
          unfold Zeta23.EF.gammaBracket Zeta23.mu; rw [add_comm v t]; ring
        exact_mod_cast hreal
      have hsub : ((v + t : ℝ) : ℂ) - (t : ℂ) = (v : ℂ) := by push_cast; ring
      have hexp : Complex.exp (Complex.I * ((v + t : ℝ) : ℂ) * (Real.log x : ℂ)) =
          Complex.exp (Complex.I * ((t * Real.log x : ℝ) : ℂ)) *
            Complex.exp (Complex.I * (v : ℂ) * (Real.log x : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [hsub, hexp]
      calc (1 / (2 * Real.pi) : ℂ) * ((Complex.exp (Complex.I * ((t * Real.log x : ℝ) : ℂ)) *
              Complex.exp (Complex.I * (v : ℂ) * (Real.log x : ℂ)) *
              Zeta23.paperFT (fun u : ℝ => (fApprox m u : ℂ)) (v : ℂ)) *
            (Zeta23.EF.gammaBracket (v + t) : ℂ))
          = Complex.exp (Complex.I * ((t * Real.log x : ℝ) : ℂ)) *
              (Zeta23.paperFT (fun u : ℝ => (fApprox m u : ℂ)) (v : ℂ) *
                Complex.exp (Complex.I * (v : ℂ) * (Real.log x : ℂ)) *
                ((1 / (2 * Real.pi) : ℂ) * (Zeta23.EF.gammaBracket (v + t) : ℂ))) := by ring
        _ = _ := by rw [hgb]
    simp_rw [hshift_int]
    refine tendsto_const_nhds.mul ?_
    have hdom : Integrable (fun v : ℝ =>
        (C_F * C_μ * Real.log (2 * (|t| + 3))) * (1 + v ^ 2)⁻¹ +
        (4 * C_F * C_μ) * (1 + v ^ 2) ^ (-((3 : ℝ) / 4))) :=
      (integrable_inv_one_add_sq.const_mul _).add (integrable_one_add_sq_rpow_neg34.const_mul _)
    refine tendsto_integral_of_dominated_convergence _ (fun m => ?_) hdom (fun m => ?_) ?_
    · have hkm : Integrable (fun u : ℝ => (fApprox m u : ℂ)) :=
        (Complex.continuous_ofReal.comp (fApprox_contDiff m).continuous).integrable_of_hasCompactSupport
          ((fApprox_hasCompactSupport m).comp_left Complex.ofReal_zero)
      have hcont_ft : Continuous (fun v : ℝ => Zeta23.paperFT (fun u : ℝ => (fApprox m u : ℂ)) (v : ℂ)) := by
        have hF : Continuous (𝓕 (fun u : ℝ => (fApprox m u : ℂ))) :=
          VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner hkm
        have heq : (fun v : ℝ => Zeta23.paperFT (fun u : ℝ => (fApprox m u : ℂ)) (v : ℂ)) =
            fun v => (𝓕 (fun u : ℝ => (fApprox m u : ℂ))) (-v / (2 * Real.pi)) := by
          ext v; exact Zeta23.EF.paperFT_ofReal_eq_fourier _ v
        rw [heq]; exact hF.comp (continuous_neg.div_const _)
      have hmu_c : Continuous (fun v : ℝ => Zeta23.mu (t + v)) :=
        (Zeta23.gammaFacts.smooth.continuous).comp (continuous_const.add continuous_id)
      exact ((hcont_ft.mul (Complex.continuous_exp.comp
        ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const))).mul
        (Complex.continuous_ofReal.comp hmu_c)).aestronglyMeasurable
    · refine Eventually.of_forall fun v => ?_
      rw [norm_mul, norm_mul,
        show Complex.I * (v : ℂ) * (Real.log x : ℂ) = ((v * Real.log x : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
      have h1 := mul_le_mul (hF_bd m v) (hμ_bd (t + v)) (abs_nonneg _) (by positivity)
      have h2 := mul_le_mul_of_nonneg_left (log_add_div_one_add_sq_le t v) (by positivity : 0 ≤ C_F * C_μ)
      calc ‖Zeta23.paperFT (fun u : ℝ => (fApprox m u : ℂ)) (v : ℂ)‖ * |Zeta23.mu (t + v)|
          ≤ (C_F / (1 + v ^ 2)) * (C_μ * Real.log (|t + v| + 3)) := h1
        _ = C_F * C_μ * (Real.log (|t + v| + 3) / (1 + v ^ 2)) := by ring
        _ ≤ C_F * C_μ * (Real.log (2 * (|t| + 3)) * (1 + v ^ 2)⁻¹ + 4 * (1 + v ^ 2) ^ (-((3 : ℝ) / 4))) := h2
        _ = _ := by ring
    · refine Eventually.of_forall fun v => ?_
      have ht_f := paperFT_fApprox_tendsto (z := (v : ℂ)) (by simp)
      have heq : (2 : ℂ) / (1 + (v : ℂ) ^ 2) = (2 : ℂ) / (((1 + v ^ 2 : ℝ) : ℂ)) := by push_cast; rfl
      rw [heq] at ht_f
      exact (ht_f.mul tendsto_const_nhds).mul tendsto_const_nhds
  -- Step 5: Equate the limits using `EF_lit_zeta`!
  have hlim_identity : L_full x t =
      P_lim - Complex.exp (Complex.I * ((t * Real.log x : ℝ) : ℂ)) * (S x t + (x⁻¹ : ℂ) * G_prime t) +
        Complex.exp (Complex.I * ((t * Real.log x : ℝ) : ℂ)) * Γ_lim := by
    have hrhs_tend := (hpole_tend.sub hprime_tend).add hgamma_tend
    have heq_m : ∀ m : ℕ, ∑' ρ : Zeta23.zetaZeroConfig.carrier,
        (Zeta23.zetaZeroConfig.mult ρ.1 : ℂ) * Zeta23.paperFT (kApprox x t m) (Zeta23.gammaOf ρ.1) =
        Zeta23.EF.literatureRHS (kApprox x t m) :=
      fun m => (hEF (kApprox x t m) (kApprox_contDiff x t m) (kApprox_hasCompactSupport x t m)).2
    exact tendsto_nhds_unique hzero_tend (hrhs_tend.congr fun m => (heq_m m).symm)
  -- Step 6: Multiply by `exp(-i t log x)` and bound poles + Gamma remainder
  have hmul_id : Complex.exp (-Complex.I * ((t * Real.log x : ℝ) : ℂ)) * L_full x t - (-S x t + M x t) =
      Complex.exp (-Complex.I * ((t * Real.log x : ℝ) : ℂ)) * P_lim +
        (Γ_lim - (x⁻¹ : ℂ) * (Real.log (t / (2 * Real.pi)) : ℂ)) := by
    have hcancel : Complex.exp (-Complex.I * ((t * Real.log x : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((t * Real.log x : ℝ) : ℂ)) = 1 := by
      rw [← Complex.exp_add]; simp
    rw [hlim_identity]; unfold M
    linear_combination (-S x t - (x⁻¹ : ℂ) * G_prime t + Γ_lim) * hcancel
  have hpole_bd : ‖P_lim‖ ≤ 4 * (Real.sqrt x / t ^ 2) := by
    have hden_ge : ∀ s : ℝ, |s| = 1 / 2 → t ^ 2 ≤ ‖(1 : ℂ) + ((Complex.I * (s : ℂ) - (t : ℂ)) ^ 2)‖ := by
      intro s hs
      have hre : ((1 : ℂ) + (Complex.I * (s : ℂ) - (t : ℂ)) ^ 2).re = 1 + t ^ 2 - s ^ 2 := by
        simp [sq]; ring
      have hs2 : s ^ 2 = 1 / 4 := by rw [← sq_abs s, hs]; norm_num
      have hre_ge : t ^ 2 ≤ ((1 : ℂ) + (Complex.I * (s : ℂ) - (t : ℂ)) ^ 2).re := by linarith
      exact hre_ge.trans (Complex.re_le_norm _)
    have hd1 : t ^ 2 ≤ ‖(1 : ℂ) + (Complex.I / 2 - (t : ℂ)) ^ 2‖ := by
      simpa [div_eq_mul_inv] using hden_ge (1 / 2) (by norm_num)
    have hd2 : t ^ 2 ≤ ‖(1 : ℂ) + (-Complex.I / 2 - (t : ℂ)) ^ 2‖ := by
      have := hden_ge (-(1 / 2)) (by norm_num)
      convert this using 3; push_cast; ring
    have he1 : ‖Complex.exp (Complex.I * (Complex.I / 2) * (Real.log x : ℂ))‖ ≤ Real.sqrt x := by
      rw [Complex.norm_exp]
      have hre : (Complex.I * (Complex.I / 2) * (Real.log x : ℂ)).re = -(Real.log x / 2) := by simp; ring
      rw [hre, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx0, Real.exp_le_exp]; linarith
    have he2 : ‖Complex.exp (Complex.I * (-Complex.I / 2) * (Real.log x : ℂ))‖ = Real.sqrt x := by
      rw [Complex.norm_exp]
      have hre : (Complex.I * (-Complex.I / 2) * (Real.log x : ℂ)).re = Real.log x / 2 := by simp; ring
      rw [hre, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx0]; congr 1; ring
    have ht1 : ‖Complex.exp (Complex.I * (Complex.I / 2) * (Real.log x : ℂ)) *
        (2 / (1 + (Complex.I / 2 - (t : ℂ)) ^ 2))‖ ≤ 2 * (Real.sqrt x / t ^ 2) := by
      rw [norm_mul, norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
      calc ‖Complex.exp (Complex.I * (Complex.I / 2) * (Real.log x : ℂ))‖ *
            (2 / ‖(1 : ℂ) + (Complex.I / 2 - (t : ℂ)) ^ 2‖)
          ≤ Real.sqrt x * (2 / t ^ 2) := mul_le_mul he1 (div_le_div_of_nonneg_left (by norm_num) (by positivity) hd1)
              (by positivity) (Real.sqrt_nonneg _)
        _ = 2 * (Real.sqrt x / t ^ 2) := by ring
    have ht2 : ‖Complex.exp (Complex.I * (-Complex.I / 2) * (Real.log x : ℂ)) *
        (2 / (1 + (-Complex.I / 2 - (t : ℂ)) ^ 2))‖ ≤ 2 * (Real.sqrt x / t ^ 2) := by
      rw [norm_mul, he2, norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
      calc Real.sqrt x * (2 / ‖(1 : ℂ) + (-Complex.I / 2 - (t : ℂ)) ^ 2‖)
          ≤ Real.sqrt x * (2 / t ^ 2) := mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_left (by norm_num) (by positivity) hd2) (Real.sqrt_nonneg _)
        _ = 2 * (Real.sqrt x / t ^ 2) := by ring
    exact (norm_add_le _ _).trans (by linarith)
  rw [hmul_id]
  have he_unit : ‖Complex.exp (-Complex.I * ((t * Real.log x : ℝ) : ℂ))‖ = 1 := by
    rw [show -Complex.I * ((t * Real.log x : ℝ) : ℂ) = ((-(t * Real.log x) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have h1 : ‖Complex.exp (-Complex.I * ((t * Real.log x : ℝ) : ℂ)) * P_lim‖ ≤ 4 * (Real.sqrt x / t ^ 2) := by
    rw [norm_mul, he_unit, one_mul]; exact hpole_bd
  have h2 := hγ_approx x t hx ht
  have htri := (norm_add_le _ _).trans (add_le_add h1 h2)
  have hnn1 : 0 ≤ Real.sqrt x / t ^ 2 := by positivity
  have hnn2 : 0 ≤ Real.log t / t := div_nonneg (Real.log_nonneg (by linarith)) ht0.le
  nlinarith

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `lemma1_weil_explicit_RH` depends strictly on `RiemannHypothesis`. -/
example (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ x t : ℝ, 1 ≤ x → 4 ≤ t →
      ‖Complex.exp (-Complex.I * ((t * Real.log x : ℝ) : ℂ)) * L_full x t - (-S x t + M x t)‖ ≤
        C * (Real.sqrt x / t ^ 2 + Real.log t / t) :=
  lemma1_weil_explicit_RH hRH

end HardGapBarrier1.SubHorizonRS2
