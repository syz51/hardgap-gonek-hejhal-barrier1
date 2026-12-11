/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
/-
Section (`standalone formalization`): Dyadic Pair-Correlation Explicit Formula — Part 2c.
Pure-Mathlib Lean 4 (`v4.36.0`), zero `sorry`, zero custom axioms.

Defines the archimedean + negative-frequency prime term `M(x, t) = x⁻¹ (log(t/(2π)) - G_prime(t))`
and evaluates the Gamma integral in the Weil explicit formula:
- `G_prime`, `M`, `G_prime_abs_summable`, `G_prime_summable`, `G_prime_norm_le`, `continuous_G_prime`, `continuousOn_M`
- `integral_lorentzian_cexp`: `∫_ℝ (2 / (1 + v²)) e^{i v log x} dv = 2π x⁻¹` via `Zeta23.EF.paper_inversion`
- `mu_abs_bound`: `|Zeta23.mu r| ≤ C log(|r| + 3)`
- `gamma_integral_approx`: `‖∫_ℝ (2/(1+v²)) e^{iv log x} μ(t+v) dv - x⁻¹ log(t/(2π))‖ ≤ C log t / t`
-/
import HardGapBarrier1.SubHorizonRS2.T2B_DyadicExplicitPart2b
import FormalMath.Zeta23.GammaFacts.Complete

set_option autoImplicit false

namespace HardGapBarrier1.SubHorizonRS2

open Complex MeasureTheory Filter Topology Set
open scoped Real ArithmeticFunction Pointwise FourierTransform

noncomputable section

/-! ## 1. Negative-Frequency Prime Sum `G_prime` and Archimedean Term `M` -/

/-- Negative-frequency prime series `G_prime(t) = ∑_{n ≥ 1} Λ(n) n^{-3/2} e^{i t log n}`. -/
def G_prime (t : ℝ) : ℂ :=
  ∑' n : ℕ, ((Λ n / (n : ℝ) ^ ((3 : ℝ) / 2) : ℝ) : ℂ) *
    Complex.exp (Complex.I * ((t * Real.log n : ℝ) : ℂ))

/-- Combined archimedean + negative-frequency prime term
`M(x, t) = x⁻¹ · (log(t / (2π)) - G_prime(t))`. -/
def M (x t : ℝ) : ℂ :=
  (x⁻¹ : ℂ) * ((Real.log (t / (2 * Real.pi)) : ℂ) - G_prime t)

lemma G_prime_abs_summable :
    Summable (fun n : ℕ => Λ n / (n : ℝ) ^ ((3 : ℝ) / 2)) := by
  have hbase : Summable (fun n : ℕ => (4 : ℝ) * ((n : ℝ) ^ ((5 : ℝ) / 4))⁻¹) :=
    (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < (5 : ℝ) / 4)).mul_left 4
  refine hbase.of_nonneg_of_le (fun n => div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)) fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
    have hlog : Real.log (n : ℝ) ≤ 4 * (n : ℝ) ^ ((1 : ℝ) / 4) := by
      have hl := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn ((1 : ℝ) / 4))
      rw [Real.log_rpow hn] at hl; linarith [Real.rpow_nonneg hn.le ((1 : ℝ) / 4)]
    have hΛ : Λ n ≤ 4 * (n : ℝ) ^ ((1 : ℝ) / 4) := ArithmeticFunction.vonMangoldt_le_log.trans hlog
    have hpow : (n : ℝ) ^ ((1 : ℝ) / 4) / (n : ℝ) ^ ((3 : ℝ) / 2) = ((n : ℝ) ^ ((5 : ℝ) / 4))⁻¹ := by
      rw [← Real.rpow_sub hn, show (1 : ℝ) / 4 - (3 : ℝ) / 2 = -((5 : ℝ) / 4) by norm_num, Real.rpow_neg hn.le]
    calc Λ n / (n : ℝ) ^ ((3 : ℝ) / 2)
        ≤ (4 * (n : ℝ) ^ ((1 : ℝ) / 4)) / (n : ℝ) ^ ((3 : ℝ) / 2) := div_le_div_of_nonneg_right hΛ (by positivity)
      _ = 4 * ((n : ℝ) ^ ((1 : ℝ) / 4) / (n : ℝ) ^ ((3 : ℝ) / 2)) := by ring
      _ = 4 * ((n : ℝ) ^ ((5 : ℝ) / 4))⁻¹ := by rw [hpow]

private lemma G_prime_term_norm (t : ℝ) (n : ℕ) :
    ‖((Λ n / (n : ℝ) ^ ((3 : ℝ) / 2) : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((t * Real.log n : ℝ) : ℂ))‖ = Λ n / (n : ℝ) ^ ((3 : ℝ) / 2) := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)),
    show Complex.I * ((t * Real.log n : ℝ) : ℂ) = ((t * Real.log n : ℝ) : ℂ) * Complex.I by ring,
    Complex.norm_exp_ofReal_mul_I, mul_one]

lemma G_prime_summable (t : ℝ) :
    Summable (fun n : ℕ => ((Λ n / (n : ℝ) ^ ((3 : ℝ) / 2) : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((t * Real.log n : ℝ) : ℂ))) :=
  Summable.of_norm (G_prime_abs_summable.congr fun n => (G_prime_term_norm t n).symm)

lemma G_prime_norm_le : ∃ G₀ : ℝ, 0 < G₀ ∧ ∀ t : ℝ, ‖G_prime t‖ ≤ G₀ := by
  refine ⟨(∑' n : ℕ, Λ n / (n : ℝ) ^ ((3 : ℝ) / 2)) + 1,
    add_pos_of_nonneg_of_pos (tsum_nonneg fun _ => div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)) one_pos,
    fun t => ?_⟩
  have hle : ‖G_prime t‖ ≤ ∑' n : ℕ, Λ n / (n : ℝ) ^ ((3 : ℝ) / 2) :=
    (norm_tsum_le_tsum_norm (G_prime_summable t).norm).trans
      (le_of_eq (by congr 1; ext n; exact G_prime_term_norm t n))
  linarith

lemma continuous_G_prime : Continuous G_prime := by
  unfold G_prime
  exact continuous_tsum (fun n => continuous_const.mul (Complex.continuous_exp.comp
    (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)))))
    G_prime_abs_summable fun n t => (G_prime_term_norm t n).le

lemma continuousOn_M (x : ℝ) : ContinuousOn (fun t : ℝ => M x t) (Ioi 0) := by
  unfold M
  refine continuousOn_const.mul ((Complex.continuous_ofReal.comp_continuousOn ?_).sub continuous_G_prime.continuousOn)
  exact ContinuousOn.log (continuousOn_id.div_const _) fun t ht => div_ne_zero (mem_Ioi.mp ht).ne' (by positivity)

/-! ## 2. Exact Lorentzian Fourier Integral & `mu` Growth Bound -/

/-- Exact Lorentzian inverse Fourier integral: for `x ≥ 1`,
`∫_ℝ (2 / (1 + v²)) · exp(i v log x) dv = 2π x⁻¹`. -/
lemma integral_lorentzian_cexp {x : ℝ} (hx : 1 ≤ x) :
    ∫ v : ℝ, ((2 : ℂ) / (((1 + v ^ 2 : ℝ) : ℂ))) * Complex.exp (Complex.I * (v : ℂ) * (Real.log x : ℂ)) =
      ((2 * Real.pi : ℝ) : ℂ) * (x⁻¹ : ℂ) := by
  obtain ⟨C_F, hCF, hF_bd⟩ := paperFT_fApprox_uniform_bound
  have hinv_m : ∀ m : ℕ, (fApprox m (-Real.log x) : ℂ) =
      (1 / (2 * Real.pi) : ℂ) * ∫ v : ℝ, Zeta23.paperFT (fun u : ℝ => (fApprox m u : ℂ)) (v : ℂ) *
        Complex.exp (Complex.I * (v : ℂ) * (Real.log x : ℂ)) := by
    intro m
    let km : ℝ → ℂ := fun u => (fApprox m u : ℂ)
    have hkc : Continuous km := Complex.continuous_ofReal.comp (fApprox_contDiff m).continuous
    have hki : Integrable km := hkc.integrable_of_hasCompactSupport
      ((fApprox_hasCompactSupport m).comp_left Complex.ofReal_zero)
    have hFk : Integrable (𝓕 km) := by
      have hdom : Integrable (fun ξ : ℝ => C_F * (1 + ξ ^ 2)⁻¹) := integrable_inv_one_add_sq.const_mul C_F
      have hcontF : Continuous (𝓕 km) := VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner hki
      refine hdom.mono' hcontF.aestronglyMeasurable (Eventually.of_forall fun ξ => ?_)
      have heq : (𝓕 km) ξ = Zeta23.paperFT km ((-(2 * Real.pi * ξ) : ℝ) : ℂ) := by
        have := Zeta23.EF.paperFT_ofReal_eq_fourier km (-(2 * Real.pi * ξ))
        have hdiv : -(-(2 * Real.pi * ξ)) / (2 * Real.pi) = ξ := by field_simp [Real.pi_ne_zero]
        rw [hdiv] at this; exact this.symm
      rw [heq]
      refine (hF_bd m (-(2 * Real.pi * ξ))).trans ?_
      rw [div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) ?_) hCF.le
      have h2pi : (1 : ℝ) ≤ (2 * Real.pi) ^ 2 := by nlinarith [Real.pi_gt_three]
      rw [show (-(2 * Real.pi * ξ)) ^ 2 = (2 * Real.pi) ^ 2 * ξ ^ 2 by ring]; nlinarith [sq_nonneg ξ]
    have hpi := Zeta23.EF.paper_inversion hkc hki hFk (-Real.log x)
    have hcoeff : (1 / (2 * (Real.pi : ℂ))) = (1 / (2 * Real.pi) : ℂ) := rfl
    refine hpi.trans (congrArg₂ (· * ·) hcoeff (integral_congr_ae (Eventually.of_forall fun v => ?_)))
    exact congrArg (fun z => Zeta23.paperFT km (v : ℂ) * Complex.exp z) (by push_cast; ring)
  have hlhs : Tendsto (fun m : ℕ => (fApprox m (-Real.log x) : ℂ)) atTop (𝓝 (x⁻¹ : ℂ)) := by
    have hlog0 : 0 ≤ Real.log x := Real.log_nonneg hx
    have hexp : Real.exp (-|-Real.log x|) = x⁻¹ := by
      rw [abs_neg, abs_of_nonneg hlog0, Real.exp_neg, Real.exp_log (by linarith)]
    rw [← Complex.ofReal_inv, ← hexp]
    exact (Complex.continuous_ofReal.tendsto _).comp (fApprox_tendsto (-Real.log x))
  have hrhs : Tendsto (fun m : ℕ => (1 / (2 * Real.pi) : ℂ) *
        ∫ v : ℝ, Zeta23.paperFT (fun u : ℝ => (fApprox m u : ℂ)) (v : ℂ) *
          Complex.exp (Complex.I * (v : ℂ) * (Real.log x : ℂ))) atTop
      (𝓝 ((1 / (2 * Real.pi) : ℂ) * ∫ v : ℝ, ((2 : ℂ) / (((1 + v ^ 2 : ℝ) : ℂ))) *
        Complex.exp (Complex.I * (v : ℂ) * (Real.log x : ℂ)))) := by
    refine tendsto_const_nhds.mul ?_
    refine tendsto_integral_of_dominated_convergence (fun v => C_F * (1 + v ^ 2)⁻¹) ?_
      (integrable_inv_one_add_sq.const_mul C_F) ?_ ?_
    · intro m
      have hkm : Integrable (fun u : ℝ => (fApprox m u : ℂ)) :=
        (Complex.continuous_ofReal.comp (fApprox_contDiff m).continuous).integrable_of_hasCompactSupport
          ((fApprox_hasCompactSupport m).comp_left Complex.ofReal_zero)
      have hcont_ft : Continuous (fun v : ℝ => Zeta23.paperFT (fun u : ℝ => (fApprox m u : ℂ)) (v : ℂ)) := by
        have hF : Continuous (𝓕 (fun u : ℝ => (fApprox m u : ℂ))) :=
          VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner hkm
        have heq : (fun v : ℝ => Zeta23.paperFT (fun u : ℝ => (fApprox m u : ℂ)) (v : ℂ)) =
            fun v => (𝓕 (fun u : ℝ => (fApprox m u : ℂ))) (-v / (2 * Real.pi)) := by
          ext v; exact Zeta23.EF.paperFT_ofReal_eq_fourier _ v
        rw [heq]; exact hF.comp (continuous_neg.div_const _)
      exact (hcont_ft.mul (Complex.continuous_exp.comp
        ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const))).aestronglyMeasurable
    · intro m; refine Eventually.of_forall fun v => ?_
      rw [norm_mul, show Complex.I * (v : ℂ) * (Real.log x : ℂ) = ((v * Real.log x : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one, ← div_eq_mul_inv]
      exact hF_bd m v
    · refine Eventually.of_forall fun v => ?_
      have ht := paperFT_fApprox_tendsto (z := (v : ℂ)) (by simp)
      have heq : (2 : ℂ) / (1 + (v : ℂ) ^ 2) = (2 : ℂ) / (((1 + v ^ 2 : ℝ) : ℂ)) := by push_cast; rfl
      rw [heq] at ht; exact ht.mul tendsto_const_nhds
  set I_lor : ℂ := ∫ v : ℝ, ((2 : ℂ) / (((1 + v ^ 2 : ℝ) : ℂ))) * Complex.exp (Complex.I * (v : ℂ) * (Real.log x : ℂ))
  have heq : (x⁻¹ : ℂ) = (1 / (2 * Real.pi) : ℂ) * I_lor :=
    tendsto_nhds_unique hlhs (hrhs.congr fun m => (hinv_m m).symm)
  have h2pi_ne : (2 : ℂ) * (Real.pi : ℂ) ≠ 0 := mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  calc I_lor = ((2 * Real.pi : ℝ) : ℂ) * ((1 / (2 * Real.pi) : ℂ) * I_lor) := by push_cast; field_simp [h2pi_ne]
    _ = ((2 * Real.pi : ℝ) : ℂ) * (x⁻¹ : ℂ) := by rw [← heq]

/-- Global logarithmic bound on `Zeta23.mu r`: `∃ C > 0, ∀ r, |Zeta23.mu r| ≤ C * log(|r| + 3)`. -/
lemma mu_abs_bound : ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, |Zeta23.mu r| ≤ C * Real.log (|r| + 3) := by
  have hg := Zeta23.gammaFacts
  obtain ⟨C_s, hst⟩ := hg.stirling
  refine ⟨max (max 1 |Zeta23.mu 1|) (1 / (2 * Real.pi) + |Real.log (2 * Real.pi)| / (2 * Real.pi) + |C_s| + 1),
    lt_of_lt_of_le one_pos (le_trans (le_max_left _ _) (le_max_left _ _)), fun r => ?_⟩
  have hlog3 : (1 : ℝ) ≤ Real.log (|r| + 3) := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9, abs_nonneg r])
  rcases le_or_gt |r| 1 with hr | hr
  · have hmu_eq : Zeta23.mu r = Zeta23.mu |r| := by
      rcases le_or_gt 0 r with h0 | h0
      · rw [abs_of_nonneg h0]
      · rw [abs_of_neg h0, hg.even]
    have hlo : -1 ≤ Zeta23.mu |r| := le_trans hg.neg_one_lt_mu_zero.le (hg.mu_zero_le |r|)
    have hhi : Zeta23.mu |r| ≤ Zeta23.mu 1 := hg.monotoneOn (abs_nonneg r) (by norm_num : (0 : ℝ) ≤ 1) hr
    have hab : |Zeta23.mu r| ≤ max 1 |Zeta23.mu 1| := by
      rw [hmu_eq, abs_le]; constructor
      · linarith [le_max_left (1 : ℝ) |Zeta23.mu 1|]
      · exact hhi.trans ((le_abs_self _).trans (le_max_right _ _))
    have h1 : max 1 |Zeta23.mu 1| ≤ max (max 1 |Zeta23.mu 1|)
        (1 / (2 * Real.pi) + |Real.log (2 * Real.pi)| / (2 * Real.pi) + |C_s| + 1) := le_max_left _ _
    nlinarith [le_max_left (1 : ℝ) |Zeta23.mu 1|]
  · have hst' := hst r hr.le
    have hlog_div : |Real.log (|r| / (2 * Real.pi))| ≤ Real.log (|r| + 3) + |Real.log (2 * Real.pi)| := by
      rw [Real.log_div (by linarith) (by positivity)]
      have h1 : abs (Real.log |r|) = Real.log |r| := abs_of_nonneg (Real.log_nonneg hr.le)
      have h2 : Real.log |r| ≤ Real.log (|r| + 3) := Real.log_le_log (by linarith) (by linarith)
      linarith [abs_sub (Real.log |r|) (Real.log (2 * Real.pi))]
    have hr2 : 1 ≤ r ^ 2 := by rw [← sq_abs]; nlinarith
    have hcs : C_s / r ^ 2 ≤ |C_s| := (div_le_div_of_nonneg_right (le_abs_self C_s) (sq_nonneg r)).trans
      (div_le_self (abs_nonneg C_s) hr2)
    have hmu : |Zeta23.mu r| ≤ (1 / (2 * Real.pi)) * (Real.log (|r| + 3) + |Real.log (2 * Real.pi)|) + |C_s| := by
      have htri : |Zeta23.mu r| ≤ |Zeta23.mu r - (1 / (2 * Real.pi)) * Real.log (|r| / (2 * Real.pi))| +
          |(1 / (2 * Real.pi)) * Real.log (|r| / (2 * Real.pi))| := by
        simpa [sub_add_cancel] using abs_add_le (Zeta23.mu r - (1 / (2 * Real.pi)) * Real.log (|r| / (2 * Real.pi)))
          ((1 / (2 * Real.pi)) * Real.log (|r| / (2 * Real.pi)))
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * Real.pi))] at htri
      have h3 := mul_le_mul_of_nonneg_left hlog_div (by positivity : (0 : ℝ) ≤ 1 / (2 * Real.pi))
      linarith
    have hC2 : 1 / (2 * Real.pi) + |Real.log (2 * Real.pi)| / (2 * Real.pi) + |C_s| + 1 ≤
        max (max 1 |Zeta23.mu 1|) (1 / (2 * Real.pi) + |Real.log (2 * Real.pi)| / (2 * Real.pi) + |C_s| + 1) := le_max_right _ _
    have hring : (1 / (2 * Real.pi)) * (Real.log (|r| + 3) + |Real.log (2 * Real.pi)|) + |C_s| ≤
        (1 / (2 * Real.pi) + |Real.log (2 * Real.pi)| / (2 * Real.pi) + |C_s| + 1) * Real.log (|r| + 3) := by
      nlinarith [show 0 ≤ |Real.log (2 * Real.pi)| / (2 * Real.pi) by positivity, abs_nonneg C_s,
        show (1 / (2 * Real.pi)) * |Real.log (2 * Real.pi)| = |Real.log (2 * Real.pi)| / (2 * Real.pi) by ring]
    exact hmu.trans (hring.trans (mul_le_mul_of_nonneg_right hC2 (by linarith)))

/-- Integrability of `(1 + v²)^{-3/4}` on `ℝ`. -/
lemma integrable_one_add_sq_rpow_neg34 : Integrable (fun v : ℝ => (1 + v ^ 2) ^ (-((3 : ℝ) / 4))) := by
  have hIoi : IntegrableOn (fun v : ℝ => (1 + v ^ 2) ^ (-((3 : ℝ) / 4))) (Ioi 1) := by
    have hrp := integrableOn_Ioi_rpow_of_lt (by norm_num : -((3 : ℝ) / 2) < -1) zero_lt_one
    have hc : Continuous (fun v : ℝ => (1 + v ^ 2) ^ (-((3 : ℝ) / 4))) :=
      (continuous_const.add (continuous_id.pow 2)).rpow_const fun v => Or.inl (ne_of_gt (add_pos_of_pos_of_nonneg one_pos (sq_nonneg v)))
    refine hrp.mono' hc.aestronglyMeasurable (ae_restrict_of_forall_mem measurableSet_Ioi fun v hv => ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
    have hv1 : (1 : ℝ) < v := mem_Ioi.mp hv
    have h1 : (v ^ 2) ^ (-((3 : ℝ) / 4)) = v ^ (-((3 : ℝ) / 2)) := by
      rw [← Real.rpow_natCast v 2, ← Real.rpow_mul (by linarith)]; norm_num
    rw [← h1]; exact Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith) (by norm_num)
  have hIic : IntegrableOn (fun v : ℝ => (1 + v ^ 2) ^ (-((3 : ℝ) / 4))) (Iio (-1)) := by
    have hc := hIoi.comp_neg
    have hset : -(Ioi (1 : ℝ)) = Iio (-1 : ℝ) := by ext v; simp
    rw [hset] at hc; exact hc.congr_fun (fun v _ => by simp) measurableSet_Iio
  have hmid : IntegrableOn (fun v : ℝ => (1 + v ^ 2) ^ (-((3 : ℝ) / 4))) (Icc (-1) 1) :=
    ((continuous_const.add (continuous_id.pow 2)).rpow_const
      fun v => Or.inl (ne_of_gt (add_pos_of_pos_of_nonneg one_pos (sq_nonneg v)))).continuousOn.integrableOn_Icc
  rw [← integrableOn_univ, show (univ : Set ℝ) = (Iio (-1) ∪ Icc (-1) 1) ∪ Ioi 1 by
    ext v; simp only [mem_univ, mem_union, mem_Iio, mem_Icc, mem_Ioi, true_iff]
    rcases lt_or_ge v (-1) with h1 | h1
    · exact Or.inl (Or.inl h1)
    · rcases le_or_gt v 1 with h2 | h2
      · exact Or.inl (Or.inr ⟨h1, h2⟩)
      · exact Or.inr h2]
  exact (hIic.union hmid).union hIoi

/-- Pointwise bound `log(|t + v| + 3) / (1 + v²) ≤ log(2*(|t| + 3)) / (1 + v²) + 4 * (1 + v²)^{-3/4}`. -/
lemma log_add_div_one_add_sq_le (t v : ℝ) :
    Real.log (|t + v| + 3) / (1 + v ^ 2) ≤
      Real.log (2 * (|t| + 3)) * (1 + v ^ 2)⁻¹ + 4 * (1 + v ^ 2) ^ (-((3 : ℝ) / 4)) := by
  have h1v : |t + v| + 3 ≤ 2 * (|t| + 3) * (1 + v ^ 2) := by
    have htri := abs_add_le t v
    have hsq : |v| ≤ 1 + v ^ 2 := by nlinarith [sq_abs v, sq_nonneg (|v| - 1)]
    nlinarith [abs_nonneg t, sq_nonneg v]
  have hlog_le : Real.log (|t + v| + 3) ≤ Real.log (2 * (|t| + 3)) + 4 * (1 + v ^ 2) ^ ((1 : ℝ) / 4) := by
    have h1 := (Real.log_le_log (by positivity) h1v).trans_eq (Real.log_mul (by positivity) (by positivity))
    have h2 : Real.log (1 + v ^ 2) ≤ 4 * (1 + v ^ 2) ^ ((1 : ℝ) / 4) := by
      have hl := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < 1 + v ^ 2) ((1 : ℝ) / 4))
      rw [Real.log_rpow (by positivity)] at hl
      linarith [Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 1 + v ^ 2) ((1 : ℝ) / 4)]
    linarith
  have hpow : (1 + v ^ 2) ^ ((1 : ℝ) / 4) / (1 + v ^ 2) = (1 + v ^ 2) ^ (-((3 : ℝ) / 4)) := by
    conv_lhs => rhs; rw [← Real.rpow_one (1 + v ^ 2)]
    rw [← Real.rpow_sub (by positivity)]; norm_num
  calc Real.log (|t + v| + 3) / (1 + v ^ 2)
      ≤ (Real.log (2 * (|t| + 3)) + 4 * (1 + v ^ 2) ^ ((1 : ℝ) / 4)) / (1 + v ^ 2) :=
        div_le_div_of_nonneg_right hlog_le (by positivity)
    _ = Real.log (2 * (|t| + 3)) * (1 + v ^ 2)⁻¹ + 4 * ((1 + v ^ 2) ^ ((1 : ℝ) / 4) / (1 + v ^ 2)) := by
        rw [div_eq_mul_inv]; ring
    _ = Real.log (2 * (|t| + 3)) * (1 + v ^ 2)⁻¹ + 4 * (1 + v ^ 2) ^ (-((3 : ℝ) / 4)) := by rw [hpow]

/-! ## 3. Gamma Integral Asymptotic (`gamma_integral_approx`) -/

/-- Elementary near-zone integral: `∫ v in Icc (-a) a, |v| / (1 + v²) ≤ log(1 + a²)` for `a ≥ 0`. -/
private lemma integral_abs_div_one_add_sq_Icc {a : ℝ} (ha : 0 ≤ a) :
    ∫ v in Icc (-a) a, |v| / (1 + v ^ 2) = Real.log (1 + a ^ 2) := by
  have hden : ∀ v : ℝ, (1 : ℝ) + v ^ 2 ≠ 0 := fun v => ne_of_gt (add_pos_of_pos_of_nonneg one_pos (sq_nonneg v))
  have hc : Continuous (fun v : ℝ => |v| / (1 + v ^ 2)) :=
    continuous_abs.div (continuous_const.add (continuous_id.pow 2)) hden
  rw [← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le (by linarith : -a ≤ a),
    ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (-a) 0) (hc.intervalIntegrable 0 a)]
  have hpos : ∫ v in (0 : ℝ)..a, |v| / (1 + v ^ 2) = (1 / 2) * Real.log (1 + a ^ 2) := by
    have hcongr : ∫ v in (0 : ℝ)..a, |v| / (1 + v ^ 2) = ∫ v in (0 : ℝ)..a, v / (1 + v ^ 2) := by
      refine intervalIntegral.integral_congr fun v hv => ?_
      rw [uIcc_of_le ha] at hv; rw [abs_of_nonneg hv.1]
    rw [hcongr]
    have hd : ∀ v ∈ uIcc (0 : ℝ) a, HasDerivAt (fun u : ℝ => (1 / 2 : ℝ) * Real.log (1 + u ^ 2)) (v / (1 + v ^ 2)) v := by
      intro v _
      have h1 : HasDerivAt (fun u : ℝ => 1 + u ^ 2) (2 * v) v := by simpa using (hasDerivAt_pow 2 v).const_add 1
      have h2 := (h1.log (hden v)).const_mul (1 / 2 : ℝ)
      convert h2 using 1; ring
    have hint : IntervalIntegrable (fun v : ℝ => v / (1 + v ^ 2)) volume 0 a :=
      (continuous_id.div (continuous_const.add (continuous_id.pow 2)) hden).intervalIntegrable 0 a
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]; simp
  have hneg : ∫ v in (-a)..(0 : ℝ), |v| / (1 + v ^ 2) = ∫ v in (0 : ℝ)..a, |v| / (1 + v ^ 2) := by
    have := intervalIntegral.integral_comp_neg (f := fun v : ℝ => |v| / (1 + v ^ 2)) (a := -a) (b := 0)
    simpa [abs_neg, neg_sq] using this
  linarith

/-- Near-zone (`|v| ≤ t/2`) bound for the Gamma remainder integrand. -/
private lemma gamma_near_bound {C_s t : ℝ} (ht : 4 ≤ t)
    (hst : ∀ τ : ℝ, 1 ≤ |τ| → |Zeta23.mu τ - (1 / (2 * Real.pi)) * Real.log (|τ| / (2 * Real.pi))| ≤ C_s / τ ^ 2)
    (hg_int : Integrable (fun v : ℝ => (2 / (1 + v ^ 2)) *
      |Zeta23.mu (t + v) - (1 / (2 * Real.pi)) * Real.log (t / (2 * Real.pi))|)) :
    ∫ v in Icc (-(t / 2)) (t / 2), (2 / (1 + v ^ 2)) *
      |Zeta23.mu (t + v) - (1 / (2 * Real.pi)) * Real.log (t / (2 * Real.pi))| ≤
      (8 * Real.pi * (|C_s| + 1) + 16 / Real.pi) * (Real.log t / t) := by
  set A_s : ℝ := |C_s| + 1
  have ht0 : 0 < t := by linarith
  have hlogt : (1 : ℝ) ≤ Real.log t := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hden : ∀ v : ℝ, (1 : ℝ) + v ^ 2 ≠ 0 := fun v => ne_of_gt (add_pos_of_pos_of_nonneg one_pos (sq_nonneg v))
  have hpt : ∀ v ∈ Icc (-(t / 2)) (t / 2), (2 / (1 + v ^ 2)) *
      |Zeta23.mu (t + v) - (1 / (2 * Real.pi)) * Real.log (t / (2 * Real.pi))| ≤
      (8 * A_s / t ^ 2) * (1 + v ^ 2)⁻¹ + (2 / (Real.pi * t)) * (|v| / (1 + v ^ 2)) := by
    intro v hv
    have htv_lo : t / 2 ≤ t + v := by linarith [hv.1]
    have htv_pos : 0 < t + v := by linarith
    have hst' := hst (t + v) (by rw [abs_of_pos htv_pos]; linarith)
    rw [abs_of_pos htv_pos] at hst'
    have hcs : C_s / (t + v) ^ 2 ≤ 4 * A_s / t ^ 2 := by
      have h1 : (t / 2) ^ 2 ≤ (t + v) ^ 2 := by nlinarith
      calc C_s / (t + v) ^ 2 ≤ A_s / (t + v) ^ 2 := div_le_div_of_nonneg_right (by dsimp only [A_s]; linarith [le_abs_self C_s]) (sq_nonneg _)
        _ ≤ A_s / (t / 2) ^ 2 := div_le_div_of_nonneg_left (by dsimp only [A_s]; positivity) (by positivity) h1
        _ = 4 * A_s / t ^ 2 := by ring
    have hlog_diff : |Real.log ((t + v) / (2 * Real.pi)) - Real.log (t / (2 * Real.pi))| ≤ 2 * |v| / t := by
      have hq : (t + v) / (2 * Real.pi) / (t / (2 * Real.pi)) = 1 + v / t := by field_simp [ht0.ne', Real.pi_ne_zero]
      rw [← Real.log_div (div_ne_zero htv_pos.ne' (by positivity)) (by positivity), hq, abs_le]
      have hu1 : (1 / 2 : ℝ) ≤ 1 + v / t := by
        have : -(1 / 2 : ℝ) ≤ v / t := by rw [le_div_iff₀ ht0]; linarith [hv.1]
        linarith
      constructor
      · have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr (by linarith : (0 : ℝ) < 1 + v / t))
        rw [Real.log_inv] at hl
        have hsub : (1 + v / t)⁻¹ - 1 = -(v / t) / (1 + v / t) := by
          have hne : 1 + v / t ≠ 0 := by linarith
          field_simp [hne]; ring
        rw [hsub] at hl
        have hbd : -(v / t) / (1 + v / t) ≤ 2 * |v| / t := by
          rw [div_le_div_iff₀ (by linarith) ht0]
          have hnv : -v ≤ |v| := neg_le_abs v
          have : -(v / t) * t = -v := by field_simp [ht0.ne']
          nlinarith [abs_nonneg v]
        linarith
      · have hl := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + v / t)
        have : v / t ≤ 2 * |v| / t := div_le_div_of_nonneg_right (by linarith [le_abs_self v, abs_nonneg v]) ht0.le
        linarith
    have hE : |Zeta23.mu (t + v) - (1 / (2 * Real.pi)) * Real.log (t / (2 * Real.pi))| ≤
        4 * A_s / t ^ 2 + |v| / (Real.pi * t) := by
      have htri := abs_sub_le (Zeta23.mu (t + v)) ((1 / (2 * Real.pi)) * Real.log ((t + v) / (2 * Real.pi)))
        ((1 / (2 * Real.pi)) * Real.log (t / (2 * Real.pi)))
      have hdiff_mul : |(1 / (2 * Real.pi)) * Real.log ((t + v) / (2 * Real.pi)) -
          (1 / (2 * Real.pi)) * Real.log (t / (2 * Real.pi))| ≤ |v| / (Real.pi * t) := by
        rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * Real.pi))]
        calc (1 / (2 * Real.pi)) * |Real.log ((t + v) / (2 * Real.pi)) - Real.log (t / (2 * Real.pi))|
            ≤ (1 / (2 * Real.pi)) * (2 * |v| / t) := mul_le_mul_of_nonneg_left hlog_diff (by positivity)
          _ = |v| / (Real.pi * t) := by field_simp [Real.pi_ne_zero, ht0.ne']
      linarith
    calc (2 / (1 + v ^ 2)) * |Zeta23.mu (t + v) - (1 / (2 * Real.pi)) * Real.log (t / (2 * Real.pi))|
        ≤ (2 / (1 + v ^ 2)) * (4 * A_s / t ^ 2 + |v| / (Real.pi * t)) := mul_le_mul_of_nonneg_left hE (by positivity)
      _ = (8 * A_s / t ^ 2) * (1 + v ^ 2)⁻¹ + (2 / (Real.pi * t)) * (|v| / (1 + v ^ 2)) := by rw [div_eq_mul_inv]; ring
  have hi1 : IntegrableOn (fun v : ℝ => (8 * A_s / t ^ 2) * (1 + v ^ 2)⁻¹) (Icc (-(t / 2)) (t / 2)) :=
    (integrable_inv_one_add_sq.const_mul _).integrableOn
  have hi2 : IntegrableOn (fun v : ℝ => (2 / (Real.pi * t)) * (|v| / (1 + v ^ 2))) (Icc (-(t / 2)) (t / 2)) :=
    ((continuous_const.mul (continuous_abs.div (continuous_const.add (continuous_id.pow 2)) hden)).continuousOn).integrableOn_Icc
  have hmono : ∫ v in Icc (-(t / 2)) (t / 2), (2 / (1 + v ^ 2)) *
        |Zeta23.mu (t + v) - (1 / (2 * Real.pi)) * Real.log (t / (2 * Real.pi))| ≤
      (8 * A_s / t ^ 2) * (∫ v in Icc (-(t / 2)) (t / 2), (1 + v ^ 2)⁻¹) +
      (2 / (Real.pi * t)) * Real.log (1 + (t / 2) ^ 2) := by
    calc _ ≤ ∫ v in Icc (-(t / 2)) (t / 2), ((8 * A_s / t ^ 2) * (1 + v ^ 2)⁻¹ + (2 / (Real.pi * t)) * (|v| / (1 + v ^ 2))) :=
          setIntegral_mono_on hg_int.integrableOn (hi1.add hi2) measurableSet_Icc hpt
      _ = (∫ v in Icc (-(t / 2)) (t / 2), (8 * A_s / t ^ 2) * (1 + v ^ 2)⁻¹) +
            (∫ v in Icc (-(t / 2)) (t / 2), (2 / (Real.pi * t)) * (|v| / (1 + v ^ 2))) := integral_add hi1 hi2
      _ = _ := by rw [integral_const_mul, integral_const_mul, integral_abs_div_one_add_sq_Icc (by linarith)]
  have hlor_le : ∫ v in Icc (-(t / 2)) (t / 2), (1 + v ^ 2)⁻¹ ≤ Real.pi :=
    (setIntegral_le_integral integrable_inv_one_add_sq (Eventually.of_forall fun _ => by positivity)).trans_eq integral_univ_inv_one_add_sq
  have hlog_sq : Real.log (1 + (t / 2) ^ 2) ≤ 4 * Real.log t := by
    have hT2 : 16 ≤ t ^ 2 := by nlinarith
    have hT3 : 64 ≤ t ^ 3 := by nlinarith
    calc Real.log (1 + (t / 2) ^ 2) ≤ Real.log (t ^ 4) := Real.log_le_log (by positivity) (by nlinarith)
      _ = 4 * Real.log t := by rw [Real.log_pow]; ring
  have h1 : (8 * A_s / t ^ 2) * ∫ v in Icc (-(t / 2)) (t / 2), (1 + v ^ 2)⁻¹ ≤ 8 * Real.pi * A_s * (Real.log t / t) := by
    have hA0 : 0 ≤ A_s := by dsimp only [A_s]; positivity
    calc (8 * A_s / t ^ 2) * ∫ v in Icc (-(t / 2)) (t / 2), (1 + v ^ 2)⁻¹
        ≤ (8 * A_s / t ^ 2) * Real.pi := mul_le_mul_of_nonneg_left hlor_le (by positivity)
      _ = (8 * Real.pi * A_s / t) * (1 / t) := by ring
      _ ≤ (8 * Real.pi * A_s / t) * Real.log t := mul_le_mul_of_nonneg_left
            (le_trans (div_le_one_of_le₀ (by linarith) ht0.le) hlogt) (by positivity)
      _ = 8 * Real.pi * A_s * (Real.log t / t) := by ring
  have h2 : (2 / (Real.pi * t)) * Real.log (1 + (t / 2) ^ 2) ≤ (16 / Real.pi) * (Real.log t / t) := by
    calc (2 / (Real.pi * t)) * Real.log (1 + (t / 2) ^ 2)
        ≤ (2 / (Real.pi * t)) * (4 * Real.log t) := mul_le_mul_of_nonneg_left hlog_sq (by positivity)
      _ = (8 / Real.pi) * (Real.log t / t) := by ring
      _ ≤ (16 / Real.pi) * (Real.log t / t) := mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right (by norm_num) Real.pi_pos.le) (by positivity)
  linarith

/-- Far-tail (`|v| > t/2`) bound for the Gamma remainder integrand. -/
private lemma gamma_tail_bound {C_μ t sgn : ℝ} (hCμ : 0 < C_μ) (ht : 4 ≤ t) (hsgn : |sgn| = 1)
    (hμ_bd : ∀ r : ℝ, |Zeta23.mu r| ≤ C_μ * Real.log (|r| + 3))
    (hg_int : Integrable (fun v : ℝ => (2 / (1 + v ^ 2)) *
      |Zeta23.mu (t + v) - (1 / (2 * Real.pi)) * Real.log (t / (2 * Real.pi))|)) :
    ∫ w in Ioi (t / 2), (2 / (1 + (sgn * w) ^ 2)) *
      |Zeta23.mu (t + sgn * w) - (1 / (2 * Real.pi)) * Real.log (t / (2 * Real.pi))| ≤
      64 * (C_μ + 1) * (Real.log t / t) := by
  have ht0 : 0 < t := by linarith
  have hlogt : (1 : ℝ) ≤ Real.log t := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hlog2pi : |Real.log (2 * Real.pi)| ≤ 2 := by
    rw [abs_le]; constructor
    · linarith [Real.log_nonneg (by linarith [Real.pi_gt_three] : (1 : ℝ) ≤ 2 * Real.pi)]
    · calc Real.log (2 * Real.pi) ≤ Real.log (Real.exp 2) := Real.log_le_log (by positivity) (by
            rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith [Real.exp_one_gt_d9, Real.pi_lt_d2])
        _ = 2 := Real.log_exp 2
  have hlogt2pi : |Real.log (t / (2 * Real.pi))| ≤ 3 * Real.log t := by
    rw [Real.log_div ht0.ne' (by positivity)]
    linarith [abs_sub (Real.log t) (Real.log (2 * Real.pi)), abs_of_pos (by linarith : 0 < Real.log t)]
  have hpt : ∀ w ∈ Ioi (t / 2), (2 / (1 + (sgn * w) ^ 2)) *
      |Zeta23.mu (t + sgn * w) - (1 / (2 * Real.pi)) * Real.log (t / (2 * Real.pi))| ≤
      ((16 * C_μ + 6) * Real.log t) * w ^ (-((2 : ℝ))) + (4 * C_μ / Real.sqrt t) * w ^ (-((3 : ℝ) / 2)) := by
    intro w hw; have hw0 : 0 < w := by linarith [mem_Ioi.mp hw]
    have hsw2 : (sgn * w) ^ 2 = w ^ 2 := by rw [mul_pow, ← sq_abs sgn, hsgn]; ring
    have h5w : |t + sgn * w| + 3 ≤ 5 * t * (w / t) := by
      have htri := abs_add_le t (sgn * w)
      rw [abs_mul, hsgn, one_mul, abs_of_pos ht0, abs_of_pos hw0] at htri
      have : 5 * t * (w / t) = 5 * w := by field_simp [ht0.ne']
      linarith [mem_Ioi.mp hw]
    have hlog5 : Real.log (|t + sgn * w| + 3) ≤ 4 * Real.log t + 2 * (w / t) ^ ((1 : ℝ) / 2) := by
      have h1 := (Real.log_le_log (by positivity) h5w).trans_eq (Real.log_mul (by positivity) (by positivity))
      have h5t : Real.log (5 * t) ≤ 4 * Real.log t := by
        have hT2 : 16 ≤ t ^ 2 := by nlinarith
        have hT3 : 64 ≤ t ^ 3 := by nlinarith
        calc Real.log (5 * t) ≤ Real.log (t ^ 4) := Real.log_le_log (by positivity) (by nlinarith)
          _ = 4 * Real.log t := by rw [Real.log_pow]; ring
      have hwt : Real.log (w / t) ≤ 2 * (w / t) ^ ((1 : ℝ) / 2) := by
        have hl := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < w / t) ((1 : ℝ) / 2))
        rw [Real.log_rpow (by positivity)] at hl; linarith [Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ w / t) ((1 : ℝ) / 2)]
      linarith
    have hE : |Zeta23.mu (t + sgn * w) - (1 / (2 * Real.pi)) * Real.log (t / (2 * Real.pi))| ≤
        (8 * C_μ + 3) * Real.log t + 2 * C_μ * (w / t) ^ ((1 : ℝ) / 2) := by
      have h1 := abs_sub (Zeta23.mu (t + sgn * w)) ((1 / (2 * Real.pi)) * Real.log (t / (2 * Real.pi)))
      have h2 := (hμ_bd (t + sgn * w)).trans (mul_le_mul_of_nonneg_left hlog5 hCμ.le)
      have h3 : |(1 / (2 * Real.pi)) * Real.log (t / (2 * Real.pi))| ≤ 3 * Real.log t := by
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * Real.pi))]
        have hinv1 : 1 / (2 * Real.pi) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [Real.pi_gt_three]
        nlinarith [abs_nonneg (Real.log (t / (2 * Real.pi)))]
      linarith [show 4 * C_μ * Real.log t ≤ 8 * C_μ * Real.log t by nlinarith]
    have h2v : 2 / (1 + (sgn * w) ^ 2) ≤ 2 * w ^ (-((2 : ℝ))) := by
      rw [hsw2, Real.rpow_neg hw0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
    have hpow32 : w ^ (-((2 : ℝ))) * (w / t) ^ ((1 : ℝ) / 2) = (1 / Real.sqrt t) * w ^ (-((3 : ℝ) / 2)) := by
      rw [Real.div_rpow hw0.le ht0.le, ← Real.sqrt_eq_rpow t, div_eq_mul_inv]
      have : w ^ (-((2 : ℝ))) * w ^ ((1 : ℝ) / 2) = w ^ (-((3 : ℝ) / 2)) := by rw [← Real.rpow_add hw0]; norm_num
      calc w ^ (-((2 : ℝ))) * (w ^ ((1 : ℝ) / 2) * (Real.sqrt t)⁻¹)
          = (Real.sqrt t)⁻¹ * (w ^ (-((2 : ℝ))) * w ^ ((1 : ℝ) / 2)) := by ring
        _ = (1 / Real.sqrt t) * w ^ (-((3 : ℝ) / 2)) := by rw [this, one_div]
    calc 2 / (1 + (sgn * w) ^ 2) * |Zeta23.mu (t + sgn * w) - (1 / (2 * Real.pi)) * Real.log (t / (2 * Real.pi))|
        ≤ (2 * w ^ (-((2 : ℝ)))) * ((8 * C_μ + 3) * Real.log t + 2 * C_μ * (w / t) ^ ((1 : ℝ) / 2)) :=
          mul_le_mul h2v hE (abs_nonneg _) (by positivity)
      _ = ((16 * C_μ + 6) * Real.log t) * w ^ (-((2 : ℝ))) + 4 * C_μ * (w ^ (-((2 : ℝ))) * (w / t) ^ ((1 : ℝ) / 2)) := by ring
      _ = ((16 * C_μ + 6) * Real.log t) * w ^ (-((2 : ℝ))) + (4 * C_μ / Real.sqrt t) * w ^ (-((3 : ℝ) / 2)) := by rw [hpow32]; ring
  have hi_g : IntegrableOn (fun w : ℝ => (2 / (1 + (sgn * w) ^ 2)) *
      |Zeta23.mu (t + sgn * w) - (1 / (2 * Real.pi)) * Real.log (t / (2 * Real.pi))|) (Ioi (t / 2)) := by
    have hsne : sgn ≠ 0 := fun h => by rw [h, abs_zero] at hsgn; norm_num at hsgn
    exact (hg_int.comp_mul_left' hsne).integrableOn
  have hi1 : IntegrableOn (fun w : ℝ => ((16 * C_μ + 6) * Real.log t) * w ^ (-((2 : ℝ)))) (Ioi (t / 2)) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : -(2 : ℝ) < -1) (by linarith)).const_mul _
  have hi2 : IntegrableOn (fun w : ℝ => (4 * C_μ / Real.sqrt t) * w ^ (-((3 : ℝ) / 2))) (Ioi (t / 2)) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : -((3 : ℝ) / 2) < -1) (by linarith)).const_mul _
  have heval1 : ∫ w in Ioi (t / 2), w ^ (-((2 : ℝ))) = 2 / t := by
    rw [integral_Ioi_rpow_of_lt (by norm_num : -(2 : ℝ) < -1) (by linarith)]
    norm_num; rw [Real.rpow_neg_one]; field_simp [ht0.ne']
  have heval2 : ∫ w in Ioi (t / 2), w ^ (-((3 : ℝ) / 2)) = 2 / Real.sqrt (t / 2) := by
    rw [integral_Ioi_rpow_of_lt (by norm_num : -((3 : ℝ) / 2) < -1) (by linarith)]
    have h1 : -((3 : ℝ) / 2) + 1 = -((1 : ℝ) / 2) := by norm_num
    rw [h1, Real.rpow_neg (by linarith), ← Real.sqrt_eq_rpow]; ring
  have hmono : ∫ w in Ioi (t / 2), (2 / (1 + (sgn * w) ^ 2)) *
        |Zeta23.mu (t + sgn * w) - (1 / (2 * Real.pi)) * Real.log (t / (2 * Real.pi))| ≤
      ((16 * C_μ + 6) * Real.log t) * (2 / t) + (4 * C_μ / Real.sqrt t) * (2 / Real.sqrt (t / 2)) := by
    calc _ ≤ ∫ w in Ioi (t / 2), (((16 * C_μ + 6) * Real.log t) * w ^ (-((2 : ℝ))) +
            (4 * C_μ / Real.sqrt t) * w ^ (-((3 : ℝ) / 2))) := setIntegral_mono_on hi_g (hi1.add hi2) measurableSet_Ioi hpt
      _ = (∫ w in Ioi (t / 2), ((16 * C_μ + 6) * Real.log t) * w ^ (-((2 : ℝ)))) +
            (∫ w in Ioi (t / 2), (4 * C_μ / Real.sqrt t) * w ^ (-((3 : ℝ) / 2))) := integral_add hi1 hi2
      _ = _ := by rw [integral_const_mul, integral_const_mul, heval1, heval2]
  have hsq_prod : (4 * C_μ / Real.sqrt t) * (2 / Real.sqrt (t / 2)) ≤ 16 * C_μ * (Real.log t / t) := by
    have hsq2 : Real.sqrt t * Real.sqrt (t / 2) = t / Real.sqrt 2 := by
      rw [← Real.sqrt_mul ht0.le, show t * (t / 2) = t ^ 2 / 2 by ring, Real.sqrt_div (sq_nonneg t), Real.sqrt_sq ht0.le]
    have hval : (4 * C_μ / Real.sqrt t) * (2 / Real.sqrt (t / 2)) = 8 * Real.sqrt 2 * C_μ / t := by
      have hne3 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      calc (4 * C_μ / Real.sqrt t) * (2 / Real.sqrt (t / 2)) = 8 * C_μ / (Real.sqrt t * Real.sqrt (t / 2)) := by ring
        _ = 8 * C_μ / (t / Real.sqrt 2) := by rw [hsq2]
        _ = 8 * Real.sqrt 2 * C_μ / t := by field_simp [ht0.ne', hne3]
    rw [hval]
    have hrt2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    calc 8 * Real.sqrt 2 * C_μ / t ≤ 16 * C_μ / t := div_le_div_of_nonneg_right (by nlinarith) ht0.le
      _ ≤ 16 * C_μ * (Real.log t / t) := by
          rw [show 16 * C_μ * (Real.log t / t) = (16 * C_μ / t) * Real.log t by ring]
          exact le_mul_of_one_le_right (by positivity) hlogt
  refine hmono.trans ?_
  have h1 : ((16 * C_μ + 6) * Real.log t) * (2 / t) = (32 * C_μ + 12) * (Real.log t / t) := by ring
  nlinarith [show 0 ≤ Real.log t / t by positivity]

/-- Gamma integral asymptotic: for `x ≥ 1` and `t ≥ 4`,
`‖∫_ℝ (2 / (1 + v²)) e^{i v log x} μ(t + v) dv - x⁻¹ log(t / (2π))‖ ≤ C · (log t / t)`. -/
theorem gamma_integral_approx :
    ∃ C : ℝ, 0 < C ∧ ∀ x t : ℝ, 1 ≤ x → 4 ≤ t →
      ‖(∫ v : ℝ, ((2 : ℂ) / (((1 + v ^ 2 : ℝ) : ℂ))) *
          Complex.exp (Complex.I * (v : ℂ) * (Real.log x : ℂ)) * (Zeta23.mu (t + v) : ℂ)) -
        (x⁻¹ : ℂ) * (Real.log (t / (2 * Real.pi)) : ℂ)‖ ≤ C * (Real.log t / t) := by
  obtain ⟨C_s, hst⟩ := Zeta23.gammaFacts.stirling
  obtain ⟨C_μ, hCμ, hμ_bd⟩ := mu_abs_bound
  refine ⟨8 * Real.pi * (|C_s| + 1) + 16 / Real.pi + 128 * (C_μ + 1), by positivity, fun x t hx ht => ?_⟩
  have hden : ∀ v : ℝ, (1 : ℝ) + v ^ 2 ≠ 0 := fun v => ne_of_gt (add_pos_of_pos_of_nonneg one_pos (sq_nonneg v))
  have hinv_c : Continuous (fun v : ℝ => ((2 : ℂ) / (((1 + v ^ 2 : ℝ) : ℂ))) *
      Complex.exp (Complex.I * (v : ℂ) * (Real.log x : ℂ))) := by
    have h1 : Continuous (fun v : ℝ => (2 : ℂ) * (((1 + v ^ 2 : ℝ) : ℂ))⁻¹) :=
      continuous_const.mul ((Complex.continuous_ofReal.comp (continuous_const.add (continuous_id.pow 2))).inv₀
        fun v => Complex.ofReal_ne_zero.mpr (hden v))
    have h2 : Continuous (fun v : ℝ => Complex.exp (Complex.I * (v : ℂ) * (Real.log x : ℂ))) :=
      Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)
    simpa only [div_eq_mul_inv, Pi.mul_def] using h1.mul h2
  have hint_lor : Integrable (fun v : ℝ => ((2 : ℂ) / (((1 + v ^ 2 : ℝ) : ℂ))) *
      Complex.exp (Complex.I * (v : ℂ) * (Real.log x : ℂ))) := by
    refine (integrable_inv_one_add_sq.const_mul 2).mono' hinv_c.aestronglyMeasurable (Eventually.of_forall fun v => ?_)
    rw [norm_mul, norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity : (0 : ℝ) < 1 + v ^ 2),
      show Complex.I * (v : ℂ) * (Real.log x : ℂ) = ((v * Real.log x : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one, div_eq_mul_inv]
  have hint_mu : Integrable (fun v : ℝ => ((2 : ℂ) / (((1 + v ^ 2 : ℝ) : ℂ))) *
      Complex.exp (Complex.I * (v : ℂ) * (Real.log x : ℂ)) * (Zeta23.mu (t + v) : ℂ)) := by
    have hdom : Integrable (fun v : ℝ =>
        (2 * C_μ * Real.log (2 * (|t| + 3))) * (1 + v ^ 2)⁻¹ +
        (8 * C_μ) * (1 + v ^ 2) ^ (-((3 : ℝ) / 4))) :=
      (integrable_inv_one_add_sq.const_mul _).add (integrable_one_add_sq_rpow_neg34.const_mul _)
    have hc_mu : Continuous (fun v : ℝ => ((2 : ℂ) / (((1 + v ^ 2 : ℝ) : ℂ))) *
        Complex.exp (Complex.I * (v : ℂ) * (Real.log x : ℂ)) * (Zeta23.mu (t + v) : ℂ)) :=
      hinv_c.mul (Complex.continuous_ofReal.comp ((Zeta23.gammaFacts.smooth.continuous).comp (continuous_const.add continuous_id)))
    refine hdom.mono' hc_mu.aestronglyMeasurable (Eventually.of_forall fun v => ?_)
    rw [norm_mul, norm_mul, norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 1 + v ^ 2),
      show Complex.I * (v : ℂ) * (Real.log x : ℂ) = ((v * Real.log x : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    have h1 := mul_le_mul_of_nonneg_left (hμ_bd (t + v)) (by positivity : (0 : ℝ) ≤ 2 / (1 + v ^ 2))
    have h2 := mul_le_mul_of_nonneg_left (log_add_div_one_add_sq_le t v) (by positivity : (0 : ℝ) ≤ 2 * C_μ)
    calc 2 / (1 + v ^ 2) * |Zeta23.mu (t + v)|
        ≤ 2 / (1 + v ^ 2) * (C_μ * Real.log (|t + v| + 3)) := h1
      _ = 2 * C_μ * (Real.log (|t + v| + 3) / (1 + v ^ 2)) := by ring
      _ ≤ 2 * C_μ * (Real.log (2 * (|t| + 3)) * (1 + v ^ 2)⁻¹ + 4 * (1 + v ^ 2) ^ (-((3 : ℝ) / 4))) := h2
      _ = _ := by ring
  have hmain : (x⁻¹ : ℂ) * (Real.log (t / (2 * Real.pi)) : ℂ) =
      ∫ v : ℝ, ((2 : ℂ) / (((1 + v ^ 2 : ℝ) : ℂ))) * Complex.exp (Complex.I * (v : ℂ) * (Real.log x : ℂ)) *
        ((((1 / (2 * Real.pi)) * Real.log (t / (2 * Real.pi)) : ℝ) : ℂ)) := by
    rw [integral_mul_const, integral_lorentzian_cexp hx]
    have h2pi_ne : (2 : ℂ) * (Real.pi : ℂ) ≠ 0 := mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    push_cast; field_simp [h2pi_ne]
  rw [hmain, ← integral_sub hint_mu (hint_lor.mul_const _)]
  let g : ℝ → ℝ := fun v => (2 / (1 + v ^ 2)) * |Zeta23.mu (t + v) - (1 / (2 * Real.pi)) * Real.log (t / (2 * Real.pi))|
  have hg_eq : ∀ v : ℝ, ‖((2 : ℂ) / (((1 + v ^ 2 : ℝ) : ℂ))) * Complex.exp (Complex.I * (v : ℂ) * (Real.log x : ℂ)) * (Zeta23.mu (t + v) : ℂ) -
      ((2 : ℂ) / (((1 + v ^ 2 : ℝ) : ℂ))) * Complex.exp (Complex.I * (v : ℂ) * (Real.log x : ℂ)) *
        ((((1 / (2 * Real.pi)) * Real.log (t / (2 * Real.pi)) : ℝ) : ℂ))‖ = g v := fun v => by
    rw [← mul_sub, norm_mul, norm_mul, norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 1 + v ^ 2),
      show Complex.I * (v : ℂ) * (Real.log x : ℂ) = ((v * Real.log x : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hg_int : Integrable g := (hint_mu.sub (hint_lor.mul_const _)).norm.congr (Eventually.of_forall hg_eq)
  have hnorm_le : ‖∫ v : ℝ, (((2 : ℂ) / (((1 + v ^ 2 : ℝ) : ℂ))) * Complex.exp (Complex.I * (v : ℂ) * (Real.log x : ℂ)) * (Zeta23.mu (t + v) : ℂ) -
      ((2 : ℂ) / (((1 + v ^ 2 : ℝ) : ℂ))) * Complex.exp (Complex.I * (v : ℂ) * (Real.log x : ℂ)) *
        ((((1 / (2 * Real.pi)) * Real.log (t / (2 * Real.pi)) : ℝ) : ℂ)))‖ ≤ ∫ v : ℝ, g v :=
    (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (Eventually.of_forall hg_eq))
  have hsplit_g : ∫ v : ℝ, g v =
      (∫ v in Iio (-(t / 2)), g v) + (∫ v in Icc (-(t / 2)) (t / 2), g v) + (∫ v in Ioi (t / 2), g v) := by
    have huniv : (univ : Set ℝ) = (Iio (-(t / 2)) ∪ Icc (-(t / 2)) (t / 2)) ∪ Ioi (t / 2) := by
      ext v; simp only [mem_univ, mem_union, mem_Iio, mem_Icc, mem_Ioi, true_iff]
      by_cases h1 : v < -(t / 2)
      · exact Or.inl (Or.inl h1)
      · by_cases h2 : v ≤ t / 2
        · exact Or.inl (Or.inr ⟨le_of_not_gt h1, h2⟩)
        · exact Or.inr (lt_of_not_ge h2)
    have hd1 : Disjoint (Iio (-(t / 2))) (Icc (-(t / 2)) (t / 2)) :=
      Set.disjoint_left.mpr fun _ h1 h2 => not_lt_of_ge h2.1 (mem_Iio.mp h1)
    have hd2 : Disjoint (Iio (-(t / 2)) ∪ Icc (-(t / 2)) (t / 2)) (Ioi (t / 2)) :=
      Set.disjoint_left.mpr fun _ h1 h2 => by
        rcases h1 with h1 | h1
        · linarith [mem_Iio.mp h1, mem_Ioi.mp h2]
        · linarith [h1.2, mem_Ioi.mp h2]
    rw [← setIntegral_univ, huniv,
      setIntegral_union hd2 measurableSet_Ioi hg_int.integrableOn hg_int.integrableOn,
      setIntegral_union hd1 measurableSet_Icc hg_int.integrableOn hg_int.integrableOn]
  have hnear := gamma_near_bound ht hst hg_int
  have hfarR : ∫ v in Ioi (t / 2), g v ≤ 64 * (C_μ + 1) * (Real.log t / t) := by
    simpa [g] using gamma_tail_bound hCμ ht (by norm_num : |(1 : ℝ)| = 1) hμ_bd hg_int
  have hfarL : ∫ v in Iio (-(t / 2)), g v ≤ 64 * (C_μ + 1) * (Real.log t / t) := by
    rw [setIntegral_congr_set Iio_ae_eq_Iic, ← integral_comp_neg_Ioi (c := t / 2)]
    simpa [g] using gamma_tail_bound hCμ ht (by norm_num : |(-1 : ℝ)| = 1) hμ_bd hg_int
  linarith

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `gamma_integral_approx` and `G_prime_norm_le` hold unconditionally. -/
example : Continuous G_prime ∧ ∃ C : ℝ, 0 < C ∧ ∀ x t : ℝ, 1 ≤ x → 4 ≤ t →
    ‖(∫ v : ℝ, ((2 : ℂ) / (((1 + v ^ 2 : ℝ) : ℂ))) *
        Complex.exp (Complex.I * (v : ℂ) * (Real.log x : ℂ)) * (Zeta23.mu (t + v) : ℂ)) -
      (x⁻¹ : ℂ) * (Real.log (t / (2 * Real.pi)) : ℂ)‖ ≤ C * (Real.log t / t) :=
  ⟨continuous_G_prime, gamma_integral_approx⟩

end HardGapBarrier1.SubHorizonRS2
