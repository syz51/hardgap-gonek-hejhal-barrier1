/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
/-
Section (`standalone formalization`): Dyadic Pair-Correlation Explicit Formula — Part 2b.
Pure-Mathlib Lean 4 (`v4.36.0`), zero `sorry`, zero custom axioms.

Uniform Fourier decay and exact strip Fourier limit for the parameter-free `C_c²(ℝ)`
approximant `fApprox m`:
- `integral_exp_neg_abs`: `∫_ℝ exp(-|v|) dv = 2`
- `paperFT_fApprox_uniform_bound`: `‖paperFT (fApprox m) ξ‖ ≤ C / (1 + ξ²)` uniformly in `m, ξ`
- `paperFT_kApprox_eq_shift`: shift identity for `kApprox x t m`
- `paperFT_exp_neg_abs` and `paperFT_fApprox_tendsto`: `paperFT (fApprox m) z → 2 / (1 + z²)` for `|z.im| < 1`
-/
import HardGapBarrier1.SubHorizonRS2.T2B_DyadicExplicitPart2a

set_option autoImplicit false

namespace HardGapBarrier1.SubHorizonRS2

open Complex MeasureTheory Filter Topology Set
open scoped Real Pointwise

noncomputable section

/-- Two-sided exponential integral: `∫_ℝ exp(-|v|) dv = 2`. -/
lemma integral_exp_neg_abs :
    Integrable (fun v : ℝ => Real.exp (-|v|)) ∧ ∫ v : ℝ, Real.exp (-|v|) = 2 := by
  have hIoi : IntegrableOn (fun v : ℝ => Real.exp (-v)) (Ioi 0) ∧ ∫ v in Ioi (0 : ℝ), Real.exp (-v) = 1 := by
    have h1 := integrableOn_exp_mul_Ioi (a := -1) (by norm_num) (0 : ℝ)
    have h2 := integral_exp_mul_Ioi (a := -1) (by norm_num) (0 : ℝ)
    simpa using And.intro h1 h2
  have hIic : IntegrableOn (fun v : ℝ => Real.exp v) (Iic 0) ∧ ∫ v in Iic (0 : ℝ), Real.exp v = 1 := by
    have h1 := hIoi.1.comp_neg
    have hset : -(Ioi (0 : ℝ)) = Iio (0 : ℝ) := by ext v; simp
    rw [hset] at h1
    have h1' : IntegrableOn (fun v : ℝ => Real.exp v) (Iic 0) :=
      (h1.congr_fun (fun v _ => by simp) measurableSet_Iio).congr_set_ae Iio_ae_eq_Iic.symm
    have h2 : ∫ v in Iic (0 : ℝ), Real.exp v = ∫ v in Ioi (0 : ℝ), Real.exp (-v) := by
      have hc := (integral_comp_neg_Ioi (c := (0 : ℝ)) (f := fun v : ℝ => Real.exp v)).symm
      rw [neg_zero] at hc; exact hc
    exact ⟨h1', h2.trans hIoi.2⟩
  have h1 : IntegrableOn (fun v : ℝ => Real.exp (-|v|)) (Ioi 0) :=
    hIoi.1.congr_fun (fun v hv => by rw [abs_of_pos (mem_Ioi.mp hv)]) measurableSet_Ioi
  have h2 : IntegrableOn (fun v : ℝ => Real.exp (-|v|)) (Iic 0) :=
    hIic.1.congr_fun (fun v hv => by rw [abs_of_nonpos (mem_Iic.mp hv), neg_neg]) measurableSet_Iic
  have huniv : Integrable (fun v : ℝ => Real.exp (-|v|)) := by
    rw [← integrableOn_univ, show (univ : Set ℝ) = Iic 0 ∪ Ioi 0 from Iic_union_Ioi.symm]
    exact h2.union h1
  refine ⟨huniv, ?_⟩
  rw [← setIntegral_univ, show (univ : Set ℝ) = Iic 0 ∪ Ioi 0 from Iic_union_Ioi.symm,
    setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi h2 h1,
    setIntegral_congr_fun measurableSet_Iic (fun v hv => by rw [abs_of_nonpos (mem_Iic.mp hv), neg_neg]),
    setIntegral_congr_fun measurableSet_Ioi (fun v hv => by rw [abs_of_pos (mem_Ioi.mp hv)]),
    hIic.2, hIoi.2]; norm_num

/-- Uniform `L¹` bound on `fApprox m''`: `∃ C > 0, ∀ m, ∫ |deriv (deriv (fApprox m))| ≤ C`. -/
private lemma fApprox_deriv2_l1_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ,
      Integrable (fun v : ℝ => deriv (deriv (fApprox m)) v) ∧
      ∫ v : ℝ, |deriv (deriv (fApprox m)) v| ≤ C := by
  obtain ⟨M₁, M₂, hM₁, hM₂, hcut⟩ := symCutoff_deriv_bounds
  refine ⟨2 * (M₂ + 2 * M₁ + 1) + 2, by positivity, fun m => ?_⟩
  set R : ℝ := (m : ℝ) + 2
  set ε : ℝ := 1 / ((m : ℝ) + 1)
  have hε : 0 < ε := by positivity
  have hχ_c2 : ContDiff ℝ 2 (symCutoff R) := symCutoff_contDiff R
  have hg_c2 : ContDiff ℝ 2 (smoothExp ε) := smoothExp_contDiff hε
  have hχ_d : Differentiable ℝ (symCutoff R) := (hχ_c2.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiable (by norm_num)
  have hg_d : Differentiable ℝ (smoothExp ε) := (hg_c2.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiable (by norm_num)
  have hχ'_d : Differentiable ℝ (deriv (symCutoff R)) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp hχ_c2).2.2.differentiable (by norm_num)
  have hg'_d : Differentiable ℝ (deriv (smoothExp ε)) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp hg_c2).2.2.differentiable (by norm_num)
  have hd1 : deriv (fApprox m) = fun v => deriv (symCutoff R) v * smoothExp ε v +
      symCutoff R v * deriv (smoothExp ε) v := by
    ext v; exact ((hχ_d v).hasDerivAt.mul (hg_d v).hasDerivAt).deriv
  have hd2 : ∀ v : ℝ, deriv (deriv (fApprox m)) v =
      deriv (deriv (symCutoff R)) v * smoothExp ε v +
      2 * deriv (symCutoff R) v * deriv (smoothExp ε) v +
      symCutoff R v * deriv (deriv (smoothExp ε)) v := by
    intro v
    rw [hd1]
    have h1 : HasDerivAt (fun w : ℝ => deriv (symCutoff R) w * smoothExp ε w +
        symCutoff R w * deriv (smoothExp ε) w)
        ((deriv (deriv (symCutoff R)) v * smoothExp ε v + deriv (symCutoff R) v * deriv (smoothExp ε) v) +
          (deriv (symCutoff R) v * deriv (smoothExp ε) v + symCutoff R v * deriv (deriv (smoothExp ε)) v)) v :=
      ((hχ'_d v).hasDerivAt.mul (hg_d v).hasDerivAt).add ((hχ_d v).hasDerivAt.mul (hg'_d v).hasDerivAt)
    rw [h1.deriv]; ring
  have hpt : ∀ v : ℝ, |deriv (deriv (fApprox m)) v| ≤
      (M₂ + 2 * M₁ + 1) * Real.exp (-|v|) + ε ^ 2 / (v ^ 2 + ε ^ 2) ^ ((3 : ℝ) / 2) := by
    intro v
    rw [hd2 v]
    have hc := hcut R v
    have hcm := symCutoff_mem_Icc R v
    have hg := smoothExp_deriv_bounds hε v
    have t1 : |deriv (deriv (symCutoff R)) v * smoothExp ε v| ≤ M₂ * Real.exp (-|v|) := by
      rw [abs_mul, abs_of_nonneg (smoothExp_nonneg ε v)]
      exact mul_le_mul hc.2.1 (smoothExp_le_exp_neg_abs ε v) (smoothExp_nonneg ε v) hM₂.le
    have t2 : |2 * deriv (symCutoff R) v * deriv (smoothExp ε) v| ≤ 2 * M₁ * Real.exp (-|v|) := by
      rw [abs_mul, abs_mul, show |(2 : ℝ)| = 2 by norm_num, mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul hc.1 hg.1 (abs_nonneg _) hM₁.le) (by norm_num)
    have t3 : |symCutoff R v * deriv (deriv (smoothExp ε)) v| ≤
        Real.exp (-|v|) + ε ^ 2 / (v ^ 2 + ε ^ 2) ^ ((3 : ℝ) / 2) := by
      rw [abs_mul, abs_of_nonneg hcm.1]
      exact (mul_le_mul hcm.2 hg.2 (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
    have htri := (abs_add_le
        (deriv (deriv (symCutoff R)) v * smoothExp ε v + 2 * deriv (symCutoff R) v * deriv (smoothExp ε) v)
        (symCutoff R v * deriv (deriv (smoothExp ε)) v)).trans
      (add_le_add (abs_add_le _ _) le_rfl)
    linarith
  have hdom_int : Integrable (fun v : ℝ => (M₂ + 2 * M₁ + 1) * Real.exp (-|v|) +
      ε ^ 2 / (v ^ 2 + ε ^ 2) ^ ((3 : ℝ) / 2)) :=
    (integral_exp_neg_abs.1.const_mul _).add (integral_eps_sq_div_rpow32 hε).1
  have hcont2 : Continuous (deriv (deriv (fApprox m))) :=
    ((contDiff_succ_iff_deriv (n := 0)).mp ((contDiff_succ_iff_deriv (n := 1)).mp (fApprox_contDiff m)).2.2).2.2.continuous
  have hint2 : Integrable (deriv (deriv (fApprox m))) :=
    hdom_int.mono' hcont2.aestronglyMeasurable (Eventually.of_forall fun v => by rw [Real.norm_eq_abs]; exact hpt v)
  refine ⟨hint2, ?_⟩
  calc ∫ v : ℝ, |deriv (deriv (fApprox m)) v|
      ≤ ∫ v : ℝ, ((M₂ + 2 * M₁ + 1) * Real.exp (-|v|) + ε ^ 2 / (v ^ 2 + ε ^ 2) ^ ((3 : ℝ) / 2)) :=
        integral_mono hint2.abs hdom_int hpt
    _ = (M₂ + 2 * M₁ + 1) * (∫ v : ℝ, Real.exp (-|v|)) + ∫ v : ℝ, ε ^ 2 / (v ^ 2 + ε ^ 2) ^ ((3 : ℝ) / 2) := by
        rw [integral_add (integral_exp_neg_abs.1.const_mul _) (integral_eps_sq_div_rpow32 hε).1, integral_const_mul]
    _ = 2 * (M₂ + 2 * M₁ + 1) + 2 := by rw [integral_exp_neg_abs.2, (integral_eps_sq_div_rpow32 hε).2]; ring

/-- Uniform Fourier decay for `fApprox m`:
`∃ C > 0, ∀ m ξ, ‖Zeta23.paperFT (fun v => (fApprox m v : ℂ)) ξ‖ ≤ C / (1 + ξ²)`. -/
theorem paperFT_fApprox_uniform_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ) (ξ : ℝ),
      ‖Zeta23.paperFT (fun v : ℝ => (fApprox m v : ℂ)) (ξ : ℂ)‖ ≤ C / (1 + ξ ^ 2) := by
  obtain ⟨C₂, hC₂, hf2⟩ := fApprox_deriv2_l1_bound
  refine ⟨C₂ + 2, by positivity, fun m ξ => ?_⟩
  have h0 : ‖Zeta23.paperFT (fun v : ℝ => (fApprox m v : ℂ)) (ξ : ℂ)‖ ≤ 2 := by
    unfold Zeta23.paperFT
    calc ‖∫ v : ℝ, (fApprox m v : ℂ) * Complex.exp (Complex.I * (ξ : ℂ) * (v : ℂ))‖
        ≤ ∫ v : ℝ, ‖(fApprox m v : ℂ) * Complex.exp (Complex.I * (ξ : ℂ) * (v : ℂ))‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ v : ℝ, Real.exp (-|v|) := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
            integral_exp_neg_abs.1 (Eventually.of_forall fun v => ?_)
          dsimp only
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (fApprox_nonneg m v),
            show Complex.I * (ξ : ℂ) * (v : ℂ) = ((ξ * v : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I, mul_one]
          exact fApprox_le_exp_neg_abs m v
      _ = 2 := integral_exp_neg_abs.2
  have h2 : ξ ^ 2 * ‖Zeta23.paperFT (fun v : ℝ => (fApprox m v : ℂ)) (ξ : ℂ)‖ ≤ C₂ := by
    rcases eq_or_ne ξ 0 with rfl | hξ
    · simp; linarith
    have hibp : ∀ (g : ℝ → ℝ), ContDiff ℝ 1 g → HasCompactSupport g →
        ∫ v : ℝ, ((deriv g v : ℝ) : ℂ) * Complex.exp (Complex.I * (ξ : ℂ) * (v : ℂ)) =
        -(Complex.I * (ξ : ℂ)) * ∫ v : ℝ, (g v : ℂ) * Complex.exp (Complex.I * (ξ : ℂ) * (v : ℂ)) := by
      intro g hg hgc
      let H : ℝ → ℂ := fun v => (g v : ℂ) * Complex.exp (Complex.I * (ξ : ℂ) * (v : ℂ))
      have hdH : ∀ v : ℝ, HasDerivAt H
          (((deriv g v : ℝ) : ℂ) * Complex.exp (Complex.I * (ξ : ℂ) * (v : ℂ)) +
            (Complex.I * (ξ : ℂ)) * ((g v : ℂ) * Complex.exp (Complex.I * (ξ : ℂ) * (v : ℂ)))) v := by
        intro v
        have h1 : HasDerivAt (fun w : ℝ => (g w : ℂ)) ((deriv g v : ℝ) : ℂ) v :=
          (hg.differentiable (by norm_num) v).hasDerivAt.ofReal_comp
        have h2 : HasDerivAt (fun w : ℝ => Complex.exp (Complex.I * (ξ : ℂ) * (w : ℂ)))
            (Complex.exp (Complex.I * (ξ : ℂ) * (v : ℂ)) * (Complex.I * (ξ : ℂ))) v := by
          have ha : HasDerivAt (fun w : ℝ => Complex.I * (ξ : ℂ) * (w : ℂ)) (Complex.I * (ξ : ℂ)) v := by
            simpa using (Complex.ofRealCLM.hasDerivAt (x := v)).const_mul (Complex.I * (ξ : ℂ))
          exact ha.cexp
        convert h1.mul h2 using 1; ring
      have hint_g : Integrable (fun v : ℝ => (g v : ℂ) * Complex.exp (Complex.I * (ξ : ℂ) * (v : ℂ))) :=
        ((Complex.continuous_ofReal.comp hg.continuous).mul (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal))).integrable_of_hasCompactSupport
            (hgc.comp_left Complex.ofReal_zero |>.mul_right)
      have hint_g' : Integrable (fun v : ℝ => ((deriv g v : ℝ) : ℂ) * Complex.exp (Complex.I * (ξ : ℂ) * (v : ℂ))) := by
        have hcd' : Continuous (deriv g) := ((contDiff_succ_iff_deriv (n := 0)).mp hg).2.2.continuous
        have hcs' : HasCompactSupport (deriv g) := hgc.deriv
        exact ((Complex.continuous_ofReal.comp hcd').mul (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal))).integrable_of_hasCompactSupport
            (hcs'.comp_left Complex.ofReal_zero |>.mul_right)
      have htop : Tendsto H atTop (𝓝 0) := by
        obtain ⟨R, hR⟩ := hgc.isCompact.isBounded.subset_closedBall (0 : ℝ)
        have h0' : H =ᶠ[atTop] fun _ => (0 : ℂ) := by
          filter_upwards [eventually_gt_atTop (max R 0 + 1)] with v hv
          have hvnot : v ∉ tsupport g := fun hmem => by
            have h1 := Metric.mem_closedBall.mp (hR hmem)
            rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith [le_max_right R 0])] at h1
            linarith [le_max_left R 0]
          have hgv : g v = 0 := image_eq_zero_of_notMem_tsupport hvnot
          simp [H, hgv]
        exact tendsto_const_nhds.congr' h0'.symm
      have hbot : Tendsto H atBot (𝓝 0) := by
        obtain ⟨R, hR⟩ := hgc.isCompact.isBounded.subset_closedBall (0 : ℝ)
        have h0' : H =ᶠ[atBot] fun _ => (0 : ℂ) := by
          filter_upwards [eventually_lt_atBot (-(max R 0 + 1))] with v hv
          have hvnot : v ∉ tsupport g := fun hmem => by
            have h1 := Metric.mem_closedBall.mp (hR hmem)
            rw [Real.dist_eq, sub_zero, abs_of_neg (by linarith [le_max_right R 0])] at h1
            linarith [le_max_left R 0]
          have hgv : g v = 0 := image_eq_zero_of_notMem_tsupport hvnot
          simp [H, hgv]
        exact tendsto_const_nhds.congr' h0'.symm
      have hftc := integral_of_hasDerivAt_of_tendsto hdH (hint_g'.add (hint_g.const_mul _)) hbot htop
      rw [sub_self, integral_add hint_g' (hint_g.const_mul _), Zeta23.EF.cintegral_const_mul] at hftc
      linear_combination hftc
    have h1 := hibp (fApprox m) ((fApprox_contDiff m).of_le (by norm_num)) (fApprox_hasCompactSupport m)
    have h2' := hibp (deriv (fApprox m))
      (((contDiff_succ_iff_deriv (n := 1)).mp (fApprox_contDiff m)).2.2) (fApprox_hasCompactSupport m).deriv
    have hcomb : ∫ v : ℝ, ((deriv (deriv (fApprox m)) v : ℝ) : ℂ) * Complex.exp (Complex.I * (ξ : ℂ) * (v : ℂ)) =
        -((ξ : ℂ) ^ 2) * Zeta23.paperFT (fun v : ℝ => (fApprox m v : ℂ)) (ξ : ℂ) := by
      unfold Zeta23.paperFT
      rw [h2', h1]
      have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
      linear_combination (ξ : ℂ) ^ 2 * (∫ v : ℝ, (fApprox m v : ℂ) * Complex.exp (Complex.I * (ξ : ℂ) * (v : ℂ))) * hI
    have hnorm_eq : ξ ^ 2 * ‖Zeta23.paperFT (fun v : ℝ => (fApprox m v : ℂ)) (ξ : ℂ)‖ =
        ‖∫ v : ℝ, ((deriv (deriv (fApprox m)) v : ℝ) : ℂ) * Complex.exp (Complex.I * (ξ : ℂ) * (v : ℂ))‖ := by
      rw [hcomb, norm_mul, norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [hnorm_eq]
    calc ‖∫ v : ℝ, ((deriv (deriv (fApprox m)) v : ℝ) : ℂ) * Complex.exp (Complex.I * (ξ : ℂ) * (v : ℂ))‖
        ≤ ∫ v : ℝ, ‖((deriv (deriv (fApprox m)) v : ℝ) : ℂ) * Complex.exp (Complex.I * (ξ : ℂ) * (v : ℂ))‖ :=
          norm_integral_le_integral_norm _
      _ = ∫ v : ℝ, |deriv (deriv (fApprox m)) v| := by
          refine integral_congr_ae (Eventually.of_forall fun v => ?_)
          dsimp only
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
            show Complex.I * (ξ : ℂ) * (v : ℂ) = ((ξ * v : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I, mul_one]
      _ ≤ C₂ := (hf2 m).2
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < 1 + ξ ^ 2)]
  nlinarith

/-! ## Shift Identity & Exact Strip Fourier Limit of `fApprox m` -/

lemma paperFT_kApprox_eq_shift (x t : ℝ) (m : ℕ) (z : ℂ) :
    Zeta23.paperFT (kApprox x t m) z =
      Complex.exp (Complex.I * z * (Real.log x : ℂ)) *
        Zeta23.paperFT (fun v : ℝ => (fApprox m v : ℂ)) (z - (t : ℂ)) := by
  unfold Zeta23.paperFT kApprox
  rw [← MeasureTheory.integral_add_right_eq_self _ (Real.log x), ← Zeta23.EF.cintegral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  dsimp only
  have hsub : v + Real.log x - Real.log x = v := by ring
  rw [hsub]
  have hexp : Complex.exp (-Complex.I * (t : ℂ) * (v : ℂ)) * Complex.exp (Complex.I * z * ((v + Real.log x : ℝ) : ℂ)) =
      Complex.exp (Complex.I * z * (Real.log x : ℂ)) * Complex.exp (Complex.I * (z - (t : ℂ)) * (v : ℂ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
  calc (fApprox m v : ℂ) * Complex.exp (-Complex.I * (t : ℂ) * (v : ℂ)) *
        Complex.exp (Complex.I * z * ((v + Real.log x : ℝ) : ℂ))
      = (fApprox m v : ℂ) * (Complex.exp (-Complex.I * (t : ℂ) * (v : ℂ)) *
          Complex.exp (Complex.I * z * ((v + Real.log x : ℝ) : ℂ))) := by ring
    _ = (fApprox m v : ℂ) * (Complex.exp (Complex.I * z * (Real.log x : ℂ)) *
          Complex.exp (Complex.I * (z - (t : ℂ)) * (v : ℂ))) := by rw [hexp]
    _ = Complex.exp (Complex.I * z * (Real.log x : ℂ)) *
          ((fApprox m v : ℂ) * Complex.exp (Complex.I * (z - (t : ℂ)) * (v : ℂ))) := by ring

private lemma integral_cexp_neg_Ioi {α : ℂ} (hα : 0 < α.re) :
    IntegrableOn (fun v : ℝ => Complex.exp (-(α * (v : ℂ)))) (Ioi 0) ∧
    ∫ v in Ioi (0 : ℝ), Complex.exp (-(α * (v : ℂ))) = α⁻¹ := by
  have hne : α ≠ 0 := fun h => by rw [h] at hα; simp at hα
  have hdom : IntegrableOn (fun v : ℝ => Real.exp (-α.re * v)) (Ioi 0) :=
    integrableOn_exp_mul_Ioi (by linarith) 0
  have hint : IntegrableOn (fun v : ℝ => Complex.exp (-(α * (v : ℂ)))) (Ioi 0) := by
    refine hdom.mono' (Complex.continuous_exp.comp
      ((continuous_const.mul Complex.continuous_ofReal).neg)).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioi fun v _ => ?_)
    rw [Complex.norm_exp]; simp [neg_mul]
  refine ⟨hint, ?_⟩
  have hprim : ∀ v ∈ Ici (0 : ℝ), HasDerivAt (fun u : ℝ => -(Complex.exp (-(α * (u : ℂ))) / α))
      (Complex.exp (-(α * (v : ℂ)))) v := by
    intro v _
    have h1 : HasDerivAt (fun u : ℝ => -(α * (u : ℂ))) (-α) v := by
      simpa [Pi.neg_def] using ((Complex.ofRealCLM.hasDerivAt (x := v)).const_mul α).neg
    convert (h1.cexp.div_const α).neg using 1; field_simp [hne]
  have htop : Tendsto (fun u : ℝ => -(Complex.exp (-(α * (u : ℂ))) / α)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have heq : (fun u : ℝ => ‖-(Complex.exp (-(α * (u : ℂ))) / α)‖) =
        fun u => Real.exp (-α.re * u) / ‖α‖ := by
      ext u; rw [norm_neg, norm_div, Complex.norm_exp]; simp [neg_mul]
    rw [heq]
    have h1 : Tendsto (fun u : ℝ => -α.re * u) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id
    simpa using (Real.tendsto_exp_atBot.comp h1).div_const ‖α‖
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hprim hint htop
  simpa [div_eq_mul_inv] using hftc

/-- Exact strip Fourier transform of `exp(-|v|)`: for `|z.im| < 1`,
`∫_ℝ exp(-|v|) e^{i z v} dv = 2 / (1 + z²)`. -/
lemma paperFT_exp_neg_abs {z : ℂ} (hz : |z.im| < 1) :
    ∫ v : ℝ, (Real.exp (-|v|) : ℂ) * Complex.exp (Complex.I * z * (v : ℂ)) = 2 / (1 + z ^ 2) := by
  have hab := abs_lt.mp hz
  have hre1 : 0 < (1 - Complex.I * z).re := by simp; linarith
  have hre2 : 0 < (1 + Complex.I * z).re := by simp; linarith
  obtain ⟨hi1, he1⟩ := integral_cexp_neg_Ioi hre1
  obtain ⟨hi2, he2⟩ := integral_cexp_neg_Ioi hre2
  have hpos_eq : ∀ v ∈ Ioi (0 : ℝ),
      (Real.exp (-|v|) : ℂ) * Complex.exp (Complex.I * z * (v : ℂ)) =
        Complex.exp (-((1 - Complex.I * z) * (v : ℂ))) := by
    intro v hv; rw [abs_of_pos (mem_Ioi.mp hv), Complex.ofReal_exp, ← Complex.exp_add]
    congr 1; push_cast; ring
  have hneg_eq : ∀ v ∈ Iic (0 : ℝ),
      (Real.exp (-|v|) : ℂ) * Complex.exp (Complex.I * z * (v : ℂ)) =
        Complex.exp (-((1 + Complex.I * z) * ((-v : ℝ) : ℂ))) := by
    intro v hv; rw [abs_of_nonpos (mem_Iic.mp hv), neg_neg, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1; push_cast; ring
  have hIoi : IntegrableOn (fun v : ℝ => (Real.exp (-|v|) : ℂ) * Complex.exp (Complex.I * z * (v : ℂ))) (Ioi 0) :=
    hi1.congr_fun (fun v hv => (hpos_eq v hv).symm) measurableSet_Ioi
  have hIic : IntegrableOn (fun v : ℝ => (Real.exp (-|v|) : ℂ) * Complex.exp (Complex.I * z * (v : ℂ))) (Iic 0) := by
    have hcomp := hi2.comp_neg
    have hset : -(Ioi (0 : ℝ)) = Iio (0 : ℝ) := by ext v; simp
    rw [hset] at hcomp
    exact (hcomp.congr_set_ae Iio_ae_eq_Iic.symm).congr_fun (fun v hv => (hneg_eq v hv).symm) measurableSet_Iic
  rw [← setIntegral_univ, show (univ : Set ℝ) = Iic 0 ∪ Ioi 0 from Iic_union_Ioi.symm,
    setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hIic hIoi,
    setIntegral_congr_fun measurableSet_Ioi hpos_eq, he1,
    setIntegral_congr_fun measurableSet_Iic hneg_eq]
  have hneg_int : ∫ v in Iic (0 : ℝ), Complex.exp (-((1 + Complex.I * z) * ((-v : ℝ) : ℂ))) =
      ∫ v in Ioi (0 : ℝ), Complex.exp (-((1 + Complex.I * z) * (v : ℂ))) := by
    have hcomp := integral_comp_neg_Ioi (c := (0 : ℝ))
      (f := fun v : ℝ => Complex.exp (-((1 + Complex.I * z) * ((-v : ℝ) : ℂ))))
    simpa using hcomp.symm
  rw [hneg_int, he2]
  have hne1 : 1 - Complex.I * z ≠ 0 := fun h => by have := congrArg Complex.re h; simp at this; linarith
  have hne2 : 1 + Complex.I * z ≠ 0 := fun h => by have := congrArg Complex.re h; simp at this; linarith
  have h1z : (1 : ℂ) + z ^ 2 = (1 - Complex.I * z) * (1 + Complex.I * z) := by
    ring_nf; rw [Complex.I_sq]; ring
  rw [h1z]; field_simp [hne1, hne2]; ring

/-- Dominated convergence limit: for `|z.im| < 1`, `paperFT (fApprox m) z → 2 / (1 + z²)`. -/
theorem paperFT_fApprox_tendsto {z : ℂ} (hz : |z.im| < 1) :
    Tendsto (fun m : ℕ => Zeta23.paperFT (fun v : ℝ => (fApprox m v : ℂ)) z) atTop (𝓝 (2 / (1 + z ^ 2))) := by
  rw [← paperFT_exp_neg_abs hz]
  set δ : ℝ := 1 - |z.im|
  have hδ : 0 < δ := sub_pos.mpr hz
  have hbound : Integrable (fun v : ℝ => Real.exp (-δ * |v|)) := by
    have h1 : Integrable (fun v : ℝ => Real.exp (-|δ * v|)) :=
      integral_exp_neg_abs.1.comp_mul_left' hδ.ne'
    exact h1.congr (Eventually.of_forall fun v => by dsimp only; rw [abs_mul, abs_of_pos hδ]; ring_nf)
  refine tendsto_integral_of_dominated_convergence (fun v => Real.exp (-δ * |v|)) ?_ hbound ?_ ?_
  · intro m
    exact ((Complex.continuous_ofReal.comp (fApprox_contDiff m).continuous).mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).aestronglyMeasurable
  · intro m
    refine Eventually.of_forall fun v => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (fApprox_nonneg m v), Complex.norm_exp]
    have hre : (Complex.I * z * (v : ℂ)).re = -z.im * v := by simp
    rw [hre]
    have h1 : -z.im * v ≤ |z.im| * |v| := (le_abs_self _).trans (by rw [abs_mul, abs_neg])
    calc fApprox m v * Real.exp (-z.im * v)
        ≤ Real.exp (-|v|) * Real.exp (|z.im| * |v|) :=
          mul_le_mul (fApprox_le_exp_neg_abs m v) (Real.exp_le_exp.mpr h1) (Real.exp_pos _).le (Real.exp_pos _).le
      _ = Real.exp (-δ * |v|) := by rw [← Real.exp_add]; congr 1; dsimp only [δ]; ring
  · refine Eventually.of_forall fun v => ?_
    exact ((Complex.continuous_ofReal.tendsto _).comp (fApprox_tendsto v)).mul tendsto_const_nhds

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `paperFT_fApprox_tendsto` applies at `z = 0`. -/
example : Tendsto (fun m : ℕ => Zeta23.paperFT (fun v : ℝ => (fApprox m v : ℂ)) 0) atTop (𝓝 (2 / (1 + (0 : ℂ) ^ 2))) :=
  paperFT_fApprox_tendsto (by simp)

end HardGapBarrier1.SubHorizonRS2
