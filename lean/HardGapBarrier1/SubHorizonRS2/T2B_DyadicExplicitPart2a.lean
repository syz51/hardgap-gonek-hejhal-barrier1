/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
/-
Section (`standalone formalization`): Dyadic Pair-Correlation Explicit Formula — Part 2a.
Pure-Mathlib Lean 4 (`v4.36.0`), zero `sorry`, zero custom axioms.

Constructs the parameter-free `C_c²(ℝ)` smooth approximant `fApprox m` to `v ↦ exp(-|v|)`
using `Zeta23.Taper.rhoTwo` (`Gevrey.lean`), proves:
- `fApprox_contDiff`, `fApprox_hasCompactSupport`, `fApprox_nonneg`, `fApprox_le_exp_neg_abs`
- Uniform Fourier decay `‖Zeta23.paperFT (fun v => (fApprox m v : ℂ)) ξ‖ ≤ C / (1 + ξ²)`
  via two integrations by parts (independent of `m` and `ξ`)
- Pointwise Fourier limit `paperFT (fApprox m) ξ → 2 / (1 + ξ²)` (real `ξ`) and pole limits at `z = ±I/2 - t`
-/
import FormalMath.Zeta23.Defs.Core
import FormalMath.Zeta23.ExplicitFormula.Part1
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Comp

set_option autoImplicit false

namespace HardGapBarrier1.SubHorizonRS2

open Complex MeasureTheory Filter Topology Set
open scoped Real

noncomputable section

/-! ## 1. Parameter-Free `C_c²` Approximant `fApprox m` to `exp(-|v|)` -/

/-- Smooth symmetric cutoff `χ_R(v) = ϱ₂(R + 1 - v) · ϱ₂(R + 1 + v)` supported in `[-(R+1), R+1]`. -/
def symCutoff (R v : ℝ) : ℝ :=
  Zeta23.Taper.rhoTwo (R + 1 - v) * Zeta23.Taper.rhoTwo (R + 1 + v)

/-- Smoothed two-sided exponential `g_ε(v) = exp(-√(v² + ε²))`. -/
def smoothExp (ε v : ℝ) : ℝ := Real.exp (-Real.sqrt (v ^ 2 + ε ^ 2))

/-- Parameter-free `C_c²(ℝ)` approximant `f_m(v) = χ_{m+2}(v) · g_{1/(m+1)}(v)`. -/
def fApprox (m : ℕ) (v : ℝ) : ℝ :=
  symCutoff ((m : ℝ) + 2) v * smoothExp (1 / ((m : ℝ) + 1)) v

/-- Translated and modulated test function `k_{x,t,m}(u) = f_m(u - log x) · exp(-i t (u - log x))`. -/
def kApprox (x t : ℝ) (m : ℕ) (u : ℝ) : ℂ :=
  (fApprox m (u - Real.log x) : ℂ) * Complex.exp (-Complex.I * (t : ℂ) * ((u - Real.log x : ℝ) : ℂ))

lemma rhoTwo_mem_Icc (y : ℝ) : 0 ≤ Zeta23.Taper.rhoTwo y ∧ Zeta23.Taper.rhoTwo y ≤ 1 := by
  have ht := Zeta23.Taper.rhoTwo_taper
  constructor
  · rcases le_or_gt y 0 with h | h
    · rw [ht.eq_zero y h]
    · rw [← ht.eq_zero 0 le_rfl]; exact ht.monotone h.le
  · rcases le_or_gt 1 y with h | h
    · rw [ht.eq_one y h]
    · rw [← ht.eq_one 1 le_rfl]; exact ht.monotone h.le

lemma symCutoff_mem_Icc (R v : ℝ) : 0 ≤ symCutoff R v ∧ symCutoff R v ≤ 1 := by
  have h1 := rhoTwo_mem_Icc (R + 1 - v)
  have h2 := rhoTwo_mem_Icc (R + 1 + v)
  exact ⟨mul_nonneg h1.1 h2.1, (mul_le_mul h1.2 h2.2 h2.1 zero_le_one).trans (by norm_num)⟩

lemma symCutoff_eq_one {R v : ℝ} (hv : |v| ≤ R) : symCutoff R v = 1 := by
  have hab := abs_le.mp hv
  unfold symCutoff
  rw [Zeta23.Taper.rhoTwo_taper.eq_one (R + 1 - v) (by linarith),
    Zeta23.Taper.rhoTwo_taper.eq_one (R + 1 + v) (by linarith), mul_one]

lemma symCutoff_eq_zero {R v : ℝ} (hv : R + 1 ≤ |v|) : symCutoff R v = 0 := by
  unfold symCutoff
  rcases le_or_gt 0 v with h0 | h0
  · rw [abs_of_nonneg h0] at hv
    rw [Zeta23.Taper.rhoTwo_taper.eq_zero (R + 1 - v) (by linarith), zero_mul]
  · rw [abs_of_neg h0] at hv
    rw [Zeta23.Taper.rhoTwo_taper.eq_zero (R + 1 + v) (by linarith), mul_zero]

lemma smoothExp_nonneg (ε v : ℝ) : 0 ≤ smoothExp ε v := (Real.exp_pos _).le

lemma smoothExp_le_exp_neg_abs (ε v : ℝ) : smoothExp ε v ≤ Real.exp (-|v|) := by
  unfold smoothExp
  refine Real.exp_le_exp.mpr (neg_le_neg ?_)
  have h : |v| ^ 2 ≤ v ^ 2 + ε ^ 2 := by rw [sq_abs]; nlinarith [sq_nonneg ε]
  calc |v| = Real.sqrt (|v| ^ 2) := (Real.sqrt_sq (abs_nonneg v)).symm
    _ ≤ Real.sqrt (v ^ 2 + ε ^ 2) := Real.sqrt_le_sqrt h

lemma fApprox_nonneg (m : ℕ) (v : ℝ) : 0 ≤ fApprox m v :=
  mul_nonneg (symCutoff_mem_Icc _ _).1 (smoothExp_nonneg _ _)

lemma fApprox_le_exp_neg_abs (m : ℕ) (v : ℝ) : fApprox m v ≤ Real.exp (-|v|) := by
  calc fApprox m v ≤ 1 * smoothExp (1 / ((m : ℝ) + 1)) v :=
        mul_le_mul_of_nonneg_right (symCutoff_mem_Icc _ _).2 (smoothExp_nonneg _ _)
    _ = smoothExp (1 / ((m : ℝ) + 1)) v := one_mul _
    _ ≤ Real.exp (-|v|) := smoothExp_le_exp_neg_abs _ _

lemma fApprox_tendsto (v : ℝ) : Tendsto (fun m : ℕ => fApprox m v) atTop (𝓝 (Real.exp (-|v|))) := by
  have hcut : ∀ᶠ m : ℕ in atTop, symCutoff ((m : ℝ) + 2) v = 1 := by
    filter_upwards [eventually_ge_atTop (⌈|v|⌉₊)] with m hm
    have hle : |v| ≤ (m : ℝ) + 2 := (Nat.le_ceil |v|).trans (by exact_mod_cast (by omega : ⌈|v|⌉₊ ≤ m + 2))
    exact symCutoff_eq_one hle
  have hε : Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hsq : Tendsto (fun m : ℕ => Real.sqrt (v ^ 2 + (1 / ((m : ℝ) + 1)) ^ 2)) atTop (𝓝 |v|) := by
    have h1 : Tendsto (fun m : ℕ => v ^ 2 + (1 / ((m : ℝ) + 1)) ^ 2) atTop (𝓝 (v ^ 2 + 0 ^ 2)) :=
      tendsto_const_nhds.add (hε.pow 2)
    have h2 := (Real.continuous_sqrt.tendsto _).comp h1
    simpa [Function.comp_def, Real.sqrt_sq_eq_abs] using h2
  have hexp : Tendsto (fun m : ℕ => smoothExp (1 / ((m : ℝ) + 1)) v) atTop (𝓝 (Real.exp (-|v|))) :=
    (Real.continuous_exp.tendsto _).comp hsq.neg
  refine Tendsto.congr' ?_ hexp
  filter_upwards [hcut] with m hm
  simp [fApprox, hm]

lemma symCutoff_contDiff (R : ℝ) : ContDiff ℝ 2 (symCutoff R) := by
  have hr := Zeta23.Taper.rhoTwo_taper.contDiff.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)
  exact (hr.comp (contDiff_const.sub contDiff_id)).mul (hr.comp (contDiff_const.add contDiff_id))

lemma smoothExp_contDiff {ε : ℝ} (hε : 0 < ε) : ContDiff ℝ 2 (smoothExp ε) := by
  have hpoly : ContDiff ℝ 2 (fun v : ℝ => v ^ 2 + ε ^ 2) := (contDiff_id.pow 2).add contDiff_const
  have hne : ∀ v : ℝ, v ^ 2 + ε ^ 2 ≠ 0 := fun v => ne_of_gt (by positivity)
  have hsqrt : ContDiff ℝ 2 (fun v : ℝ => Real.sqrt (v ^ 2 + ε ^ 2)) := hpoly.sqrt hne
  exact hsqrt.neg.exp

lemma fApprox_contDiff (m : ℕ) : ContDiff ℝ 2 (fApprox m) :=
  (symCutoff_contDiff _).mul (smoothExp_contDiff (by positivity))

lemma fApprox_hasCompactSupport (m : ℕ) : HasCompactSupport (fApprox m) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -((m : ℝ) + 3)) (b := (m : ℝ) + 3)) ?_
  intro v hv
  rw [Function.mem_support] at hv
  by_contra hnot
  rw [mem_Icc] at hnot
  push Not at hnot
  have hab : (m : ℝ) + 2 + 1 ≤ |v| := by
    by_cases h1 : -((m : ℝ) + 3) ≤ v
    · have h2 : (m : ℝ) + 3 < v := hnot h1
      rw [abs_of_pos (by linarith)]; linarith
    · push Not at h1
      rw [abs_of_neg (by linarith)]; linarith
  exact hv (by simp [fApprox, symCutoff_eq_zero hab])

lemma kApprox_contDiff (x t : ℝ) (m : ℕ) : ContDiff ℝ 2 (kApprox x t m) := by
  have hf : ContDiff ℝ 2 (fun u : ℝ => (fApprox m (u - Real.log x) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp ((fApprox_contDiff m).comp (contDiff_id.sub contDiff_const))
  have he : ContDiff ℝ 2 (fun u : ℝ => Complex.exp (-Complex.I * (t : ℂ) * ((u - Real.log x : ℝ) : ℂ))) :=
    ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_id.sub contDiff_const)))).cexp
  exact hf.mul he

lemma kApprox_hasCompactSupport (x t : ℝ) (m : ℕ) : HasCompactSupport (kApprox x t m) := by
  have h1 : HasCompactSupport (fun u : ℝ => fApprox m (u - Real.log x)) :=
    (fApprox_hasCompactSupport m).comp_homeomorph (Homeomorph.subRight (Real.log x))
  refine HasCompactSupport.of_support_subset_isCompact h1.isCompact ?_
  intro u hu
  rw [Function.mem_support] at hu
  refine subset_tsupport _ ?_
  rw [Function.mem_support]
  intro h0; exact hu (by simp [kApprox, h0])

/-! ## 2. Uniform `L¹` Second-Derivative Bound & Uniform Fourier Decay -/

lemma symCutoff_deriv_bounds :
    ∃ M₁ M₂ : ℝ, 0 < M₁ ∧ 0 < M₂ ∧ ∀ (R v : ℝ),
      |deriv (symCutoff R) v| ≤ M₁ ∧ |deriv (deriv (symCutoff R)) v| ≤ M₂ ∧
      ((|v| < R ∨ R + 1 < |v|) → deriv (symCutoff R) v = 0 ∧ deriv (deriv (symCutoff R)) v = 0) := by
  have hg := Zeta23.Taper.gevreyProfile_rhoTwo
  set B₁ : ℝ := 2 * Real.exp 8 * (36 / Real.exp 1) ^ 1 * (1 : ℝ) ^ ((2 : ℝ) * 1)
  set B₂ : ℝ := 2 * Real.exp 8 * (36 / Real.exp 1) ^ 2 * (2 : ℝ) ^ ((2 : ℝ) * 2)
  have hB1 : ∀ y : ℝ, |deriv Zeta23.Taper.rhoTwo y| ≤ B₁ := fun y => by
    have := hg.bound 1 le_rfl y; simpa [iteratedDeriv_one, B₁] using this
  have hB2 : ∀ y : ℝ, |deriv (deriv Zeta23.Taper.rhoTwo) y| ≤ B₂ := fun y => by
    have := hg.bound 2 (by norm_num) y
    have h2 : iteratedDeriv 2 Zeta23.Taper.rhoTwo y = deriv (deriv Zeta23.Taper.rhoTwo) y := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    simpa [h2, B₂] using this
  have hB1_nn : 0 ≤ B₁ := by positivity
  have hB2_nn : 0 ≤ B₂ := by positivity
  refine ⟨2 * B₁ + 1, 2 * B₂ + 2 * B₁ ^ 2 + 1, by positivity, by positivity, fun R v => ?_⟩
  have hr_diff : Differentiable ℝ Zeta23.Taper.rhoTwo :=
    (Zeta23.Taper.rhoTwo_taper.contDiff.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)).differentiable (by norm_num)
  have hr'_diff : Differentiable ℝ (deriv Zeta23.Taper.rhoTwo) := by
    have h2 := Zeta23.Taper.rhoTwo_taper.contDiff.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)
    exact ((contDiff_succ_iff_deriv (n := 1)).mp h2).2.2.differentiable (by norm_num)
  have hd1 : ∀ u : ℝ, HasDerivAt (symCutoff R)
      (-deriv Zeta23.Taper.rhoTwo (R + 1 - u) * Zeta23.Taper.rhoTwo (R + 1 + u) +
        Zeta23.Taper.rhoTwo (R + 1 - u) * deriv Zeta23.Taper.rhoTwo (R + 1 + u)) u := by
    intro u
    have ha : HasDerivAt (fun w : ℝ => Zeta23.Taper.rhoTwo (R + 1 - w)) (-deriv Zeta23.Taper.rhoTwo (R + 1 - u)) u := by
      have h := (hr_diff (R + 1 - u)).hasDerivAt.comp u ((hasDerivAt_const u (R + 1)).sub (hasDerivAt_id u))
      simpa [Function.comp_def] using h
    have hb : HasDerivAt (fun w : ℝ => Zeta23.Taper.rhoTwo (R + 1 + w)) (deriv Zeta23.Taper.rhoTwo (R + 1 + u)) u := by
      have h := (hr_diff (R + 1 + u)).hasDerivAt.comp u ((hasDerivAt_const u (R + 1)).add (hasDerivAt_id u))
      simpa [Function.comp_def] using h
    exact ha.mul hb
  have hd1_eq : deriv (symCutoff R) = fun u : ℝ =>
      -deriv Zeta23.Taper.rhoTwo (R + 1 - u) * Zeta23.Taper.rhoTwo (R + 1 + u) +
        Zeta23.Taper.rhoTwo (R + 1 - u) * deriv Zeta23.Taper.rhoTwo (R + 1 + u) :=
    funext fun u => (hd1 u).deriv
  have hd2 : HasDerivAt (deriv (symCutoff R))
      (deriv (deriv Zeta23.Taper.rhoTwo) (R + 1 - v) * Zeta23.Taper.rhoTwo (R + 1 + v) -
        2 * deriv Zeta23.Taper.rhoTwo (R + 1 - v) * deriv Zeta23.Taper.rhoTwo (R + 1 + v) +
        Zeta23.Taper.rhoTwo (R + 1 - v) * deriv (deriv Zeta23.Taper.rhoTwo) (R + 1 + v)) v := by
    rw [hd1_eq]
    have ha0 : HasDerivAt (fun w : ℝ => Zeta23.Taper.rhoTwo (R + 1 - w)) (-deriv Zeta23.Taper.rhoTwo (R + 1 - v)) v := by
      have h := (hr_diff (R + 1 - v)).hasDerivAt.comp v ((hasDerivAt_const v (R + 1)).sub (hasDerivAt_id v))
      simpa [Function.comp_def] using h
    have hb0 : HasDerivAt (fun w : ℝ => Zeta23.Taper.rhoTwo (R + 1 + w)) (deriv Zeta23.Taper.rhoTwo (R + 1 + v)) v := by
      have h := (hr_diff (R + 1 + v)).hasDerivAt.comp v ((hasDerivAt_const v (R + 1)).add (hasDerivAt_id v))
      simpa [Function.comp_def] using h
    have ha1 : HasDerivAt (fun w : ℝ => -deriv Zeta23.Taper.rhoTwo (R + 1 - w))
        (deriv (deriv Zeta23.Taper.rhoTwo) (R + 1 - v)) v := by
      have h := ((hr'_diff (R + 1 - v)).hasDerivAt.comp v ((hasDerivAt_const v (R + 1)).sub (hasDerivAt_id v))).neg
      simpa [Function.comp_def, Pi.neg_def] using h
    have hb1 : HasDerivAt (fun w : ℝ => deriv Zeta23.Taper.rhoTwo (R + 1 + w))
        (deriv (deriv Zeta23.Taper.rhoTwo) (R + 1 + v)) v := by
      have h := (hr'_diff (R + 1 + v)).hasDerivAt.comp v ((hasDerivAt_const v (R + 1)).add (hasDerivAt_id v))
      simpa [Function.comp_def] using h
    convert (ha1.mul hb0).add (ha0.mul hb1) using 1; ring
  have hm1 := rhoTwo_mem_Icc (R + 1 - v)
  have hm2 := rhoTwo_mem_Icc (R + 1 + v)
  refine ⟨?_, ?_, ?_⟩
  · rw [(hd1 v).deriv]
    calc |-deriv Zeta23.Taper.rhoTwo (R + 1 - v) * Zeta23.Taper.rhoTwo (R + 1 + v) +
            Zeta23.Taper.rhoTwo (R + 1 - v) * deriv Zeta23.Taper.rhoTwo (R + 1 + v)|
        ≤ |-deriv Zeta23.Taper.rhoTwo (R + 1 - v) * Zeta23.Taper.rhoTwo (R + 1 + v)| +
          |Zeta23.Taper.rhoTwo (R + 1 - v) * deriv Zeta23.Taper.rhoTwo (R + 1 + v)| := abs_add_le _ _
      _ = |deriv Zeta23.Taper.rhoTwo (R + 1 - v)| * Zeta23.Taper.rhoTwo (R + 1 + v) +
          Zeta23.Taper.rhoTwo (R + 1 - v) * |deriv Zeta23.Taper.rhoTwo (R + 1 + v)| := by
          rw [abs_mul, abs_neg, abs_of_nonneg hm2.1, abs_mul, abs_of_nonneg hm1.1]
      _ ≤ B₁ * 1 + 1 * B₁ := add_le_add (mul_le_mul (hB1 _) hm2.2 hm2.1 hB1_nn)
            (mul_le_mul hm1.2 (hB1 _) (abs_nonneg _) zero_le_one)
      _ ≤ 2 * B₁ + 1 := by linarith
  · rw [hd2.deriv]
    have htri := abs_add_le
      (deriv (deriv Zeta23.Taper.rhoTwo) (R + 1 - v) * Zeta23.Taper.rhoTwo (R + 1 + v) -
        2 * deriv Zeta23.Taper.rhoTwo (R + 1 - v) * deriv Zeta23.Taper.rhoTwo (R + 1 + v))
      (Zeta23.Taper.rhoTwo (R + 1 - v) * deriv (deriv Zeta23.Taper.rhoTwo) (R + 1 + v))
    have htri2 := abs_sub
      (deriv (deriv Zeta23.Taper.rhoTwo) (R + 1 - v) * Zeta23.Taper.rhoTwo (R + 1 + v))
      (2 * deriv Zeta23.Taper.rhoTwo (R + 1 - v) * deriv Zeta23.Taper.rhoTwo (R + 1 + v))
    have t1 : |deriv (deriv Zeta23.Taper.rhoTwo) (R + 1 - v) * Zeta23.Taper.rhoTwo (R + 1 + v)| ≤ B₂ := by
      rw [abs_mul, abs_of_nonneg hm2.1]; exact (mul_le_mul (hB2 _) hm2.2 hm2.1 hB2_nn).trans (by linarith)
    have t2 : |2 * deriv Zeta23.Taper.rhoTwo (R + 1 - v) * deriv Zeta23.Taper.rhoTwo (R + 1 + v)| ≤ 2 * B₁ ^ 2 := by
      rw [abs_mul, abs_mul, show |(2 : ℝ)| = 2 by norm_num, mul_assoc, sq]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (hB1 _) (hB1 _) (abs_nonneg _) hB1_nn) (by norm_num)
    have t3 : |Zeta23.Taper.rhoTwo (R + 1 - v) * deriv (deriv Zeta23.Taper.rhoTwo) (R + 1 + v)| ≤ B₂ := by
      rw [abs_mul, abs_of_nonneg hm1.1]; exact (mul_le_mul hm1.2 (hB2 _) (abs_nonneg _) zero_le_one).trans (by linarith)
    linarith
  · intro hv
    rcases hv with hlt | hgt
    · have hev : symCutoff R =ᶠ[𝓝 v] fun _ => (1 : ℝ) := by
        filter_upwards [Ioo_mem_nhds (sub_lt_self v (sub_pos.mpr hlt)) (lt_add_of_pos_right v (sub_pos.mpr hlt))] with w hw
        have hwa : |w| ≤ R := by
          have hdw : |w - v| ≤ R - |v| := abs_le.mpr ⟨by linarith [hw.1], by linarith [hw.2]⟩
          have htri : |w| ≤ |w - v| + |v| := by simpa [sub_add_cancel] using abs_add_le (w - v) v
          linarith
        exact symCutoff_eq_one hwa
      have hev' : deriv (symCutoff R) =ᶠ[𝓝 v] fun _ => (0 : ℝ) := by
        filter_upwards [hev.eventuallyEq_nhds] with w hw
        rw [hw.deriv_eq, deriv_const]
      exact ⟨by rw [hev.deriv_eq, deriv_const], by rw [hev'.deriv_eq, deriv_const]⟩
    · have hev : symCutoff R =ᶠ[𝓝 v] fun _ => (0 : ℝ) := by
        filter_upwards [Ioo_mem_nhds (sub_lt_self v (sub_pos.mpr hgt)) (lt_add_of_pos_right v (sub_pos.mpr hgt))] with w hw
        have hwa : R + 1 ≤ |w| := by
          have hdw : |w - v| ≤ |v| - (R + 1) := abs_le.mpr ⟨by linarith [hw.1], by linarith [hw.2]⟩
          have htri : |v| - |w| ≤ |w - v| := by
            rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub v w
          linarith
        exact symCutoff_eq_zero hwa
      have hev' : deriv (symCutoff R) =ᶠ[𝓝 v] fun _ => (0 : ℝ) := by
        filter_upwards [hev.eventuallyEq_nhds] with w hw
        rw [hw.deriv_eq, deriv_const]
      exact ⟨by rw [hev.deriv_eq, deriv_const], by rw [hev'.deriv_eq, deriv_const]⟩

lemma smoothExp_deriv_bounds {ε : ℝ} (hε : 0 < ε) (v : ℝ) :
    |deriv (smoothExp ε) v| ≤ Real.exp (-|v|) ∧
    |deriv (deriv (smoothExp ε)) v| ≤ Real.exp (-|v|) + ε ^ 2 / (v ^ 2 + ε ^ 2) ^ ((3 : ℝ) / 2) := by
  let s : ℝ → ℝ := fun u => Real.sqrt (u ^ 2 + ε ^ 2)
  have hs_pos : ∀ u : ℝ, 0 < s u := fun u => Real.sqrt_pos.mpr (by positivity)
  have hs_d : ∀ u : ℝ, HasDerivAt s (u / s u) u := fun u => by
    have h1 : HasDerivAt (fun w : ℝ => w ^ 2 + ε ^ 2) (2 * u) u := by
      simpa using (hasDerivAt_pow 2 u).add_const (ε ^ 2)
    have h2 := h1.sqrt (ne_of_gt (by positivity))
    dsimp only [s]
    convert h2 using 1; field_simp [(hs_pos u).ne']
  have hg1 : ∀ u : ℝ, HasDerivAt (smoothExp ε) (-(u / s u) * smoothExp ε u) u := fun u => by
    have h := (hs_d u).neg.exp
    unfold smoothExp; simpa [s, Pi.neg_def, mul_comm] using h
  have hg1_eq : deriv (smoothExp ε) = fun u => -(u / s u) * smoothExp ε u := funext fun u => (hg1 u).deriv
  have hsd_d : HasDerivAt (fun u : ℝ => u / s u) (ε ^ 2 / (s v) ^ 3) v := by
    have hq := (hasDerivAt_id v).div (hs_d v) (hs_pos v).ne'
    have hsq : s v * s v = v ^ 2 + ε ^ 2 := Real.mul_self_sqrt (by positivity)
    have hne : s v ≠ 0 := (hs_pos v).ne'
    have hval : (s v - v * (v / s v)) / (s v) ^ 2 = ε ^ 2 / (s v) ^ 3 := by
      field_simp [hne]; nlinarith
    simpa [Pi.div_def, hval] using hq
  have hg2 : HasDerivAt (deriv (smoothExp ε))
      (((v / s v) ^ 2 - ε ^ 2 / (s v) ^ 3) * smoothExp ε v) v := by
    rw [hg1_eq]
    have hm := hsd_d.neg.mul (hg1 v)
    have hval : -(ε ^ 2 / (s v) ^ 3 * smoothExp ε v) + v / s v * (v / s v * smoothExp ε v) =
        ((v / s v) ^ 2 - ε ^ 2 / (s v) ^ 3) * smoothExp ε v := by ring
    simpa [Pi.mul_def, Pi.neg_def, hval] using hm
  have hratio : |v / s v| ≤ 1 := by
    rw [abs_div, abs_of_pos (hs_pos v), div_le_one (hs_pos v)]
    calc |v| = Real.sqrt (v ^ 2) := (Real.sqrt_sq_eq_abs v).symm
      _ ≤ s v := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ε])
  have hpow3 : (s v) ^ 3 = (v ^ 2 + ε ^ 2) ^ ((3 : ℝ) / 2) := by
    dsimp only [s]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity)]; norm_num
  refine ⟨?_, ?_⟩
  · rw [(hg1 v).deriv, abs_mul, abs_neg, abs_of_nonneg (smoothExp_nonneg ε v)]
    exact (mul_le_mul hratio (smoothExp_le_exp_neg_abs ε v) (smoothExp_nonneg ε v) zero_le_one).trans (by rw [one_mul])
  · rw [hg2.deriv, abs_mul, abs_of_nonneg (smoothExp_nonneg ε v), hpow3]
    have h1 : |(v / s v) ^ 2 - ε ^ 2 / (v ^ 2 + ε ^ 2) ^ ((3 : ℝ) / 2)| ≤
        1 + ε ^ 2 / (v ^ 2 + ε ^ 2) ^ ((3 : ℝ) / 2) := by
      have hterm_nn : 0 ≤ ε ^ 2 / (v ^ 2 + ε ^ 2) ^ ((3 : ℝ) / 2) :=
        div_nonneg (sq_nonneg ε) (Real.rpow_nonneg (by positivity) _)
      calc |(v / s v) ^ 2 - ε ^ 2 / (v ^ 2 + ε ^ 2) ^ ((3 : ℝ) / 2)|
          ≤ |(v / s v) ^ 2| + |ε ^ 2 / (v ^ 2 + ε ^ 2) ^ ((3 : ℝ) / 2)| := abs_sub _ _
        _ = |v / s v| ^ 2 + ε ^ 2 / (v ^ 2 + ε ^ 2) ^ ((3 : ℝ) / 2) := by
            rw [abs_pow, abs_of_nonneg hterm_nn]
        _ ≤ 1 ^ 2 + ε ^ 2 / (v ^ 2 + ε ^ 2) ^ ((3 : ℝ) / 2) :=
            add_le_add (pow_le_pow_left₀ (abs_nonneg _) hratio 2) le_rfl
        _ = 1 + ε ^ 2 / (v ^ 2 + ε ^ 2) ^ ((3 : ℝ) / 2) := by norm_num
    have hse1 : smoothExp ε v ≤ 1 := (smoothExp_le_exp_neg_abs ε v).trans (Real.exp_le_one_iff.mpr (by linarith [abs_nonneg v]))
    calc |(v / s v) ^ 2 - ε ^ 2 / (v ^ 2 + ε ^ 2) ^ ((3 : ℝ) / 2)| * smoothExp ε v
        ≤ (1 + ε ^ 2 / (v ^ 2 + ε ^ 2) ^ ((3 : ℝ) / 2)) * smoothExp ε v :=
          mul_le_mul_of_nonneg_right h1 (smoothExp_nonneg ε v)
      _ = smoothExp ε v + (ε ^ 2 / (v ^ 2 + ε ^ 2) ^ ((3 : ℝ) / 2)) * smoothExp ε v := by ring
      _ ≤ Real.exp (-|v|) + (ε ^ 2 / (v ^ 2 + ε ^ 2) ^ ((3 : ℝ) / 2)) * 1 :=
          add_le_add (smoothExp_le_exp_neg_abs ε v) (mul_le_mul_of_nonneg_left hse1 (by positivity))
      _ = Real.exp (-|v|) + ε ^ 2 / (v ^ 2 + ε ^ 2) ^ ((3 : ℝ) / 2) := by rw [mul_one]

/-- Exact integral `∫_ℝ ε² / (v² + ε²)^{3/2} dv = 2` for all `ε > 0`. -/
lemma integral_eps_sq_div_rpow32 {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun v : ℝ => ε ^ 2 / (v ^ 2 + ε ^ 2) ^ ((3 : ℝ) / 2)) ∧
    ∫ v : ℝ, ε ^ 2 / (v ^ 2 + ε ^ 2) ^ ((3 : ℝ) / 2) = 2 := by
  let F : ℝ → ℝ := fun v => v / Real.sqrt (v ^ 2 + ε ^ 2)
  have hderiv : ∀ v : ℝ, HasDerivAt F (ε ^ 2 / (v ^ 2 + ε ^ 2) ^ ((3 : ℝ) / 2)) v := by
    intro v
    have hs_pos : 0 < Real.sqrt (v ^ 2 + ε ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hs_d : HasDerivAt (fun w : ℝ => Real.sqrt (w ^ 2 + ε ^ 2)) (v / Real.sqrt (v ^ 2 + ε ^ 2)) v := by
      have h1 : HasDerivAt (fun w : ℝ => w ^ 2 + ε ^ 2) (2 * v) v := by
        simpa using (hasDerivAt_pow 2 v).add_const (ε ^ 2)
      convert h1.sqrt (ne_of_gt (by positivity)) using 1; field_simp [hs_pos.ne']
    have hq := (hasDerivAt_id v).div hs_d hs_pos.ne'
    have hpow : (v ^ 2 + ε ^ 2) ^ ((3 : ℝ) / 2) = (v ^ 2 + ε ^ 2) * Real.sqrt (v ^ 2 + ε ^ 2) := by
      rw [Real.sqrt_eq_rpow, show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add (by positivity), Real.rpow_one]
    have hsq : Real.sqrt (v ^ 2 + ε ^ 2) * Real.sqrt (v ^ 2 + ε ^ 2) = v ^ 2 + ε ^ 2 :=
      Real.mul_self_sqrt (by positivity)
    have hval : (Real.sqrt (v ^ 2 + ε ^ 2) - v * (v / Real.sqrt (v ^ 2 + ε ^ 2))) / (Real.sqrt (v ^ 2 + ε ^ 2)) ^ 2 =
        ε ^ 2 / (v ^ 2 + ε ^ 2) ^ ((3 : ℝ) / 2) := by
      rw [hpow]; field_simp [hs_pos.ne']; nlinarith
    simpa [F, Pi.div_def, hval] using hq
  have hint : Integrable (fun v : ℝ => ε ^ 2 / (v ^ 2 + ε ^ 2) ^ ((3 : ℝ) / 2)) := by
    have hdom : Integrable (fun v : ℝ => (2 * max (1 / ε) (ε ^ 2)) * (1 + v ^ 2)⁻¹) :=
      integrable_inv_one_add_sq.const_mul _
    have hc : Continuous (fun v : ℝ => ε ^ 2 / (v ^ 2 + ε ^ 2) ^ ((3 : ℝ) / 2)) :=
      continuous_const.div ((by fun_prop : Continuous fun v : ℝ => v ^ 2 + ε ^ 2).rpow_const fun v => Or.inl (ne_of_gt (by positivity)))
        fun v => ne_of_gt (Real.rpow_pos_of_pos (by positivity) _)
    refine hdom.mono' hc.aestronglyMeasurable (Eventually.of_forall fun v => ?_)
    rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg ε) (Real.rpow_nonneg (by positivity) _))]
    rcases le_or_gt |v| 1 with hv | hv
    · have h1 : ε ^ 3 ≤ (v ^ 2 + ε ^ 2) ^ ((3 : ℝ) / 2) := by
        calc ε ^ 3 = (ε ^ 2) ^ ((3 : ℝ) / 2) := by
              rw [← Real.rpow_natCast ε 2, ← Real.rpow_mul hε.le]; norm_num
          _ ≤ (v ^ 2 + ε ^ 2) ^ ((3 : ℝ) / 2) := Real.rpow_le_rpow (by positivity) (by nlinarith [sq_nonneg v]) (by norm_num)
      have h2 : ε ^ 2 / (v ^ 2 + ε ^ 2) ^ ((3 : ℝ) / 2) ≤ 1 / ε := by
        rw [div_le_div_iff₀ (Real.rpow_pos_of_pos (by positivity) _) hε]; nlinarith
      have h3 : (1 / 2 : ℝ) ≤ (1 + v ^ 2)⁻¹ := by
        rw [le_inv_comm₀ (by positivity) (by positivity)]
        have : v ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg v]
        linarith
      have h4 : 1 / ε ≤ max (1 / ε) (ε ^ 2) := le_max_left _ _
      have hmax_nn : 0 ≤ max (1 / ε) (ε ^ 2) := le_trans (by positivity) h4
      nlinarith
    · have hv2 : 1 < v ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg v]
      have h1 : v ^ 2 ≤ (v ^ 2 + ε ^ 2) ^ ((3 : ℝ) / 2) := by
        have h1' : (v ^ 2) ^ (1 : ℝ) ≤ (v ^ 2) ^ ((3 : ℝ) / 2) :=
          Real.rpow_le_rpow_of_exponent_le hv2.le (by norm_num)
        rw [Real.rpow_one] at h1'
        exact h1'.trans (Real.rpow_le_rpow (by positivity) (by nlinarith [sq_nonneg ε]) (by norm_num))
      have h2 : ε ^ 2 / (v ^ 2 + ε ^ 2) ^ ((3 : ℝ) / 2) ≤ ε ^ 2 / v ^ 2 :=
        div_le_div_of_nonneg_left (sq_nonneg ε) (by positivity) h1
      have h3 : 1 / v ^ 2 ≤ 2 * (1 + v ^ 2)⁻¹ := by
        rw [one_div, inv_le_comm₀ (by positivity) (by positivity)]
        have : (2 * (1 + v ^ 2)⁻¹)⁻¹ = (1 + v ^ 2) / 2 := by field_simp
        rw [this]; linarith
      have h4 : ε ^ 2 ≤ max (1 / ε) (ε ^ 2) := le_max_right _ _
      calc ε ^ 2 / (v ^ 2 + ε ^ 2) ^ ((3 : ℝ) / 2) ≤ ε ^ 2 / v ^ 2 := h2
        _ = ε ^ 2 * (1 / v ^ 2) := by ring
        _ ≤ ε ^ 2 * (2 * (1 + v ^ 2)⁻¹) := mul_le_mul_of_nonneg_left h3 (sq_nonneg ε)
        _ = (2 * ε ^ 2) * (1 + v ^ 2)⁻¹ := by ring
        _ ≤ (2 * max (1 / ε) (ε ^ 2)) * (1 + v ^ 2)⁻¹ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have htop : Tendsto F atTop (𝓝 1) := by
    have hev : F =ᶠ[atTop] fun v => (Real.sqrt (1 + (ε * v⁻¹) ^ 2))⁻¹ := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with v hv
      have hv0 : 0 < v := by linarith
      dsimp only [F]
      have hsq : v ^ 2 + ε ^ 2 = v ^ 2 * (1 + (ε * v⁻¹) ^ 2) := by field_simp [hv0.ne']
      rw [hsq, Real.sqrt_mul (sq_nonneg v), Real.sqrt_sq hv0.le, div_mul_eq_div_div, div_self hv0.ne', one_div]
    refine Tendsto.congr' hev.symm ?_
    have h1 : Tendsto (fun v : ℝ => 1 + (ε * v⁻¹) ^ 2) atTop (𝓝 (1 + (ε * 0) ^ 2)) :=
      tendsto_const_nhds.add ((tendsto_inv_atTop_zero.const_mul ε).pow 2)
    have h2 := ((Real.continuous_sqrt.tendsto _).comp h1).inv₀ (by norm_num)
    simpa [Function.comp_def] using h2
  have hbot : Tendsto F atBot (𝓝 (-1)) := by
    have heq : F = fun v => -F (-v) := by ext v; dsimp only [F]; simp [neg_div]
    rw [heq]
    exact (htop.comp tendsto_neg_atBot_atTop).neg
  exact ⟨hint, by linarith [integral_of_hasDerivAt_of_tendsto hderiv hint hbot htop]⟩

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `kApprox 1 4 0` is `C_c²(ℝ)` with compact support. -/
example : ContDiff ℝ 2 (kApprox 1 4 0) ∧ HasCompactSupport (kApprox 1 4 0) :=
  ⟨kApprox_contDiff 1 4 0, kApprox_hasCompactSupport 1 4 0⟩

end HardGapBarrier1.SubHorizonRS2


