/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
/-
Section (`standalone formalization`): Dyadic Pair-Correlation Explicit Formula — Part 1.
Pure-Mathlib Lean 4 (`v4.36.0`), zero `sorry`, zero custom axioms.

Defines the literal dyadic pair-correlation objects from `Zeta23.zetaZeroConfig`
(`montgomeryW`, `dyadicZeros`, `F_raw`, `F_dyad`, `A_T`, `L_full`, `slabZeros`)
and proves:
- Elementary Lorentzian product integral (`integral_lorentzian_prod`)
- `2306.04799` Lemma 3 exact identity (`lemma3_exact_identity`)
- Unit-slab zero-sum decomposition (`zero_sum_slab_bound`)
- Elementary integer Lorentzian sum bound (`int_sum_inv_one_add_sq_le`)
-/
import HardGapBarrier1.SubHorizonRS2.T2B_RS2Defs
import FormalMath.Zeta23.Statement.SeamClosed
import FormalMath.Zeta23.RvM.LocalCount
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.PSeries

set_option autoImplicit false

namespace HardGapBarrier1.SubHorizonRS2

open Complex MeasureTheory Filter Topology Set
open scoped BigOperators ComplexConjugate

noncomputable section

/-! ## 1. Literal Dyadic Pair-Correlation Definitions -/

/-- Dyadic truncated Lorentzian zero sum `A_T(x, t) = ∑_{T < γ ≤ 2T} m_ρ · 2 x^{i γ} / (1 + (t - γ)²)`. -/
def A_T (x T t : ℝ) : ℂ :=
  ∑ ρ ∈ dyadicZeros T, (Zeta23.zeroMult ρ : ℂ) *
    ((2 : ℂ) * Complex.exp (Complex.I * ((ρ.im * Real.log x : ℝ) : ℂ)) /
      (((1 + (t - ρ.im) ^ 2 : ℝ) : ℂ)))

/-- Full Lorentzian zero sum `L_full(x, t) = ∑_ρ m_ρ · 2 x^{i γ_ρ} / (1 + (t - γ_ρ)²)`. -/
def L_full (x t : ℝ) : ℂ :=
  ∑' ρ : Zeta23.zetaZeroConfig.carrier, (Zeta23.zeroMult ρ.1 : ℂ) *
    ((2 : ℂ) * Complex.exp (Complex.I * ((ρ.1.im * Real.log x : ℝ) : ℂ)) /
      (((1 + (t - ρ.1.im) ^ 2 : ℝ) : ℂ)))

/-- Unit-slab zeros `zerosIn k (k + 1)` as a `Finset ℂ`. -/
def slabZeros (k : ℤ) : Finset ℂ := (Zeta23.zerosIn_finite (k : ℝ) ((k : ℝ) + 1)).toFinset

lemma mem_dyadicZeros_iff {T : ℝ} {ρ : ℂ} :
    ρ ∈ dyadicZeros T ↔ Zeta23.IsNontrivialZero ρ ∧ T < ρ.im ∧ ρ.im ≤ 2 * T := by
  simp [dyadicZeros, Zeta23.zerosIn]

lemma mem_slabZeros_iff {k : ℤ} {ρ : ℂ} :
    ρ ∈ slabZeros k ↔ Zeta23.IsNontrivialZero ρ ∧ (k : ℝ) < ρ.im ∧ ρ.im ≤ (k : ℝ) + 1 := by
  simp [slabZeros, Zeta23.zerosIn]

lemma slabZeros_sum_mult (k : ℤ) :
    (∑ ρ ∈ slabZeros k, (Zeta23.zeroMult ρ : ℝ)) = (Zeta23.Ncount (k : ℝ) ((k : ℝ) + 1) : ℝ) := by
  unfold Zeta23.Ncount slabZeros
  rw [finsum_mem_eq_finite_toFinset_sum _ (Zeta23.zerosIn_finite (k : ℝ) ((k : ℝ) + 1))]
  push_cast; rfl

/-- Helper: Bochner integral of a finite sum equals sum of integrals. -/
lemma integral_sum_finset {ι : Type} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i)) :
    Integrable (fun t : ℝ => ∑ i ∈ s, f i t) ∧
    ∫ t : ℝ, (∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t : ℝ, f i t := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨integrable_zero _ _ _, by simp⟩
  | cons a s ha ih =>
    obtain ⟨hs_int, hs_eq⟩ := ih fun i hi => hf i (Finset.mem_cons_of_mem hi)
    simp_rw [Finset.sum_cons]
    exact ⟨(hf a (Finset.mem_cons_self a s)).add hs_int,
      by rw [integral_add (hf a (Finset.mem_cons_self a s)) hs_int, hs_eq]⟩

/-! ## 2. Elementary Lorentzian Product Integral & Lemma 3 -/

private lemma integral_lorentzian_sq :
    ∫ t : ℝ, (4 : ℝ) / (1 + t ^ 2) ^ 2 = 2 * Real.pi := by
  let F : ℝ → ℝ := fun t => 2 * t / (1 + t ^ 2) + 2 * Real.arctan t
  have hderiv : ∀ t : ℝ, HasDerivAt F ((4 : ℝ) / (1 + t ^ 2) ^ 2) t := by
    intro t
    have hden : (1 : ℝ) + t ^ 2 ≠ 0 := ne_of_gt (by positivity)
    have h1 : HasDerivAt (fun u : ℝ => 2 * u / (1 + u ^ 2))
        ((2 * (1 + t ^ 2) - 2 * t * (2 * t)) / (1 + t ^ 2) ^ 2) t := by
      have hnum : HasDerivAt (fun u : ℝ => 2 * u) 2 t := by simpa using (hasDerivAt_id t).const_mul 2
      have hd : HasDerivAt (fun u : ℝ => 1 + u ^ 2) (2 * t) t := by
        simpa using (hasDerivAt_pow 2 t).const_add 1
      exact hnum.div hd hden
    have h2 : HasDerivAt (fun u : ℝ => 2 * Real.arctan u) (2 * (1 / (1 + t ^ 2))) t :=
      (Real.hasDerivAt_arctan t).const_mul 2
    convert h1.add h2 using 1; field_simp [hden]; ring
  have hint : Integrable (fun t : ℝ => (4 : ℝ) / (1 + t ^ 2) ^ 2) := by
    refine (integrable_inv_one_add_sq.const_mul 4).mono'
      ((Continuous.div continuous_const (by fun_prop : Continuous fun t : ℝ => (1 + t ^ 2) ^ 2)
        fun t => ne_of_gt (by positivity)).aestronglyMeasurable) (Eventually.of_forall fun t => ?_)
    rw [Real.norm_of_nonneg (by positivity), div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (by nlinarith [sq_nonneg t])) (by norm_num)
  have hlim_div_top : Tendsto (fun t : ℝ => 2 * t / (1 + t ^ 2)) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_
      (tendsto_const_nhds.div_atTop tendsto_id : Tendsto (fun t : ℝ => (2 : ℝ) / t) atTop (𝓝 0))
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht; positivity
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      rw [div_le_div_iff₀ (by positivity) (by linarith)]; nlinarith
  have hlim_div_bot : Tendsto (fun t : ℝ => 2 * t / (1 + t ^ 2)) atBot (𝓝 0) := by
    have h : (fun t : ℝ => 2 * t / (1 + t ^ 2)) = fun t => -(2 * (-t) / (1 + (-t) ^ 2)) := by
      ext t; simp [neg_div]
    rw [h, ← neg_zero]; exact (hlim_div_top.comp tendsto_neg_atBot_atTop).neg
  have htop : Tendsto F atTop (𝓝 Real.pi) := by
    have h1 := hlim_div_top.add ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).const_mul 2)
    have hval : (0 : ℝ) + 2 * (Real.pi / 2) = Real.pi := by ring
    rwa [hval] at h1
  have hbot : Tendsto F atBot (𝓝 (-Real.pi)) := by
    have h1 := hlim_div_bot.add ((Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).const_mul 2)
    have hval : (0 : ℝ) + 2 * -(Real.pi / 2) = -Real.pi := by ring
    rwa [hval] at h1
  linarith [integral_of_hasDerivAt_of_tendsto hderiv hint hbot htop]

private lemma tendsto_log_ratio_one_add_sq (u : ℝ) :
    Tendsto (fun t : ℝ => Real.log ((1 + t ^ 2) / (1 + (t - u) ^ 2))) atTop (𝓝 0) ∧
    Tendsto (fun t : ℝ => Real.log ((1 + t ^ 2) / (1 + (t - u) ^ 2))) atBot (𝓝 0) := by
  have hstep : ∀ (l : Filter ℝ), (∀ᶠ t : ℝ in l, t ≠ 0) →
      Tendsto (fun t : ℝ => t⁻¹) l (𝓝 0) →
      Tendsto (fun t : ℝ => Real.log ((1 + t ^ 2) / (1 + (t - u) ^ 2))) l (𝓝 0) := by
    intro l hne hinv
    have hrat : Tendsto (fun t : ℝ => (1 + t ^ 2) / (1 + (t - u) ^ 2)) l (𝓝 1) := by
      have hev : (fun t : ℝ => (1 + t ^ 2) / (1 + (t - u) ^ 2)) =ᶠ[l]
          fun t => (t⁻¹ ^ 2 + 1) / (t⁻¹ ^ 2 + (1 - u * t⁻¹) ^ 2) := by
        filter_upwards [hne] with t ht
        have h1 : (1 : ℝ) + t ^ 2 = t ^ 2 * (t⁻¹ ^ 2 + 1) := by field_simp [ht]
        have h2 : (1 : ℝ) + (t - u) ^ 2 = t ^ 2 * (t⁻¹ ^ 2 + (1 - u * t⁻¹) ^ 2) := by
          field_simp [ht]
        rw [h1, h2, mul_div_mul_left _ _ (pow_ne_zero 2 ht)]
      refine Tendsto.congr' hev.symm ?_
      have hnum : Tendsto (fun t : ℝ => t⁻¹ ^ 2 + 1) l (𝓝 (0 ^ 2 + 1)) :=
        (hinv.pow 2).add tendsto_const_nhds
      have hden : Tendsto (fun t : ℝ => t⁻¹ ^ 2 + (1 - u * t⁻¹) ^ 2) l (𝓝 (0 ^ 2 + (1 - u * 0) ^ 2)) :=
        (hinv.pow 2).add ((tendsto_const_nhds.sub (hinv.const_mul u)).pow 2)
      have hdiv := hnum.div hden (by norm_num)
      have hv : ((0 : ℝ) ^ 2 + 1) / ((0 : ℝ) ^ 2 + (1 - u * 0) ^ 2) = 1 := by norm_num
      rwa [hv] at hdiv
    have hc := (Real.continuousAt_log one_ne_zero).tendsto.comp hrat
    simpa [Function.comp_def, Real.log_one] using hc
  exact ⟨hstep atTop (by filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht; linarith) tendsto_inv_atTop_zero,
    hstep atBot (by filter_upwards [eventually_le_atBot (-1 : ℝ)] with t ht; linarith) tendsto_inv_atBot_zero⟩

/-- Exact Lorentzian product integral: `∫_ℝ 4 / ((1 + (t - a)²)(1 + (t - b)²)) dt = 2π w(a - b)`. -/
lemma integral_lorentzian_prod (a b : ℝ) :
    ∫ t : ℝ, (4 : ℝ) / ((1 + (t - a) ^ 2) * (1 + (t - b) ^ 2)) = 2 * Real.pi * montgomeryW (a - b) := by
  have hshift : ∫ t : ℝ, (4 : ℝ) / ((1 + (t - a) ^ 2) * (1 + (t - b) ^ 2)) =
      ∫ t : ℝ, (4 : ℝ) / ((1 + t ^ 2) * (1 + (t - (b - a)) ^ 2)) := by
    rw [← MeasureTheory.integral_add_right_eq_self
      (fun t : ℝ => (4 : ℝ) / ((1 + (t - a) ^ 2) * (1 + (t - b) ^ 2))) a]
    congr 1; ext t
    rw [show t + a - a = t by ring, show t + a - b = t - (b - a) by ring]
  rw [hshift]
  set u : ℝ := b - a
  have hW : montgomeryW (a - b) = montgomeryW u := by
    unfold montgomeryW; congr 1; dsimp only [u]; ring
  rw [hW]
  rcases eq_or_ne u 0 with hu | hu
  · rw [hu]
    have h4 : montgomeryW 0 = 1 := by unfold montgomeryW; norm_num
    rw [h4, mul_one]
    convert integral_lorentzian_sq using 2; ext t; ring
  let G : ℝ → ℝ := fun t =>
    montgomeryW u * (u⁻¹ * Real.log ((1 + t ^ 2) / (1 + (t - u) ^ 2)) + Real.arctan t + Real.arctan (t - u))
  have hderiv : ∀ t : ℝ, HasDerivAt G ((4 : ℝ) / ((1 + t ^ 2) * (1 + (t - u) ^ 2))) t := by
    intro t
    have hd1 : (1 : ℝ) + t ^ 2 ≠ 0 := ne_of_gt (by positivity)
    have hd2 : (1 : ℝ) + (t - u) ^ 2 ≠ 0 := ne_of_gt (by positivity)
    have hlog1 : HasDerivAt (fun s : ℝ => Real.log (1 + s ^ 2)) (2 * t / (1 + t ^ 2)) t := by
      have h : HasDerivAt (fun s : ℝ => 1 + s ^ 2) (2 * t) t := by
        simpa using (hasDerivAt_pow 2 t).const_add 1
      exact h.log hd1
    have hlog2 : HasDerivAt (fun s : ℝ => Real.log (1 + (s - u) ^ 2)) (2 * (t - u) / (1 + (t - u) ^ 2)) t := by
      have hsub : HasDerivAt (fun s : ℝ => s - u) 1 t := (hasDerivAt_id t).sub_const u
      have h : HasDerivAt (fun s : ℝ => 1 + (s - u) ^ 2) (2 * (t - u)) t := by
        simpa using (hsub.pow 2).const_add 1
      exact h.log hd2
    have hlog_eq : (fun s : ℝ => Real.log ((1 + s ^ 2) / (1 + (s - u) ^ 2))) =
        fun s => Real.log (1 + s ^ 2) - Real.log (1 + (s - u) ^ 2) := by
      ext s; exact Real.log_div (ne_of_gt (by positivity)) (ne_of_gt (by positivity))
    have hlog : HasDerivAt (fun s : ℝ => Real.log ((1 + s ^ 2) / (1 + (s - u) ^ 2)))
        (2 * t / (1 + t ^ 2) - 2 * (t - u) / (1 + (t - u) ^ 2)) t := by
      rw [hlog_eq]; exact hlog1.sub hlog2
    have harc2 : HasDerivAt (fun s : ℝ => Real.arctan (s - u)) (1 / (1 + (t - u) ^ 2)) t := by
      have h := (Real.hasDerivAt_arctan (t - u)).comp t ((hasDerivAt_id t).sub_const u)
      simpa [Function.comp_def] using h
    have hcomb := (((hlog.const_mul u⁻¹).add (Real.hasDerivAt_arctan t)).add harc2).const_mul (montgomeryW u)
    convert hcomb using 1
    unfold montgomeryW
    have h4u : (4 : ℝ) + u ^ 2 ≠ 0 := ne_of_gt (by positivity)
    field_simp [hu, hd1, hd2, h4u]; ring
  have hint : Integrable (fun t : ℝ => (4 : ℝ) / ((1 + t ^ 2) * (1 + (t - u) ^ 2))) := by
    refine (integrable_inv_one_add_sq.const_mul 4).mono'
      ((Continuous.div continuous_const
        (by fun_prop : Continuous fun t : ℝ => (1 + t ^ 2) * (1 + (t - u) ^ 2))
        fun t => ne_of_gt (by positivity)).aestronglyMeasurable) (Eventually.of_forall fun t => ?_)
    rw [Real.norm_of_nonneg (by positivity), div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left
      (inv_anti₀ (by positivity) (by nlinarith [sq_nonneg (t - u), sq_nonneg t])) (by norm_num)
  obtain ⟨hltop, hlbot⟩ := tendsto_log_ratio_one_add_sq u
  have hat_sub_top : Tendsto (fun t : ℝ => Real.arctan (t - u)) atTop (𝓝 (Real.pi / 2)) :=
    (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp (tendsto_id.atTop_add tendsto_const_nhds)
  have hat_sub_bot : Tendsto (fun t : ℝ => Real.arctan (t - u)) atBot (𝓝 (-(Real.pi / 2))) :=
    (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp (tendsto_id.atBot_add tendsto_const_nhds)
  have htop : Tendsto G atTop (𝓝 (montgomeryW u * Real.pi)) := by
    have h := (((hltop.const_mul u⁻¹).add (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds)).add
      hat_sub_top).const_mul (montgomeryW u)
    convert h using 2; ring
  have hbot : Tendsto G atBot (𝓝 (montgomeryW u * (-Real.pi))) := by
    have h := (((hlbot.const_mul u⁻¹).add (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds)).add
      hat_sub_bot).const_mul (montgomeryW u)
    convert h using 2; ring
  have h := integral_of_hasDerivAt_of_tendsto hderiv hint hbot htop
  linarith

/-- **`2306.04799` Lemma 3 (Exact Identity):**
For all `x, T : ℝ`, `∫_ℝ ‖A_T(x, T, t)‖² dt = 2π F_raw(x, T)`. -/
theorem lemma3_exact_identity (x T : ℝ) :
    ∫ t : ℝ, ‖A_T x T t‖ ^ 2 = 2 * Real.pi * F_raw x T := by
  have hpt : ∀ t : ℝ, ‖A_T x T t‖ ^ 2 =
      ∑ ρ₁ ∈ dyadicZeros T, ∑ ρ₂ ∈ dyadicZeros T,
        (((Zeta23.zeroMult ρ₁ * Zeta23.zeroMult ρ₂ : ℕ) : ℝ) *
          Real.cos ((ρ₁.im - ρ₂.im) * Real.log x)) *
          ((4 : ℝ) / ((1 + (t - ρ₁.im) ^ 2) * (1 + (t - ρ₂.im) ^ 2))) := by
    intro t
    have hre : ‖A_T x T t‖ ^ 2 = (A_T x T t * conj (A_T x T t)).re := by
      rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [hre]
    unfold A_T
    rw [map_sum, Finset.sum_mul, Complex.re_sum]
    refine Finset.sum_congr rfl fun ρ₁ _ => ?_
    rw [Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun ρ₂ _ => ?_
    rw [map_mul, map_div₀, map_mul, Complex.conj_natCast, Complex.conj_ofNat, Complex.conj_ofReal,
      ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
    have hprod : (Zeta23.zeroMult ρ₁ : ℂ) * ((2 : ℂ) * Complex.exp (Complex.I * ((ρ₁.im * Real.log x : ℝ) : ℂ)) /
          (((1 + (t - ρ₁.im) ^ 2 : ℝ) : ℂ))) *
        ((Zeta23.zeroMult ρ₂ : ℂ) * ((2 : ℂ) * Complex.exp (-Complex.I * ((ρ₂.im * Real.log x : ℝ) : ℂ)) /
          (((1 + (t - ρ₂.im) ^ 2 : ℝ) : ℂ)))) =
        ((((Zeta23.zeroMult ρ₁ * Zeta23.zeroMult ρ₂ : ℕ) : ℝ) *
            ((4 : ℝ) / ((1 + (t - ρ₁.im) ^ 2) * (1 + (t - ρ₂.im) ^ 2))) : ℝ) : ℂ) *
          Complex.exp (((((ρ₁.im - ρ₂.im) * Real.log x : ℝ) : ℂ)) * Complex.I) := by
      have hexp : Complex.exp (Complex.I * ((ρ₁.im * Real.log x : ℝ) : ℂ)) *
          Complex.exp (-Complex.I * ((ρ₂.im * Real.log x : ℝ) : ℂ)) =
          Complex.exp (((((ρ₁.im - ρ₂.im) * Real.log x : ℝ) : ℂ)) * Complex.I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      have hd1 : (((1 + (t - ρ₁.im) ^ 2 : ℝ) : ℂ)) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (by positivity))
      have hd2 : (((1 + (t - ρ₂.im) ^ 2 : ℝ) : ℂ)) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (by positivity))
      rw [← hexp]; push_cast; field_simp [hd1, hd2]; ring
    rw [hprod, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]; ring
  simp_rw [hpt]
  have hint_pair : ∀ ρ₁ ρ₂ : ℂ, Integrable (fun t : ℝ =>
      (((Zeta23.zeroMult ρ₁ * Zeta23.zeroMult ρ₂ : ℕ) : ℝ) *
        Real.cos ((ρ₁.im - ρ₂.im) * Real.log x)) *
        ((4 : ℝ) / ((1 + (t - ρ₁.im) ^ 2) * (1 + (t - ρ₂.im) ^ 2)))) := fun ρ₁ ρ₂ => by
    have hbase : Integrable (fun t : ℝ => (4 : ℝ) / ((1 + (t - ρ₁.im) ^ 2) * (1 + (t - ρ₂.im) ^ 2))) := by
      have h1 : Integrable (fun t : ℝ => (4 : ℝ) / (1 + (t - ρ₁.im) ^ 2)) := by
        simpa [div_eq_mul_inv] using (integrable_inv_one_add_sq.comp_sub_right ρ₁.im).const_mul 4
      refine h1.mono' ((Continuous.div continuous_const
        (by fun_prop : Continuous fun t : ℝ => (1 + (t - ρ₁.im) ^ 2) * (1 + (t - ρ₂.im) ^ 2))
        fun t => ne_of_gt (by positivity)).aestronglyMeasurable) (Eventually.of_forall fun t => ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith [sq_nonneg (t - ρ₁.im), sq_nonneg (t - ρ₂.im)])
    exact hbase.const_mul _
  have houter := integral_sum_finset (dyadicZeros T)
    (fun ρ₁ t => ∑ ρ₂ ∈ dyadicZeros T, (((Zeta23.zeroMult ρ₁ * Zeta23.zeroMult ρ₂ : ℕ) : ℝ) *
      Real.cos ((ρ₁.im - ρ₂.im) * Real.log x)) * ((4 : ℝ) / ((1 + (t - ρ₁.im) ^ 2) * (1 + (t - ρ₂.im) ^ 2))))
    (fun ρ₁ _ => (integral_sum_finset (dyadicZeros T) _ (fun ρ₂ _ => hint_pair ρ₁ ρ₂)).1)
  rw [houter.2]
  unfold F_raw
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ρ₁ _ => ?_
  rw [(integral_sum_finset (dyadicZeros T) _ (fun ρ₂ _ => hint_pair ρ₁ ρ₂)).2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ρ₂ _ => ?_
  rw [integral_const_mul, integral_lorentzian_prod]; ring

/-! ## 3. Unit-Slab Decomposition & Integer Lorentzian Sum -/

/-- Each nontrivial zero belongs to the unique unit slab `k = ⌈ρ.im⌉ - 1`. -/
def slabOf (ρ : Zeta23.zetaZeroConfig.carrier) : ℤ := ⌈ρ.1.im⌉ - 1

lemma mem_slabZeros_slabOf (ρ : Zeta23.zetaZeroConfig.carrier) :
    ρ.1 ∈ slabZeros (slabOf ρ) := by
  rw [mem_slabZeros_iff]
  refine ⟨ρ.2, ?_, ?_⟩
  · have h := Int.ceil_lt_add_one ρ.1.im; unfold slabOf; push_cast; linarith
  · have h := Int.le_ceil ρ.1.im; unfold slabOf; push_cast; linarith

/-- Summing a nonnegative function over all nontrivial zeros is bounded by the sum over unit slabs. -/
lemma zero_sum_slab_bound {g : ℂ → ℝ} (hg : ∀ z, 0 ≤ g z)
    (hsum : Summable (fun k : ℤ => ∑ z ∈ slabZeros k, g z)) :
    Summable (fun ρ : Zeta23.zetaZeroConfig.carrier => g ρ.1) ∧
    (∑' ρ : Zeta23.zetaZeroConfig.carrier, g ρ.1) ≤ ∑' k : ℤ, ∑ z ∈ slabZeros k, g z := by
  have hfin : ∀ s : Finset Zeta23.zetaZeroConfig.carrier,
      ∑ ρ ∈ s, g ρ.1 ≤ ∑' k : ℤ, ∑ z ∈ slabZeros k, g z := by
    intro s
    set K : Finset ℤ := s.image slabOf
    have h1 : ∑ ρ ∈ s, g ρ.1 = ∑ k ∈ K, ∑ ρ ∈ s.filter (fun ρ => slabOf ρ = k), g ρ.1 :=
      (Finset.sum_fiberwise_of_maps_to (fun ρ hρ => Finset.mem_image_of_mem slabOf hρ) _).symm
    rw [h1]
    have h2 : ∑ k ∈ K, ∑ ρ ∈ s.filter (fun ρ => slabOf ρ = k), g ρ.1 ≤
        ∑ k ∈ K, ∑ z ∈ slabZeros k, g z := by
      refine Finset.sum_le_sum fun k _ => ?_
      have hinj : Set.InjOn (fun ρ : Zeta23.zetaZeroConfig.carrier => ρ.1)
          (s.filter (fun ρ => slabOf ρ = k)) := fun _ _ _ _ h => Subtype.ext h
      have hsub : (s.filter (fun ρ => slabOf ρ = k)).image Subtype.val ⊆ slabZeros k := by
        intro z hz
        rcases Finset.mem_image.mp hz with ⟨ρ, hρ, rfl⟩
        rw [← (Finset.mem_filter.mp hρ).2]
        exact mem_slabZeros_slabOf ρ
      calc ∑ ρ ∈ s.filter (fun ρ => slabOf ρ = k), g ρ.1
          = ∑ z ∈ (s.filter (fun ρ => slabOf ρ = k)).image Subtype.val, g z :=
            (Finset.sum_image (fun a ha b hb hab => hinj ha hb hab)).symm
        _ ≤ ∑ z ∈ slabZeros k, g z := Finset.sum_le_sum_of_subset_of_nonneg hsub fun z _ _ => hg z
    exact h2.trans (hsum.sum_le_tsum K fun k _ => Finset.sum_nonneg fun z _ => hg z)
  have hsb : Summable (fun ρ : Zeta23.zetaZeroConfig.carrier => g ρ.1) :=
    summable_of_sum_le (fun ρ => hg ρ.1) hfin
  exact ⟨hsb, hsb.tsum_le_of_sum_le hfin⟩

/-- Elementary sum bound: `∑' n : ℕ, 1 / (1 + n²) ≤ 4`. -/
lemma nat_sum_inv_one_add_sq_le :
    Summable (fun n : ℕ => (1 : ℝ) / (1 + (n : ℝ) ^ 2)) ∧
    (∑' n : ℕ, (1 : ℝ) / (1 + (n : ℝ) ^ 2)) ≤ 4 := by
  have htel : HasSum (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1) - (1 : ℝ) / ((n : ℝ) + 2)) 1 := by
    rw [hasSum_iff_tendsto_nat_of_nonneg]
    · have hsum : ∀ N : ℕ, ∑ n ∈ Finset.range N, ((1 : ℝ) / ((n : ℝ) + 1) - (1 : ℝ) / ((n : ℝ) + 2)) =
          1 - 1 / ((N : ℝ) + 1) := by
        intro N
        induction N with
        | zero => simp
        | succ N ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
      simp_rw [hsum]
      have h0 : Tendsto (fun N : ℕ => (1 : ℝ) / ((N : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using tendsto_const_nhds.sub h0
    · intro n
      exact sub_nonneg.mpr (div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith))
  have hle : ∀ n : ℕ, (1 : ℝ) / (1 + (n : ℝ) ^ 2) ≤
      4 * ((1 : ℝ) / ((n : ℝ) + 1) - (1 : ℝ) / ((n : ℝ) + 2)) := by
    intro n
    have heq : (1 : ℝ) / ((n : ℝ) + 1) - (1 : ℝ) / ((n : ℝ) + 2) =
        1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by field_simp; ring
    rw [heq, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg ((n : ℝ) - 1 / 2)]
  have hsm := Summable.of_nonneg_of_le (fun _ => by positivity) hle (htel.summable.mul_left 4)
  refine ⟨hsm, (hsm.tsum_le_tsum hle (htel.summable.mul_left 4)).trans ?_⟩
  rw [tsum_mul_left, htel.tsum_eq, mul_one]

/-- Integer sum bound: `∀ t : ℝ, ∑' k : ℤ, 1 / (1 + (t - k)²) ≤ 32`. -/
lemma int_sum_inv_one_add_sq_le (t : ℝ) :
    Summable (fun k : ℤ => (1 : ℝ) / (1 + (t - (k : ℝ)) ^ 2)) ∧
    (∑' k : ℤ, (1 : ℝ) / (1 + (t - (k : ℝ)) ^ 2)) ≤ 32 := by
  set m : ℤ := ⌊t⌋
  have hm0 : (0 : ℝ) ≤ t - (m : ℝ) := sub_nonneg.mpr (Int.floor_le t)
  have hm1 : t - (m : ℝ) < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one t)
  have hnat := nat_sum_inv_one_add_sq_le
  have hsh : ∀ k : ℤ, (1 : ℝ) / (1 + (t - ((m + k : ℤ) : ℝ)) ^ 2) ≤
      4 * ((1 : ℝ) / (1 + (k.natAbs : ℝ) ^ 2)) := by
    intro k
    have hka : (k.natAbs : ℝ) = |(k : ℝ)| := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    rw [hka, sq_abs]
    have hq : 1 + (k : ℝ) ^ 2 ≤ 4 * (1 + (t - ((m + k : ℤ) : ℝ)) ^ 2) := by
      push_cast
      have hde : (k : ℝ) = (t - (m : ℝ)) - (t - ((m : ℝ) + (k : ℝ))) := by ring
      have hsq : (t - (m : ℝ)) ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg ((t - (m : ℝ)) + (t - ((m : ℝ) + (k : ℝ))))]
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  have hpos_sum : Summable (fun n : ℕ => (4 : ℝ) * ((1 : ℝ) / (1 + (((n : ℤ) + 1).natAbs : ℝ) ^ 2))) := by
    have heq : (fun n : ℕ => (4 : ℝ) * ((1 : ℝ) / (1 + (((n : ℤ) + 1).natAbs : ℝ) ^ 2))) =
        fun n : ℕ => (4 : ℝ) * ((1 : ℝ) / (1 + ((n + 1 : ℕ) : ℝ) ^ 2)) := by
      ext n; have hna : ((n : ℤ) + 1).natAbs = n + 1 := by omega
      rw [hna]
    rw [heq]; exact ((summable_nat_add_iff 1).mpr hnat.1).mul_left 4
  have hneg_sum : Summable (fun n : ℕ => (4 : ℝ) * ((1 : ℝ) / (1 + ((-((n : ℤ) + 1)).natAbs : ℝ) ^ 2))) :=
    hpos_sum.congr fun n => by rw [Int.natAbs_neg]
  have hsum_abs : Summable (fun k : ℤ => (4 : ℝ) * ((1 : ℝ) / (1 + (k.natAbs : ℝ) ^ 2))) := by
    rw [summable_int_iff_summable_nat_and_neg]
    exact ⟨(hnat.1.mul_left 4).congr fun n => by simp,
      (hnat.1.mul_left 4).congr fun n => by rw [Int.natAbs_neg]; simp⟩
  have hsum_sh : Summable (fun k : ℤ => (1 : ℝ) / (1 + (t - ((m + k : ℤ) : ℝ)) ^ 2)) :=
    Summable.of_nonneg_of_le (fun _ => by positivity) hsh hsum_abs
  have hsum_orig : Summable (fun k : ℤ => (1 : ℝ) / (1 + (t - (k : ℝ)) ^ 2)) :=
    (Equiv.addLeft m).summable_iff.mp hsum_sh
  refine ⟨hsum_orig, ?_⟩
  rw [← (Equiv.addLeft m).tsum_eq]
  change (∑' k : ℤ, (1 : ℝ) / (1 + (t - ((m + k : ℤ) : ℝ)) ^ 2)) ≤ 32
  refine (hsum_sh.tsum_le_tsum hsh hsum_abs).trans ?_
  rw [tsum_of_add_one_of_neg_add_one (f := fun k : ℤ => (4 : ℝ) * ((1 : ℝ) / (1 + (k.natAbs : ℝ) ^ 2)))
    hpos_sum hneg_sum]
  have h1 : (∑' n : ℕ, (4 : ℝ) * ((1 : ℝ) / (1 + (((n : ℤ) + 1).natAbs : ℝ) ^ 2))) ≤ 12 := by
    have heq : (fun n : ℕ => (4 : ℝ) * ((1 : ℝ) / (1 + (((n : ℤ) + 1).natAbs : ℝ) ^ 2))) =
        fun n : ℕ => (4 : ℝ) * ((1 : ℝ) / (1 + ((n + 1 : ℕ) : ℝ) ^ 2)) := by
      ext n; have hna : ((n : ℤ) + 1).natAbs = n + 1 := by omega
      rw [hna]
    rw [heq, tsum_mul_left]
    have hshift := hnat.1.tsum_eq_zero_add
    simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, div_one] at hshift
    linarith [hnat.2]
  have h2 : (∑' n : ℕ, (4 : ℝ) * ((1 : ℝ) / (1 + ((-((n : ℤ) + 1)).natAbs : ℝ) ^ 2))) ≤ 12 := by
    have heq : (fun n : ℕ => (4 : ℝ) * ((1 : ℝ) / (1 + ((-((n : ℤ) + 1)).natAbs : ℝ) ^ 2))) =
        fun n : ℕ => (4 : ℝ) * ((1 : ℝ) / (1 + (((n : ℤ) + 1).natAbs : ℝ) ^ 2)) := by
      ext n; rw [Int.natAbs_neg]
    rw [heq]; exact h1
  have h0 : (4 : ℝ) * ((1 : ℝ) / (1 + ((0 : ℤ).natAbs : ℝ) ^ 2)) = 4 := by norm_num
  linarith

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `lemma3_exact_identity` holds unconditionally at `x = 1, T = 1`. -/
example : ∫ t : ℝ, ‖A_T 1 1 t‖ ^ 2 = 2 * Real.pi * F_raw 1 1 :=
  lemma3_exact_identity 1 1

end HardGapBarrier1.SubHorizonRS2
