/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import HardGapBarrier1.T1_Defs
import HardGapBarrier1.T1_CertsAndSeam
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Barrier 1 Section — Block-Phase Variance `v₁` Regularity & 2-Periodic Circle Lift

100% Mathlib-only analytic foundation for `blockPhaseVar m.ν` (`UncorrelatedBlockPhaseModel`,
`supp(ν) ⊆ [-1/4, 1/4]`, `v_max < 1`):
1. Double-integral identity `v₁(ν; α) = 2 ∬ sin²(π α (θ₂ - θ₁)) dν(θ₁) dν(θ₂)`.
2. Jordan's bound `|d| ≤ (1/2) |sin(π d)|` (`|d| ≤ 1/2`), yielding:
   - `0 ≤ v₁(α) ≤ v₁(1) ≤ v_max < 1` on `[-1, 1]`,
   - `v₁(α) ≤ (π² / 2) v₁(1) α²` on `ℝ`,
   - `C²` regularity (`hasDerivAt_blockPhaseVar`, `hasDerivAt_blockPhaseVarDeriv`),
   - `|v₁'(α)| ≤ (π² / 2) v₁(1)` on `[-1, 1]` and `|v₁''(α)| ≤ (π² / 2) v₁(1)` on `ℝ`.
3. Even 2-periodic lift `v1Circle m : AddCircle (2 : ℝ) → ℝ` (continuous, even, `0 ≤ v₁ ≤ m.v1`)
   and odd derivative lift `v1DerivCircle m : AddCircle (2 : ℝ) → ℝ`.
-/

set_option autoImplicit false

open scoped BigOperators ENNReal
open Complex MeasureTheory Set AddCircle Filter Topology

namespace HardGapBarrier1.AdjointConservation

noncomputable section

/-- Canonical positivity witness `0 < (2 : ℝ)` for the 2-periodic circle `AddCircle (2 : ℝ)`. -/
instance fact_two_pos_t2c : Fact (0 < (2 : ℝ)) := ⟨by norm_num⟩

/-- Normalized Haar probability measure on `AddCircle (2 : ℝ)`. -/
abbrev haar2 : Measure (AddCircle (2 : ℝ)) := @AddCircle.haarAddCircle (2 : ℝ) _

/-- Double-integral identity `v₁(ν; α) = 2 ∬ sin²(π α (θ₂ - θ₁)) dν(θ₁) dν(θ₂)`. -/
theorem blockPhaseVar_eq_double_integral (ν : Measure ℝ) [IsProbabilityMeasure ν] (α : ℝ) :
    blockPhaseVar ν α =
      ∫ p : ℝ × ℝ, 2 * Real.sin (Real.pi * α * (p.2 - p.1)) ^ 2 ∂(ν.prod ν) := by
  let f : ℝ → ℂ := fun θ => Complex.exp ((2 * Real.pi * α * θ : ℝ) * Complex.I)
  have hf_norm : ∀ θ : ℝ, ‖f θ‖ = 1 := fun θ => Complex.norm_exp_ofReal_mul_I _
  have hf_cont : Continuous f := by fun_prop
  have hf_int : Integrable f ν :=
    Integrable.of_bound hf_cont.aestronglyMeasurable 1
      (Eventually.of_forall fun θ => by rw [hf_norm θ])
  have hpt : ∀ θ₁ θ₂ : ℝ,
      2 * Real.sin (Real.pi * α * (θ₂ - θ₁)) ^ 2 =
        1 - (f θ₂ * starRingEnd ℂ (f θ₁)).re := by
    intro θ₁ θ₂
    have h1 := norm_sq_exp_sub_exp_I (2 * Real.pi * α * θ₂) (2 * Real.pi * α * θ₁)
    have harg : (2 * Real.pi * α * θ₂ - 2 * Real.pi * α * θ₁) / 2 =
        Real.pi * α * (θ₂ - θ₁) := by ring
    rw [harg] at h1
    have h2 : ‖f θ₂ - f θ₁‖ ^ 2 = 2 - 2 * (f θ₂ * starRingEnd ℂ (f θ₁)).re := by
      have hn1 : ‖f θ₁‖ ^ 2 = 1 := by rw [hf_norm θ₁]; norm_num
      have hn2 : ‖f θ₂‖ ^ 2 = 1 := by rw [hf_norm θ₂]; norm_num
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_eq_norm_sq,
        Complex.normSq_eq_norm_sq, hn1, hn2]
      ring
    change ‖f θ₂ - f θ₁‖ ^ 2 = 4 * Real.sin (Real.pi * α * (θ₂ - θ₁)) ^ 2 at h1
    linarith
  have h_cont_c : Continuous (fun p : ℝ × ℝ => f p.2 * starRingEnd ℂ (f p.1)) := by
    exact (hf_cont.comp continuous_snd).mul (Complex.continuous_conj.comp (hf_cont.comp continuous_fst))
  have h_int_c : Integrable (fun p : ℝ × ℝ => f p.2 * starRingEnd ℂ (f p.1)) (ν.prod ν) :=
    Integrable.of_bound h_cont_c.aestronglyMeasurable 1 (Eventually.of_forall fun p => by
      rw [norm_mul, Complex.norm_conj, hf_norm, hf_norm, mul_one])
  have h_int_re : Integrable (fun p : ℝ × ℝ => (f p.2 * starRingEnd ℂ (f p.1)).re) (ν.prod ν) :=
    Complex.reCLM.integrable_comp h_int_c
  simp_rw [hpt]
  rw [integral_sub (integrable_const 1) h_int_re, integral_const, probReal_univ, one_smul]
  have h_re_pull : ∫ p : ℝ × ℝ, (f p.2 * starRingEnd ℂ (f p.1)).re ∂(ν.prod ν) =
      (∫ p : ℝ × ℝ, f p.2 * starRingEnd ℂ (f p.1) ∂(ν.prod ν)).re :=
    Complex.reCLM.integral_comp_comm h_int_c
  rw [h_re_pull]
  have h_prod_mul : ∫ p : ℝ × ℝ, f p.2 * starRingEnd ℂ (f p.1) ∂(ν.prod ν) =
      (∫ θ₂ : ℝ, f θ₂ ∂ν) * starRingEnd ℂ (∫ θ₁ : ℝ, f θ₁ ∂ν) := by
    have h_comm : (fun p : ℝ × ℝ => f p.2 * starRingEnd ℂ (f p.1)) =
        fun p => starRingEnd ℂ (f p.1) * f p.2 := by ext p; ring
    rw [h_comm, integral_prod_mul (f := fun θ₁ => starRingEnd ℂ (f θ₁)) (g := f), mul_comm]
    congr 1
    exact Complex.conjCLE.toContinuousLinearMap.integral_comp_comm hf_int
  rw [h_prod_mul, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rfl

lemma blockPhaseVar_even (ν : Measure ℝ) [IsProbabilityMeasure ν] (α : ℝ) :
    blockPhaseVar ν (-α) = blockPhaseVar ν α := by
  rw [blockPhaseVar_eq_double_integral, blockPhaseVar_eq_double_integral]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  dsimp only
  have : Real.pi * -α * (p.2 - p.1) = -(Real.pi * α * (p.2 - p.1)) := by ring
  rw [this, Real.sin_neg, neg_sq]

lemma blockPhaseVar_zero (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    blockPhaseVar ν 0 = 0 := by
  rw [blockPhaseVar_eq_double_integral]; simp

lemma blockPhaseVar_nonneg (ν : Measure ℝ) [IsProbabilityMeasure ν] (α : ℝ) :
    0 ≤ blockPhaseVar ν α := by
  rw [blockPhaseVar_eq_double_integral]
  exact integral_nonneg fun p => by positivity

lemma ae_prod_mem_quarter (m : UncorrelatedBlockPhaseModel) :
    ∀ᵐ p : ℝ × ℝ ∂(m.ν.prod m.ν),
      p.1 ∈ Set.Icc (-(1 / 4 : ℝ)) (1 / 4) ∧ p.2 ∈ Set.Icc (-(1 / 4 : ℝ)) (1 / 4) := by
  have : IsProbabilityMeasure m.ν := m.hprob
  have hprod : (m.ν.prod m.ν) ((Set.Icc (-(1 / 4 : ℝ)) (1 / 4)) ×ˢ (Set.Icc (-(1 / 4 : ℝ)) (1 / 4)))ᶜ = 0 := by
    have hsub : ((Set.Icc (-(1 / 4 : ℝ)) (1 / 4)) ×ˢ (Set.Icc (-(1 / 4 : ℝ)) (1 / 4)))ᶜ ⊆
        ((Set.Icc (-(1 / 4 : ℝ)) (1 / 4))ᶜ ×ˢ Set.univ) ∪
        (Set.univ ×ˢ (Set.Icc (-(1 / 4 : ℝ)) (1 / 4))ᶜ) := by
      intro p hp
      simp only [Set.mem_compl_iff, Set.mem_prod, not_and_or] at hp
      rcases hp with h | h
      · exact Or.inl ⟨h, trivial⟩
      · exact Or.inr ⟨trivial, h⟩
    refine measure_mono_null hsub ?_
    rw [measure_union_null_iff, Measure.prod_prod, Measure.prod_prod, m.hsupp]
    simp
  exact mem_ae_iff.mpr hprod

/-- Jordan's elementary bound `|d| ≤ (1/2) * |sin(π d)|` for `|d| ≤ 1/2`. -/
lemma abs_le_half_abs_sin_pi {d : ℝ} (hd : |d| ≤ 1 / 2) :
    |d| ≤ (1 / 2 : ℝ) * |Real.sin (Real.pi * d)| := by
  have h1 : 0 ≤ Real.pi * |d| := by positivity [Real.pi_pos]
  have h2 : Real.pi * |d| ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
  have hj := Real.mul_le_sin h1 h2
  have hsin_nn : 0 ≤ Real.sin (Real.pi * |d|) :=
    Real.sin_nonneg_of_nonneg_of_le_pi h1 (by linarith [Real.pi_pos])
  have hsin_eq : |Real.sin (Real.pi * d)| = Real.sin (Real.pi * |d|) := by
    rcases le_total 0 d with hd0 | hd0
    · rw [abs_of_nonneg hd0, abs_of_nonneg (by rwa [abs_of_nonneg hd0] at hsin_nn)]
    · rw [abs_of_nonpos hd0] at hsin_nn ⊢
      have harg : Real.sin (Real.pi * d) = -Real.sin (Real.pi * -d) := by
        rw [mul_neg, Real.sin_neg, neg_neg]
      rw [harg, abs_neg, abs_of_nonneg hsin_nn]
  rw [hsin_eq]
  have hpi : (2 / Real.pi) * (Real.pi * |d|) = 2 * |d| := by field_simp [Real.pi_pos.ne']
  linarith

private lemma integrable_two_sin_sq (ν : Measure ℝ) [IsProbabilityMeasure ν] (α : ℝ) :
    Integrable (fun p : ℝ × ℝ => 2 * Real.sin (Real.pi * α * (p.2 - p.1)) ^ 2) (ν.prod ν) := by
  have hc : Continuous (fun p : ℝ × ℝ => 2 * Real.sin (Real.pi * α * (p.2 - p.1)) ^ 2) := by fun_prop
  exact Integrable.of_bound hc.aestronglyMeasurable 2 (Eventually.of_forall fun p => by
    rw [Real.norm_of_nonneg (by positivity)]
    nlinarith [Real.sin_sq_le_one (Real.pi * α * (p.2 - p.1))])

private lemma sin_sq_abs_eq (x : ℝ) : Real.sin x ^ 2 = Real.sin |x| ^ 2 := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
  · rw [abs_of_nonpos hx, Real.sin_neg, neg_sq]

/-- Uniform ceiling `v₁(α) ≤ v₁(1)` on `[-1, 1]` from `supp(ν) ⊆ [-1/4, 1/4]`. -/
theorem blockPhaseVar_le_v1 (m : UncorrelatedBlockPhaseModel) {α : ℝ} (hα : |α| ≤ 1) :
    blockPhaseVar m.ν α ≤ m.v1 := by
  have : IsProbabilityMeasure m.ν := m.hprob
  rw [blockPhaseVar_eq_double_integral, UncorrelatedBlockPhaseModel.v1, blockPhaseVar_eq_double_integral]
  refine integral_mono_ae (integrable_two_sin_sq m.ν α) (integrable_two_sin_sq m.ν 1) ?_
  filter_upwards [ae_prod_mem_quarter m] with p hp
  set d := |p.2 - p.1|
  have hd_nn : 0 ≤ d := abs_nonneg _
  have hd_le : d ≤ 1 / 2 := by
    rw [abs_le]; constructor <;> linarith [hp.1.1, hp.1.2, hp.2.1, hp.2.2]
  rw [sin_sq_abs_eq (Real.pi * α * (p.2 - p.1)), sin_sq_abs_eq (Real.pi * 1 * (p.2 - p.1))]
  have ha1 : |Real.pi * α * (p.2 - p.1)| = Real.pi * |α| * d := by
    simp only [d, abs_mul, abs_of_pos Real.pi_pos]
  have ha2 : |Real.pi * 1 * (p.2 - p.1)| = Real.pi * d := by
    simp only [d, mul_one, abs_mul, abs_of_pos Real.pi_pos]
  rw [ha1, ha2]
  have hle_arg : Real.pi * |α| * d ≤ Real.pi * d := by
    have h1 : Real.pi * |α| ≤ Real.pi := by nlinarith [Real.pi_pos]
    exact mul_le_mul_of_nonneg_right h1 hd_nn
  have hpi_d : Real.pi * d ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
  have hsin_le : Real.sin (Real.pi * |α| * d) ≤ Real.sin (Real.pi * d) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two
      (by nlinarith [Real.pi_pos, abs_nonneg α, hd_nn]) hpi_d hle_arg
  have hsin_nn : 0 ≤ Real.sin (Real.pi * |α| * d) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity [Real.pi_pos]) (by linarith [Real.pi_pos])
  nlinarith [pow_le_pow_left₀ hsin_nn hsin_le 2]

/-- Quadratic vanishing near `0`: `v₁(α) ≤ (π² / 2) * v₁(1) * α²` for all `α : ℝ`. -/
theorem blockPhaseVar_le_quad (m : UncorrelatedBlockPhaseModel) (α : ℝ) :
    blockPhaseVar m.ν α ≤ (Real.pi ^ 2 / 2) * m.v1 * α ^ 2 := by
  have : IsProbabilityMeasure m.ν := m.hprob
  rw [blockPhaseVar_eq_double_integral, UncorrelatedBlockPhaseModel.v1, blockPhaseVar_eq_double_integral,
    mul_assoc]
  have hint2 : Integrable (fun p : ℝ × ℝ =>
      (Real.pi ^ 2 / 2 * α ^ 2) * (2 * Real.sin (Real.pi * 1 * (p.2 - p.1)) ^ 2)) (m.ν.prod m.ν) :=
    (integrable_two_sin_sq m.ν 1).const_mul _
  have hrhs : (Real.pi ^ 2 / 2) * ((∫ p : ℝ × ℝ, 2 * Real.sin (Real.pi * 1 * (p.2 - p.1)) ^ 2 ∂(m.ν.prod m.ν)) * α ^ 2) =
      ∫ p : ℝ × ℝ, (Real.pi ^ 2 / 2 * α ^ 2) * (2 * Real.sin (Real.pi * 1 * (p.2 - p.1)) ^ 2) ∂(m.ν.prod m.ν) := by
    rw [integral_const_mul (Real.pi ^ 2 / 2 * α ^ 2)]; ring
  rw [hrhs]
  refine integral_mono_ae (integrable_two_sin_sq m.ν α) hint2 ?_
  filter_upwards [ae_prod_mem_quarter m] with p hp
  have hd : |p.2 - p.1| ≤ 1 / 2 := by
    rw [abs_le]; constructor <;> linarith [hp.1.1, hp.1.2, hp.2.1, hp.2.2]
  have h1 : |Real.sin (Real.pi * α * (p.2 - p.1))| ≤ |Real.pi * α * (p.2 - p.1)| :=
    Real.abs_sin_le_abs
  have hsq1 : Real.sin (Real.pi * α * (p.2 - p.1)) ^ 2 ≤ Real.pi ^ 2 * α ^ 2 * (p.2 - p.1) ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [sq_abs, sq_abs] at this
    linarith [show (Real.pi * α * (p.2 - p.1)) ^ 2 = Real.pi ^ 2 * α ^ 2 * (p.2 - p.1) ^ 2 by ring]
  have hj := abs_le_half_abs_sin_pi hd
  have hsq2 : (p.2 - p.1) ^ 2 ≤ (1 / 4 : ℝ) * Real.sin (Real.pi * 1 * (p.2 - p.1)) ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg _) hj 2
    rw [sq_abs, mul_pow, sq_abs] at this
    rw [mul_one]; nlinarith
  have hpi_nn : 0 ≤ Real.pi ^ 2 * α ^ 2 := by positivity
  nlinarith

/-- Explicit first derivative `v₁'(α) = 2π ∬ (θ₂ - θ₁) sin(2π α (θ₂ - θ₁)) dν dν`. -/
def blockPhaseVarDeriv (ν : Measure ℝ) (α : ℝ) : ℝ :=
  ∫ p : ℝ × ℝ, 2 * Real.pi * (p.2 - p.1) * Real.sin (2 * Real.pi * α * (p.2 - p.1)) ∂(ν.prod ν)

/-- Explicit second derivative `v₁''(α) = 4π² ∬ (θ₂ - θ₁)² cos(2π α (θ₂ - θ₁)) dν dν`. -/
def blockPhaseVarDeriv2 (ν : Measure ℝ) (α : ℝ) : ℝ :=
  ∫ p : ℝ × ℝ, 4 * Real.pi ^ 2 * (p.2 - p.1) ^ 2 * Real.cos (2 * Real.pi * α * (p.2 - p.1)) ∂(ν.prod ν)

private lemma integrable_deriv1_integrand (m : UncorrelatedBlockPhaseModel) (α : ℝ) :
    Integrable (fun p : ℝ × ℝ =>
      2 * Real.pi * (p.2 - p.1) * Real.sin (2 * Real.pi * α * (p.2 - p.1))) (m.ν.prod m.ν) := by
  have : IsProbabilityMeasure m.ν := m.hprob
  have hc : Continuous (fun p : ℝ × ℝ =>
      2 * Real.pi * (p.2 - p.1) * Real.sin (2 * Real.pi * α * (p.2 - p.1))) := by fun_prop
  refine Integrable.of_bound hc.aestronglyMeasurable Real.pi ?_
  filter_upwards [ae_prod_mem_quarter m] with p hp
  have hd : |p.2 - p.1| ≤ 1 / 2 := by
    rw [abs_le]; constructor <;> linarith [hp.1.1, hp.1.2, hp.2.1, hp.2.2]
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    abs_of_pos Real.pi_pos]
  have h1 : 2 * Real.pi * |p.2 - p.1| ≤ Real.pi := by nlinarith [Real.pi_pos]
  have h2 : 0 ≤ 2 * Real.pi * |p.2 - p.1| := by positivity [Real.pi_pos]
  nlinarith [Real.abs_sin_le_one (2 * Real.pi * α * (p.2 - p.1))]

private lemma integrable_deriv2_integrand (m : UncorrelatedBlockPhaseModel) (α : ℝ) :
    Integrable (fun p : ℝ × ℝ =>
      4 * Real.pi ^ 2 * (p.2 - p.1) ^ 2 * Real.cos (2 * Real.pi * α * (p.2 - p.1))) (m.ν.prod m.ν) := by
  have : IsProbabilityMeasure m.ν := m.hprob
  have hc : Continuous (fun p : ℝ × ℝ =>
      4 * Real.pi ^ 2 * (p.2 - p.1) ^ 2 * Real.cos (2 * Real.pi * α * (p.2 - p.1))) := by fun_prop
  refine Integrable.of_bound hc.aestronglyMeasurable (Real.pi ^ 2) ?_
  filter_upwards [ae_prod_mem_quarter m] with p hp
  have hd : |p.2 - p.1| ≤ 1 / 2 := by
    rw [abs_le]; constructor <;> linarith [hp.1.1, hp.1.2, hp.2.1, hp.2.2]
  have hdsq : (p.2 - p.1) ^ 2 ≤ 1 / 4 := by
    have := pow_le_pow_left₀ (abs_nonneg _) hd 2; rw [sq_abs] at this; linarith
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
  have h1 : 4 * Real.pi ^ 2 * (p.2 - p.1) ^ 2 ≤ Real.pi ^ 2 := by nlinarith [sq_nonneg Real.pi]
  have h2 : 0 ≤ 4 * Real.pi ^ 2 * (p.2 - p.1) ^ 2 := by positivity
  nlinarith [Real.abs_cos_le_one (2 * Real.pi * α * (p.2 - p.1))]

theorem hasDerivAt_blockPhaseVar (m : UncorrelatedBlockPhaseModel) (α : ℝ) :
    HasDerivAt (blockPhaseVar m.ν) (blockPhaseVarDeriv m.ν α) α := by
  have : IsProbabilityMeasure m.ν := m.hprob
  have heq : blockPhaseVar m.ν = fun a =>
      ∫ p : ℝ × ℝ, 2 * Real.sin (Real.pi * a * (p.2 - p.1)) ^ 2 ∂(m.ν.prod m.ν) :=
    funext fun a => blockPhaseVar_eq_double_integral m.ν a
  rw [heq]
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := m.ν.prod m.ν)
    (F := fun a (p : ℝ × ℝ) => 2 * Real.sin (Real.pi * a * (p.2 - p.1)) ^ 2)
    (F' := fun a (p : ℝ × ℝ) => 2 * Real.pi * (p.2 - p.1) * Real.sin (2 * Real.pi * a * (p.2 - p.1)))
    (bound := fun _ : ℝ × ℝ => Real.pi)
    (s := Set.univ) Filter.univ_mem
    (Eventually.of_forall fun a =>
      ((by fun_prop : Continuous fun p : ℝ × ℝ => 2 * Real.sin (Real.pi * a * (p.2 - p.1)) ^ 2)).aestronglyMeasurable)
    (integrable_two_sin_sq m.ν α)
    ((by fun_prop : Continuous fun p : ℝ × ℝ =>
      2 * Real.pi * (p.2 - p.1) * Real.sin (2 * Real.pi * α * (p.2 - p.1))).aestronglyMeasurable)
    (by
      filter_upwards [ae_prod_mem_quarter m] with p hp a _
      have hd : |p.2 - p.1| ≤ 1 / 2 := by
        rw [abs_le]; constructor <;> linarith [hp.1.1, hp.1.2, hp.2.1, hp.2.2]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_pos Real.pi_pos]
      have h1 : 2 * Real.pi * |p.2 - p.1| ≤ Real.pi := by nlinarith [Real.pi_pos]
      have h2 : 0 ≤ 2 * Real.pi * |p.2 - p.1| := by positivity [Real.pi_pos]
      nlinarith [Real.abs_sin_le_one (2 * Real.pi * a * (p.2 - p.1))])
    (integrable_const _)
    (Eventually.of_forall fun p a _ => by
      have hd1 : HasDerivAt (fun x => Real.pi * x * (p.2 - p.1)) (Real.pi * (p.2 - p.1)) a := by
        have hlin := ((hasDerivAt_id a).const_mul (Real.pi * (p.2 - p.1)))
        convert hlin using 1
        · ext x; simp only [id]; ring
        · ring
      have hd2 := hd1.sin
      have hd3 := (hd2.pow 2).const_mul 2
      have h2s := Real.sin_two_mul (Real.pi * a * (p.2 - p.1))
      rw [show 2 * (Real.pi * a * (p.2 - p.1)) = 2 * Real.pi * a * (p.2 - p.1) by ring] at h2s
      have hder : 2 * ((2 : ℕ) * Real.sin (Real.pi * a * (p.2 - p.1)) ^ (2 - 1) *
          (Real.cos (Real.pi * a * (p.2 - p.1)) * (Real.pi * (p.2 - p.1)))) =
          2 * Real.pi * (p.2 - p.1) * Real.sin (2 * Real.pi * a * (p.2 - p.1)) := by
        rw [h2s]; norm_num; ring
      rw [← hder]
      exact hd3)
  exact h.2

theorem hasDerivAt_blockPhaseVarDeriv (m : UncorrelatedBlockPhaseModel) (α : ℝ) :
    HasDerivAt (blockPhaseVarDeriv m.ν) (blockPhaseVarDeriv2 m.ν α) α := by
  have : IsProbabilityMeasure m.ν := m.hprob
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := m.ν.prod m.ν)
    (F := fun a (p : ℝ × ℝ) => 2 * Real.pi * (p.2 - p.1) * Real.sin (2 * Real.pi * a * (p.2 - p.1)))
    (F' := fun a (p : ℝ × ℝ) => 4 * Real.pi ^ 2 * (p.2 - p.1) ^ 2 * Real.cos (2 * Real.pi * a * (p.2 - p.1)))
    (bound := fun _ : ℝ × ℝ => Real.pi ^ 2)
    (s := Set.univ) Filter.univ_mem
    (Eventually.of_forall fun a =>
      ((by fun_prop : Continuous fun p : ℝ × ℝ =>
        2 * Real.pi * (p.2 - p.1) * Real.sin (2 * Real.pi * a * (p.2 - p.1)))).aestronglyMeasurable)
    (integrable_deriv1_integrand m α)
    ((by fun_prop : Continuous fun p : ℝ × ℝ =>
      4 * Real.pi ^ 2 * (p.2 - p.1) ^ 2 * Real.cos (2 * Real.pi * α * (p.2 - p.1))).aestronglyMeasurable)
    (by
      filter_upwards [ae_prod_mem_quarter m] with p hp a _
      have hd : |p.2 - p.1| ≤ 1 / 2 := by
        rw [abs_le]; constructor <;> linarith [hp.1.1, hp.1.2, hp.2.1, hp.2.2]
      have hdsq : (p.2 - p.1) ^ 2 ≤ 1 / 4 := by
        have := pow_le_pow_left₀ (abs_nonneg _) hd 2; rw [sq_abs] at this; linarith
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
      have h1 : 4 * Real.pi ^ 2 * (p.2 - p.1) ^ 2 ≤ Real.pi ^ 2 := by nlinarith [sq_nonneg Real.pi]
      have h2 : 0 ≤ 4 * Real.pi ^ 2 * (p.2 - p.1) ^ 2 := by positivity
      nlinarith [Real.abs_cos_le_one (2 * Real.pi * a * (p.2 - p.1))])
    (integrable_const _)
    (Eventually.of_forall fun p a _ => by
      have hd1 : HasDerivAt (fun x => 2 * Real.pi * x * (p.2 - p.1)) (2 * Real.pi * (p.2 - p.1)) a := by
        have hlin := ((hasDerivAt_id a).const_mul (2 * Real.pi * (p.2 - p.1)))
        convert hlin using 1
        · ext x; simp only [id]; ring
        · ring
      have hd2 := hd1.sin
      have hd3 := hd2.const_mul (2 * Real.pi * (p.2 - p.1))
      have hder : 2 * Real.pi * (p.2 - p.1) *
          (Real.cos (2 * Real.pi * a * (p.2 - p.1)) * (2 * Real.pi * (p.2 - p.1))) =
          4 * Real.pi ^ 2 * (p.2 - p.1) ^ 2 * Real.cos (2 * Real.pi * a * (p.2 - p.1)) := by ring
      rw [← hder]
      exact hd3)
  exact h.2

/-- Uniform derivative bound `|v₁'(α)| ≤ (π² / 2) * v₁(1)` on `[-1, 1]`. -/
theorem abs_blockPhaseVarDeriv_le (m : UncorrelatedBlockPhaseModel) {α : ℝ} (hα : |α| ≤ 1) :
    |blockPhaseVarDeriv m.ν α| ≤ (Real.pi ^ 2 / 2) * m.v1 := by
  have : IsProbabilityMeasure m.ν := m.hprob
  rw [blockPhaseVarDeriv, UncorrelatedBlockPhaseModel.v1, blockPhaseVar_eq_double_integral,
    ← integral_const_mul]
  calc
    |∫ p : ℝ × ℝ, 2 * Real.pi * (p.2 - p.1) * Real.sin (2 * Real.pi * α * (p.2 - p.1)) ∂(m.ν.prod m.ν)|
        ≤ ∫ p : ℝ × ℝ, ‖2 * Real.pi * (p.2 - p.1) * Real.sin (2 * Real.pi * α * (p.2 - p.1))‖ ∂(m.ν.prod m.ν) :=
          norm_integral_le_integral_norm _
    _ ≤ ∫ p : ℝ × ℝ, (Real.pi ^ 2 / 2) * (2 * Real.sin (Real.pi * 1 * (p.2 - p.1)) ^ 2) ∂(m.ν.prod m.ν) := by
      refine integral_mono_ae (integrable_deriv1_integrand m α).norm
        ((integrable_two_sin_sq m.ν 1).const_mul _) ?_
      filter_upwards [ae_prod_mem_quarter m] with p hp
      have hd : |p.2 - p.1| ≤ 1 / 2 := by
        rw [abs_le]; constructor <;> linarith [hp.1.1, hp.1.2, hp.2.1, hp.2.2]
      have hsin : |Real.sin (2 * Real.pi * α * (p.2 - p.1))| ≤ 2 * Real.pi * |p.2 - p.1| := by
        calc
          |Real.sin (2 * Real.pi * α * (p.2 - p.1))| ≤ |2 * Real.pi * α * (p.2 - p.1)| :=
            Real.abs_sin_le_abs
          _ = 2 * Real.pi * |α| * |p.2 - p.1| := by simp [abs_mul, abs_of_pos Real.pi_pos]
          _ ≤ 2 * Real.pi * 1 * |p.2 - p.1| := by gcongr
          _ = 2 * Real.pi * |p.2 - p.1| := by ring
      have hj := abs_le_half_abs_sin_pi hd
      have hsq : |p.2 - p.1| ^ 2 ≤ (1 / 4 : ℝ) * Real.sin (Real.pi * 1 * (p.2 - p.1)) ^ 2 := by
        have := pow_le_pow_left₀ (abs_nonneg _) hj 2
        rw [mul_pow, sq_abs, sq_abs] at this
        rw [sq_abs, mul_one]; nlinarith
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_pos Real.pi_pos]
      have hprod : 2 * Real.pi * |p.2 - p.1| * |Real.sin (2 * Real.pi * α * (p.2 - p.1))| ≤
          4 * Real.pi ^ 2 * |p.2 - p.1| ^ 2 := by
        have := mul_le_mul_of_nonneg_left hsin (by positivity : 0 ≤ 2 * Real.pi * |p.2 - p.1|)
        linarith [show 2 * Real.pi * |p.2 - p.1| * (2 * Real.pi * |p.2 - p.1|) =
          4 * Real.pi ^ 2 * |p.2 - p.1| ^ 2 by ring]
      nlinarith [sq_nonneg Real.pi]

/-- Uniform second-derivative bound `|v₁''(α)| ≤ (π² / 2) * v₁(1)` on `ℝ`. -/
theorem abs_blockPhaseVarDeriv2_le (m : UncorrelatedBlockPhaseModel) (α : ℝ) :
    |blockPhaseVarDeriv2 m.ν α| ≤ (Real.pi ^ 2 / 2) * m.v1 := by
  have : IsProbabilityMeasure m.ν := m.hprob
  rw [blockPhaseVarDeriv2, UncorrelatedBlockPhaseModel.v1, blockPhaseVar_eq_double_integral,
    ← integral_const_mul]
  calc
    |∫ p : ℝ × ℝ, 4 * Real.pi ^ 2 * (p.2 - p.1) ^ 2 * Real.cos (2 * Real.pi * α * (p.2 - p.1)) ∂(m.ν.prod m.ν)|
        ≤ ∫ p : ℝ × ℝ, ‖4 * Real.pi ^ 2 * (p.2 - p.1) ^ 2 * Real.cos (2 * Real.pi * α * (p.2 - p.1))‖ ∂(m.ν.prod m.ν) :=
          norm_integral_le_integral_norm _
    _ ≤ ∫ p : ℝ × ℝ, (Real.pi ^ 2 / 2) * (2 * Real.sin (Real.pi * 1 * (p.2 - p.1)) ^ 2) ∂(m.ν.prod m.ν) := by
      refine integral_mono_ae (integrable_deriv2_integrand m α).norm
        ((integrable_two_sin_sq m.ν 1).const_mul _) ?_
      filter_upwards [ae_prod_mem_quarter m] with p hp
      have hd : |p.2 - p.1| ≤ 1 / 2 := by
        rw [abs_le]; constructor <;> linarith [hp.1.1, hp.1.2, hp.2.1, hp.2.2]
      have hj := abs_le_half_abs_sin_pi hd
      have hsq : (p.2 - p.1) ^ 2 ≤ (1 / 4 : ℝ) * Real.sin (Real.pi * 1 * (p.2 - p.1)) ^ 2 := by
        have := pow_le_pow_left₀ (abs_nonneg _) hj 2
        rw [sq_abs, mul_pow, sq_abs] at this; rw [mul_one]; nlinarith
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
      have h1 : 4 * Real.pi ^ 2 * (p.2 - p.1) ^ 2 ≤
          Real.pi ^ 2 * Real.sin (Real.pi * 1 * (p.2 - p.1)) ^ 2 := by nlinarith [sq_nonneg Real.pi]
      have h2 : 0 ≤ 4 * Real.pi ^ 2 * (p.2 - p.1) ^ 2 := by positivity
      nlinarith [Real.abs_cos_le_one (2 * Real.pi * α * (p.2 - p.1))]

lemma blockPhaseVarDeriv_odd (ν : Measure ℝ) [IsProbabilityMeasure ν] (α : ℝ) :
    blockPhaseVarDeriv ν (-α) = -blockPhaseVarDeriv ν α := by
  unfold blockPhaseVarDeriv
  rw [← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  dsimp only
  have : 2 * Real.pi * -α * (p.2 - p.1) = -(2 * Real.pi * α * (p.2 - p.1)) := by ring
  rw [this, Real.sin_neg]; ring

/-- Even 2-periodic lift of `blockPhaseVar m.ν` from `(-1, 1]` to `AddCircle (2 : ℝ)`. -/
def v1Circle (m : UncorrelatedBlockPhaseModel) : AddCircle (2 : ℝ) → ℝ :=
  AddCircle.liftIoc (2 : ℝ) (-1) (blockPhaseVar m.ν)

/-- Odd 2-periodic lift of `blockPhaseVarDeriv m.ν` from `(-1, 1]` to `AddCircle (2 : ℝ)`. -/
def v1DerivCircle (m : UncorrelatedBlockPhaseModel) : AddCircle (2 : ℝ) → ℝ :=
  AddCircle.liftIoc (2 : ℝ) (-1) (blockPhaseVarDeriv m.ν)

lemma v1Circle_coe_eq (m : UncorrelatedBlockPhaseModel) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    v1Circle m (x : AddCircle (2 : ℝ)) = blockPhaseVar m.ν x := by
  have : IsProbabilityMeasure m.ν := m.hprob
  rcases eq_or_lt_of_le hx.1 with rfl | hlt
  · have hcoe : ((-1 : ℝ) : AddCircle (2 : ℝ)) = ((1 : ℝ) : AddCircle (2 : ℝ)) := by
      have h := AddCircle.coe_add_period (2 : ℝ) (-1 : ℝ)
      norm_num at h; exact h.symm
    rw [hcoe, v1Circle, AddCircle.liftIoc_coe_apply (by norm_num : (1 : ℝ) ∈ Set.Ioc (-1) (-1 + 2))]
    exact (blockPhaseVar_even m.ν 1).symm
  · rw [v1Circle, AddCircle.liftIoc_coe_apply (by exact ⟨hlt, by linarith [hx.2]⟩)]

lemma v1DerivCircle_coe_eq (m : UncorrelatedBlockPhaseModel) {x : ℝ} (hx : x ∈ Set.Ioc (-1 : ℝ) 1) :
    v1DerivCircle m (x : AddCircle (2 : ℝ)) = blockPhaseVarDeriv m.ν x :=
  AddCircle.liftIoc_coe_apply (by exact ⟨hx.1, by linarith [hx.2]⟩)

lemma exists_rep_Ioc_neg1_one (t : AddCircle (2 : ℝ)) :
    ∃ x ∈ Set.Ioc (-1 : ℝ) 1, (x : AddCircle (2 : ℝ)) = t := by
  refine ⟨(AddCircle.equivIoc (2 : ℝ) (-1) t).1, ?_, AddCircle.coe_equivIoc⟩
  have h := (AddCircle.equivIoc (2 : ℝ) (-1) t).2
  exact ⟨h.1, by linarith [h.2]⟩

lemma v1Circle_even (m : UncorrelatedBlockPhaseModel) (t : AddCircle (2 : ℝ)) :
    v1Circle m (-t) = v1Circle m t := by
  have : IsProbabilityMeasure m.ν := m.hprob
  obtain ⟨x, hx, rfl⟩ := exists_rep_Ioc_neg1_one t
  have hx' : x ∈ Set.Icc (-1 : ℝ) 1 := ⟨hx.1.le, hx.2⟩
  have hneg : -x ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hx'.2], by linarith [hx'.1]⟩
  rw [← QuotientAddGroup.mk_neg]
  change v1Circle m ((-x : ℝ) : AddCircle (2 : ℝ)) = v1Circle m (x : AddCircle (2 : ℝ))
  rw [v1Circle_coe_eq m hneg, v1Circle_coe_eq m hx', blockPhaseVar_even]

lemma v1Circle_nonneg (m : UncorrelatedBlockPhaseModel) (t : AddCircle (2 : ℝ)) :
    0 ≤ v1Circle m t := by
  have : IsProbabilityMeasure m.ν := m.hprob
  obtain ⟨x, hx, rfl⟩ := exists_rep_Ioc_neg1_one t
  rw [v1Circle_coe_eq m ⟨hx.1.le, hx.2⟩]
  exact blockPhaseVar_nonneg m.ν x

lemma v1Circle_le_v1 (m : UncorrelatedBlockPhaseModel) (t : AddCircle (2 : ℝ)) :
    v1Circle m t ≤ m.v1 := by
  obtain ⟨x, hx, rfl⟩ := exists_rep_Ioc_neg1_one t
  rw [v1Circle_coe_eq m ⟨hx.1.le, hx.2⟩]
  exact blockPhaseVar_le_v1 m (abs_le.mpr ⟨hx.1.le, hx.2⟩)

lemma abs_v1DerivCircle_le (m : UncorrelatedBlockPhaseModel) (t : AddCircle (2 : ℝ)) :
    |v1DerivCircle m t| ≤ (Real.pi ^ 2 / 2) * m.v1 := by
  obtain ⟨x, hx, rfl⟩ := exists_rep_Ioc_neg1_one t
  rw [v1DerivCircle_coe_eq m hx]
  exact abs_blockPhaseVarDeriv_le m (abs_le.mpr ⟨hx.1.le, hx.2⟩)

lemma continuous_v1Circle (m : UncorrelatedBlockPhaseModel) : Continuous (v1Circle m) := by
  have : IsProbabilityMeasure m.ν := m.hprob
  have hcont : Continuous (blockPhaseVar m.ν) :=
    continuous_iff_continuousAt.mpr fun a => (hasDerivAt_blockPhaseVar m a).continuousAt
  refine AddCircle.liftIoc_continuous
    (by rw [show (-1 : ℝ) + 2 = 1 by norm_num]; exact blockPhaseVar_even m.ν 1)
    hcont.continuousOn

lemma measurable_v1DerivCircle (m : UncorrelatedBlockPhaseModel) : Measurable (v1DerivCircle m) := by
  have hcont : Continuous (blockPhaseVarDeriv m.ν) :=
    continuous_iff_continuousAt.mpr fun a => (hasDerivAt_blockPhaseVarDeriv m a).continuousAt
  refine measurable_of_measurable_on_compl_singleton ((-1 : ℝ) : AddCircle (2 : ℝ)) ?_
  refine (continuousOn_iff_continuous_domRestrict.mp <|
    continuousOn_of_forall_continuousAt fun x hx => ?_).measurable
  exact (hcont.continuousAt.comp continuous_subtype_val.continuousAt).comp
    (AddCircle.continuousAt_equivIoc (2 : ℝ) (-1) hx)

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: `v1Circle` is nonnegative, bounded by `m.v1`, and `|v₁'(0)| ≤ (π²/2) m.v1`. -/
example (m : UncorrelatedBlockPhaseModel) :
    0 ≤ v1Circle m (0 : AddCircle (2 : ℝ)) ∧
    v1Circle m (0 : AddCircle (2 : ℝ)) ≤ m.v1 ∧
    |blockPhaseVarDeriv m.ν 0| ≤ (Real.pi ^ 2 / 2) * m.v1 :=
  ⟨v1Circle_nonneg m 0, v1Circle_le_v1 m 0, abs_blockPhaseVarDeriv_le m (by norm_num)⟩

end HardGapBarrier1.AdjointConservation
