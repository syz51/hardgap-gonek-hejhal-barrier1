/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import HardGapBarrier1.SubHorizonRS2.T2B_MellinDPart1
import FormalMath.Zeta23.WeilEF.XiLogDeriv
import FormalMath.Zeta23.WeilEF.Landau
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Section (`standalone formalization`) — Regularized `L₂` & RH Vertical-Strip Bound (`T2B_MellinDPart2`)

Proves under `RiemannHypothesis`:
1. Holomorphic regularization `zetaReg w = ((w - 1) Λ₀(w) - (w - 1)/w + 1) / Γ_ℝ(w)` with
   `zetaReg 1 = 1` and `zetaReg w = (w - 1) ζ(w)` for `w ≠ 0, 1`.
2. `L2_reg w = (zetaReg'/zetaReg)' w - E₂(w)`, holomorphic on `{Re w > 1/2}` (including `w = 1`)
   with `L₂(w) = 1 / (w - 1)² + L2_reg w` on `Re w > 1` (zero `1/s` residue at `s = 0`!).
3. `L2_reg_norm_le_log_of_RH`: `‖L2_reg w‖ ≤ C * log(|Im w| + 3)` uniformly on `3/4 ≤ Re w ≤ 5/2`.
4. Helper majorants `log_div_one_add_sq_props` and `norm_four_sub_sq_ge`.
-/

set_option autoImplicit false

open scoped BigOperators ArithmeticFunction Topology
open Complex MeasureTheory Set Filter

namespace HardGapBarrier1.SubHorizonRS2

noncomputable section

/-- Holomorphic regularization of `(w - 1) ζ(w)` on `{Re w > 0}`:
`zetaReg w = ((w - 1) Λ₀(w) - (w - 1) / w + 1) / Γ_ℝ(w)`. -/
def zetaReg (w : ℂ) : ℂ :=
  ((w - 1) * completedRiemannZeta₀ w - (w - 1) / w + 1) / Complex.Gammaℝ w

lemma zetaReg_eq_mul_zeta {w : ℂ} (hw0 : w ≠ 0) (hw1 : w ≠ 1) :
    zetaReg w = (w - 1) * riemannZeta w := by
  unfold zetaReg
  rw [riemannZeta_def_of_ne_zero hw0, completedRiemannZeta_eq]
  have h1w : (1 : ℂ) - w ≠ 0 := sub_ne_zero.mpr (Ne.symm hw1)
  have hΓ : (w - 1) * (completedRiemannZeta₀ w - 1 / w - 1 / (1 - w)) =
      (w - 1) * completedRiemannZeta₀ w - (w - 1) / w + 1 := by
    field_simp [hw0, h1w]; ring
  rw [← hΓ, mul_div_assoc]

lemma zetaReg_one : zetaReg 1 = 1 := by
  simp [zetaReg, Complex.Gammaℝ_one]

lemma zetaReg_differentiableAt {w : ℂ} (hw : 0 < w.re) : DifferentiableAt ℂ zetaReg w := by
  have hw0 : w ≠ 0 := fun h => by rw [h] at hw; simp at hw
  have hnum : DifferentiableAt ℂ
      (fun s => (s - 1) * completedRiemannZeta₀ s - (s - 1) / s + 1) w :=
    (((differentiableAt_id.sub_const 1).mul (differentiable_completedZeta₀ w)).sub
      ((differentiableAt_id.sub_const 1).div differentiableAt_id hw0)).add_const 1
  exact hnum.div (Zeta23.WeilEF.differentiableAt_Gammaℝ hw) (Complex.Gammaℝ_ne_zero_of_re_pos hw)

lemma riemannZeta_ne_zero_of_RH (hRH : RiemannHypothesis) {w : ℂ}
    (hw : (1 / 2 : ℝ) < w.re) (hw1 : w ≠ 1) : riemannZeta w ≠ 0 := by
  by_cases h1 : 1 ≤ w.re
  · exact riemannZeta_ne_zero_of_one_le_re h1
  · intro hzero
    have htriv : ¬∃ n : ℕ, w = -2 * (↑n + 1) := by
      rintro ⟨n, rfl⟩
      have hre : (-2 * ((n : ℂ) + 1)).re = -2 * ((n : ℝ) + 1) := by simp
      rw [hre] at hw
      have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith
    have hhalf := hRH w hzero htriv hw1
    linarith

lemma zetaReg_ne_zero_of_RH (hRH : RiemannHypothesis) {w : ℂ} (hw : (1 / 2 : ℝ) < w.re) :
    zetaReg w ≠ 0 := by
  by_cases hw1 : w = 1
  · subst hw1; rw [zetaReg_one]; exact one_ne_zero
  · have hw0 : w ≠ 0 := fun h => by rw [h] at hw; simp at hw; norm_num at hw
    rw [zetaReg_eq_mul_zeta hw0 hw1]
    exact mul_ne_zero (sub_ne_zero.mpr hw1) (riemannZeta_ne_zero_of_RH hRH hw hw1)

lemma analyticAt_logDeriv_zetaReg (hRH : RiemannHypothesis) {w : ℂ} (hw : (1 / 2 : ℝ) < w.re) :
    AnalyticAt ℂ (logDeriv zetaReg) w := by
  have hopen : IsOpen {s : ℂ | (1 / 2 : ℝ) < s.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have hdiff : DifferentiableOn ℂ zetaReg {s : ℂ | (1 / 2 : ℝ) < s.re} :=
    fun s hs => (zetaReg_differentiableAt (by linarith [Set.mem_ofPred.mp hs])).differentiableWithinAt
  have hzan : AnalyticOnNhd ℂ zetaReg {s : ℂ | (1 / 2 : ℝ) < s.re} :=
    hdiff.analyticOnNhd hopen
  have hld : AnalyticOnNhd ℂ (logDeriv zetaReg) {s : ℂ | (1 / 2 : ℝ) < s.re} := fun s hs =>
    ((hzan s hs).deriv).div (hzan s hs) (zetaReg_ne_zero_of_RH hRH hs)
  exact hld w hw

/-- Regularized `L₂` on `{Re w > 1/2}`: `L2_reg w = (zetaReg'/zetaReg)' w - E₂(w)`,
holomorphic everywhere on `{Re w > 1/2}` including `w = 1` under `RiemannHypothesis`. -/
def L2_reg (w : ℂ) : ℂ :=
  deriv (logDeriv zetaReg) w - E2 w

lemma L2_reg_differentiableAt (hRH : RiemannHypothesis) {w : ℂ} (hw : (1 / 2 : ℝ) < w.re) :
    DifferentiableAt ℂ L2_reg w :=
  ((analyticAt_logDeriv_zetaReg hRH hw).deriv.differentiableAt).sub (E2_differentiableAt hw)

lemma deriv_logDeriv_zeta_eq_of_ne_one {w : ℂ} (hw : (1 / 2 : ℝ) < w.re) (hw1 : w ≠ 1)
    (hζ : riemannZeta w ≠ 0) :
    deriv (logDeriv riemannZeta) w = 1 / (w - 1) ^ 2 + deriv (logDeriv zetaReg) w := by
  let U : Set ℂ := ({s : ℂ | (1 / 2 : ℝ) < s.re} ∩ {1}ᶜ) ∩ riemannZeta ⁻¹' {0}ᶜ
  have hU_open : IsOpen U := by
    have h1 : IsOpen ({s : ℂ | (1 / 2 : ℝ) < s.re} ∩ {1}ᶜ) :=
      (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_compl_singleton
    have hcont : ContinuousOn riemannZeta ({s : ℂ | (1 / 2 : ℝ) < s.re} ∩ {1}ᶜ) :=
      fun s hs => (differentiableAt_riemannZeta hs.2).continuousAt.continuousWithinAt
    exact hcont.isOpen_inter_preimage h1 isOpen_ne
  have hwU : w ∈ U := ⟨⟨hw, hw1⟩, hζ⟩
  have hev : logDeriv riemannZeta =ᶠ[𝓝 w] (fun s => -1 / (s - 1) + logDeriv zetaReg s) := by
    filter_upwards [hU_open.mem_nhds hwU] with s hs
    have hs1 : s ≠ 1 := hs.1.2
    have hs_eq : zetaReg =ᶠ[𝓝 s] fun u => (u - 1) * riemannZeta u := by
      filter_upwards [hU_open.mem_nhds hs] with u hu
      have hu0 : u ≠ 0 := fun h => by have hre : (1 / 2 : ℝ) < u.re := hu.1.1; rw [h] at hre; simp at hre; norm_num at hre
      exact zetaReg_eq_mul_zeta hu0 hu.1.2
    have hld_eq : logDeriv zetaReg s = logDeriv (fun u => (u - 1) * riemannZeta u) s := by
      rw [logDeriv_apply, logDeriv_apply, hs_eq.deriv_eq, hs_eq.eq_of_nhds]
    have hmul := logDeriv_mul (f := fun u : ℂ => u - 1) (g := riemannZeta) s
      (sub_ne_zero.mpr hs1) hs.2 (differentiableAt_id.sub_const (1 : ℂ))
      (differentiableAt_riemannZeta hs1)
    have hlin : logDeriv (fun u : ℂ => u - 1) s = 1 / (s - 1) := by
      rw [logDeriv_apply, deriv_sub_const, deriv_id'']
    rw [hld_eq, show (fun u => (u - 1) * riemannZeta u) = (fun u => u - 1) * riemannZeta from rfl,
      hmul, hlin]; ring
  rw [hev.deriv_eq]
  have hd1 : HasDerivAt (fun s : ℂ => -1 / (s - 1)) (1 / (w - 1) ^ 2) w := by
    have hneg := ((hasDerivAt_id w).sub_const (1 : ℂ) |>.inv (sub_ne_zero.mpr hw1)).neg
    convert hneg using 1
    · ext s; simp only [Pi.neg_apply, Pi.inv_apply, id_eq]; ring
    · simp only [id_eq]; ring
  have hd2 : DifferentiableAt ℂ (logDeriv zetaReg) w := by
    have hopen' : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
    have hdiff' : DifferentiableOn ℂ zetaReg {s : ℂ | 0 < s.re} :=
      fun s hs => (zetaReg_differentiableAt hs).differentiableWithinAt
    have hzan : AnalyticAt ℂ zetaReg w :=
      (hdiff'.analyticOnNhd hopen') w (show (0 : ℝ) < w.re by linarith)
    have hne : zetaReg w ≠ 0 := by
      rw [zetaReg_eq_mul_zeta (fun h => by rw [h] at hw; simp at hw; norm_num at hw) hw1]
      exact mul_ne_zero (sub_ne_zero.mpr hw1) hζ
    exact (hzan.deriv.div hzan hne).differentiableAt
  rw [deriv_fun_add hd1.differentiableAt hd2, hd1.deriv]

lemma L2_eq_inv_sq_add_L2_reg {w : ℂ} (hw : 1 < w.re) :
    L2 w = 1 / (w - 1) ^ 2 + L2_reg w := by
  have hw1 : w ≠ 1 := fun h => by rw [h] at hw; simp at hw
  rw [L2_eq_deriv_logDeriv_sub_E2 hw,
    deriv_logDeriv_zeta_eq_of_ne_one (by linarith) hw1 (riemannZeta_ne_zero_of_one_lt_re hw)]
  unfold L2_reg; ring

/-- Under `RiemannHypothesis`, `‖logDeriv riemannZeta z‖ ≤ C * log(|z.im| + 3)` on
`5/8 ≤ z.re ≤ 17/8` and `|z.im| ≥ 6`. -/
private lemma norm_logDeriv_zeta_le_of_RH (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, (5 / 8 : ℝ) ≤ z.re → z.re ≤ 17 / 8 → 6 ≤ |z.im| →
      ‖logDeriv riemannZeta z‖ ≤ C * Real.log (|z.im| + 3) := by
  obtain ⟨C₀, hC₀_pos, hpf⟩ := Zeta23.WeilEF.zeta_logDeriv_partial_fraction
  have hsum2 : Summable (fun n : ℕ => ‖LSeries.term (fun n => ((Λ n : ℝ) : ℂ)) (2 : ℂ) n‖) :=
    (ArithmeticFunction.LSeriesSummable_vonMangoldt (s := (2 : ℂ)) (by norm_num)).norm
  set M₂ : ℝ := ∑' n : ℕ, ‖LSeries.term (fun n => ((Λ n : ℝ) : ℂ)) (2 : ℂ) n‖
  have hM₂_nn : 0 ≤ M₂ := tsum_nonneg fun _ => norm_nonneg _
  refine ⟨9 * C₀ + M₂ + 1, by positivity, fun z hz_lo hz_hi hzim => ?_⟩
  have hlog_ge : (1 : ℝ) ≤ Real.log (|z.im| + 3) := by
    have : Real.exp 1 ≤ |z.im| + 3 := by linarith [Real.exp_one_lt_d9]
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) this
  by_cases hre2 : z.re ≤ 2
  · obtain ⟨Z, hZset, hZsum, hZbd⟩ := hpf z.im hzim
    have hz_ball : z ∈ Metric.closedBall (2 + (z.im : ℂ) * Complex.I) (3 / 2) := by
      rw [Metric.mem_closedBall, Complex.dist_eq]
      have hdiff : z - (2 + (z.im : ℂ) * Complex.I) = ((z.re - 2 : ℝ) : ℂ) := by
        apply Complex.ext <;> simp
      rw [hdiff, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]; linarith
    have hz1 : z ≠ 1 := fun h => by rw [h] at hzim; simp at hzim; linarith
    have h1 := hZbd z hz_ball (riemannZeta_ne_zero_of_RH hRH (by linarith) hz1)
    have hsum_le : ‖∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta ρ : ℂ) / (z - ρ)‖ ≤
        8 * C₀ * Real.log (|z.im| + 3) := by
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ ρ ∈ Z, ‖(analyticOrderNatAt riemannZeta ρ : ℂ) / (z - ρ)‖ ≤
          8 * (analyticOrderNatAt riemannZeta ρ : ℝ) := by
        intro ρ hρ
        have hρmem : ρ ∈ Metric.closedBall (2 + (z.im : ℂ) * Complex.I) (22 / 25 * (91 / 50)) ∧
            riemannZeta ρ = 0 := by
          have : ρ ∈ (↑Z : Set ℂ) := Finset.mem_coe.mpr hρ
          rw [hZset] at this; exact this
        have hρim : ρ.im ≠ 0 := by
          have hd := Metric.mem_closedBall.mp hρmem.1
          rw [Complex.dist_eq] at hd
          have hdist : |ρ.im - z.im| ≤ 22 / 25 * (91 / 50) :=
            le_trans (by simpa using Complex.abs_im_le_norm (ρ - (2 + (z.im : ℂ) * Complex.I))) hd
          intro h0; rw [h0, zero_sub, abs_neg] at hdist; norm_num at hdist; linarith
        have hρ_half : ρ.re = 1 / 2 := hRH ρ hρmem.2 (by rintro ⟨n, rfl⟩; apply hρim; simp)
          (fun h => hρim (by simp [h]))
        have hdist_ge : (1 / 8 : ℝ) ≤ ‖z - ρ‖ := by
          have hre_le : z.re - ρ.re ≤ ‖z - ρ‖ :=
            le_trans (le_abs_self _) (by simpa using Complex.abs_re_le_norm (z - ρ))
          linarith
        rw [norm_div, Complex.norm_natCast]
        calc (analyticOrderNatAt riemannZeta ρ : ℝ) / ‖z - ρ‖
            ≤ (analyticOrderNatAt riemannZeta ρ : ℝ) / (1 / 8) :=
              div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by norm_num) hdist_ge
          _ = 8 * (analyticOrderNatAt riemannZeta ρ : ℝ) := by ring
      calc ∑ ρ ∈ Z, ‖(analyticOrderNatAt riemannZeta ρ : ℂ) / (z - ρ)‖
          ≤ ∑ ρ ∈ Z, 8 * (analyticOrderNatAt riemannZeta ρ : ℝ) := Finset.sum_le_sum hterm
        _ = 8 * ∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta ρ : ℝ) := (Finset.mul_sum _ _ _).symm
        _ ≤ 8 * (C₀ * Real.log (|z.im| + 3)) := mul_le_mul_of_nonneg_left hZsum (by norm_num)
        _ = 8 * C₀ * Real.log (|z.im| + 3) := by ring
    have htri : ‖logDeriv riemannZeta z‖ ≤
        ‖logDeriv riemannZeta z - ∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta ρ : ℂ) / (z - ρ)‖ +
        ‖∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta ρ : ℂ) / (z - ρ)‖ := by
      simpa using norm_add_le
        (logDeriv riemannZeta z - ∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta ρ : ℂ) / (z - ρ))
        (∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta ρ : ℂ) / (z - ρ))
    nlinarith [Real.log_pos (by linarith : (1 : ℝ) < |z.im| + 3)]
  · have hz2 : 2 < z.re := lt_of_not_ge hre2
    have hld : logDeriv riemannZeta z = -LSeries (fun n => ((Λ n : ℝ) : ℂ)) z := by
      have h := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div (by linarith : 1 < z.re)
      rw [logDeriv_apply, h, neg_div, neg_neg]
    rw [hld, norm_neg, LSeries]
    have hle : ∀ n : ℕ, ‖LSeries.term (fun n => ((Λ n : ℝ) : ℂ)) z n‖ ≤
        ‖LSeries.term (fun n => ((Λ n : ℝ) : ℂ)) (2 : ℂ) n‖ := by
      intro n
      rcases eq_or_ne n 0 with rfl | hn
      · simp [LSeries.term]
      · simp only [LSeries.norm_term_eq, hn, ↓reduceIte, re_ofNat]
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
        exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
          (Real.rpow_le_rpow_of_exponent_le hn1 hz2.le)
    have hsz := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hsum2
    have hbd : ‖∑' n, LSeries.term (fun n => ((Λ n : ℝ) : ℂ)) z n‖ ≤ M₂ :=
      (norm_tsum_le_tsum_norm hsz).trans (hsz.tsum_le_tsum hle hsum2)
    nlinarith

/-- Under `RiemannHypothesis`, `‖L2_reg w‖ ≤ C * log(|w.im| + 3)` uniformly on
`3/4 ≤ w.re ≤ 5/2`. -/
theorem L2_reg_norm_le_log_of_RH (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ w : ℂ, (3 / 4 : ℝ) ≤ w.re → w.re ≤ 5 / 2 →
      ‖L2_reg w‖ ≤ C * Real.log (|w.im| + 3) := by
  obtain ⟨C₁, hC₁, hld⟩ := norm_logDeriv_zeta_le_of_RH hRH
  let K : Set ℂ := Set.Icc (3 / 4 : ℝ) (5 / 2) ×ℂ Set.Icc (-7 : ℝ) 7
  have hK_comp : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
  have hK_cont : ContinuousOn L2_reg K := fun w hw =>
    (L2_reg_differentiableAt hRH (by linarith [hw.1.1])).continuousAt.continuousWithinAt
  obtain ⟨M₀, hM₀⟩ := hK_comp.exists_bound_of_continuousOn hK_cont
  set M_E2 : ℝ := ∑' n : ℕ, ‖LSeries.term (fun n : ℕ => ((Λ n * (Real.log n - Λ n) : ℝ) : ℂ))
    ((3 / 4 : ℝ) : ℂ) n‖
  have hM_E2_nn : 0 ≤ M_E2 := tsum_nonneg fun _ => norm_nonneg _
  have hsum_L2 := (L2_LSeriesSummable (w := (2 : ℂ)) (by norm_num)).norm
  set M_L2 : ℝ := ∑' n : ℕ, ‖LSeries.term (fun n : ℕ => ((Λ n ^ 2 : ℝ) : ℂ)) (2 : ℂ) n‖
  have hM_L2_nn : 0 ≤ M_L2 := tsum_nonneg fun _ => norm_nonneg _
  refine ⟨max M₀ 0 + 16 * C₁ + M_E2 + M_L2 + 2, by positivity, fun w hw_lo hw_hi => ?_⟩
  have hlog_ge : (1 : ℝ) ≤ Real.log (|w.im| + 3) := by
    have : Real.exp 1 ≤ |w.im| + 3 := by linarith [abs_nonneg w.im, Real.exp_one_lt_d9]
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) this
  by_cases him : |w.im| ≤ 7
  · have h1 : ‖L2_reg w‖ ≤ M₀ := hM₀ w ⟨⟨hw_lo, hw_hi⟩, abs_le.mp him⟩
    have h2 : M₀ ≤ max M₀ 0 := le_max_left _ _
    have h3 : 0 ≤ max M₀ 0 := le_max_right _ _
    nlinarith
  · have him7 : 7 < |w.im| := lt_of_not_ge him
    by_cases hre2 : w.re ≤ 2
    · have hdiff : DiffContOnCl ℂ (logDeriv riemannZeta) (Metric.ball w (1 / 8)) := by
        have hcl : DifferentiableOn ℂ (logDeriv riemannZeta) (Metric.closedBall w (1 / 8)) := by
          intro z hz
          have hd : ‖z - w‖ ≤ 1 / 8 := by simpa [Complex.dist_eq] using Metric.mem_closedBall.mp hz
          have hz_re : (5 / 8 : ℝ) ≤ z.re := by
            have := (Complex.abs_re_le_norm (z - w)).trans hd; simp at this; linarith [(abs_le.mp this).1]
          have hz_im : 6 ≤ |z.im| := by
            have h1 := (Complex.abs_im_le_norm (z - w)).trans hd; simp at h1
            have := abs_sub_abs_le_abs_sub w.im z.im; rw [abs_sub_comm] at this; linarith
          have hz1 : z ≠ 1 := fun h => by rw [h] at hz_im; simp at hz_im; linarith
          have hzan := Zeta23.WeilEF.analyticAt_riemannZeta hz1
          exact (hzan.deriv.div hzan (riemannZeta_ne_zero_of_RH hRH (by linarith) hz1)).differentiableAt.differentiableWithinAt
        exact ⟨hcl.mono Metric.ball_subset_closedBall, by
          rw [closure_ball w (by norm_num : (1 / 8 : ℝ) ≠ 0)]; exact hcl.continuousOn⟩
      have hsphere : ∀ z ∈ Metric.sphere w (1 / 8),
          ‖logDeriv riemannZeta z‖ ≤ 2 * C₁ * Real.log (|w.im| + 3) := by
        intro z hz
        have hd : ‖z - w‖ = 1 / 8 := by simpa [Complex.dist_eq] using Metric.mem_sphere.mp hz
        have hre_d := (Complex.abs_re_le_norm (z - w)).trans hd.le
        have him_d := (Complex.abs_im_le_norm (z - w)).trans hd.le
        simp only [sub_re, sub_im] at hre_d him_d
        have hz_im_lo : 6 ≤ |z.im| := by
          have := abs_sub_abs_le_abs_sub w.im z.im; rw [abs_sub_comm] at this; linarith
        have hz_im_hi : |z.im| + 3 ≤ (|w.im| + 3) ^ 2 := by
          have := abs_sub_abs_le_abs_sub z.im w.im; nlinarith [abs_nonneg w.im]
        have hlog_le : Real.log (|z.im| + 3) ≤ 2 * Real.log (|w.im| + 3) := by
          calc Real.log (|z.im| + 3) ≤ Real.log ((|w.im| + 3) ^ 2) :=
                Real.log_le_log (by linarith [abs_nonneg z.im]) hz_im_hi
            _ = 2 * Real.log (|w.im| + 3) := by rw [Real.log_pow]; ring
        calc ‖logDeriv riemannZeta z‖
            ≤ C₁ * Real.log (|z.im| + 3) :=
              hld z (by linarith [(abs_le.mp hre_d).1]) (by linarith [(abs_le.mp hre_d).2]) hz_im_lo
          _ ≤ 2 * C₁ * Real.log (|w.im| + 3) := by nlinarith
      have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
        (by norm_num : (0 : ℝ) < 1 / 8) hdiff hsphere
      have hw1 : w ≠ 1 := fun h => by rw [h] at him7; simp at him7; linarith
      have hrel := deriv_logDeriv_zeta_eq_of_ne_one (by linarith) hw1
        (riemannZeta_ne_zero_of_RH hRH (by linarith) hw1)
      have hL2_eq : L2_reg w = deriv (logDeriv riemannZeta) w - 1 / (w - 1) ^ 2 - E2 w := by
        unfold L2_reg; linear_combination -hrel
      have hinv : ‖1 / (w - 1) ^ 2‖ ≤ 1 := by
        rw [norm_div, norm_one, norm_pow]
        have h1 : (1 : ℝ) ≤ ‖w - 1‖ := by
          have := Complex.abs_im_le_norm (w - 1); simp at this; linarith
        exact div_le_one_of_le₀ (by nlinarith) (by positivity)
      have hE2 := E2_norm_le_of_re_ge hw_lo
      rw [hL2_eq]
      have htri : ‖deriv (logDeriv riemannZeta) w - 1 / (w - 1) ^ 2 - E2 w‖ ≤
          ‖deriv (logDeriv riemannZeta) w‖ + ‖1 / (w - 1) ^ 2‖ + ‖E2 w‖ := by
        calc ‖deriv (logDeriv riemannZeta) w - 1 / (w - 1) ^ 2 - E2 w‖
            ≤ ‖deriv (logDeriv riemannZeta) w - 1 / (w - 1) ^ 2‖ + ‖E2 w‖ := norm_sub_le _ _
          _ ≤ (‖deriv (logDeriv riemannZeta) w‖ + ‖1 / (w - 1) ^ 2‖) + ‖E2 w‖ := by
              gcongr; exact norm_sub_le _ _
      have hc2 : 2 * C₁ * Real.log (|w.im| + 3) / (1 / 8) = 16 * C₁ * Real.log (|w.im| + 3) := by ring
      rw [hc2] at hcauchy
      nlinarith [le_max_right M₀ 0]
    · have hw2 : 2 < w.re := lt_of_not_ge hre2
      have hL2_eq : L2_reg w = L2 w - 1 / (w - 1) ^ 2 := by
        linear_combination -(L2_eq_inv_sq_add_L2_reg (by linarith : 1 < w.re))
      have hle : ∀ n : ℕ, ‖LSeries.term (fun n : ℕ => ((Λ n ^ 2 : ℝ) : ℂ)) w n‖ ≤
          ‖LSeries.term (fun n : ℕ => ((Λ n ^ 2 : ℝ) : ℂ)) (2 : ℂ) n‖ := by
        intro n
        rcases eq_or_ne n 0 with rfl | hn
        · simp [LSeries.term]
        · simp only [LSeries.norm_term_eq, hn, ↓reduceIte, re_ofNat]
          have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
          exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
            (Real.rpow_le_rpow_of_exponent_le hn1 hw2.le)
      have hsw := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hsum_L2
      have hL2_bd : ‖L2 w‖ ≤ M_L2 :=
        (norm_tsum_le_tsum_norm hsw).trans (hsw.tsum_le_tsum hle hsum_L2)
      have hinv : ‖1 / (w - 1) ^ 2‖ ≤ 1 := by
        rw [norm_div, norm_one, norm_pow]
        have h1 : (1 : ℝ) ≤ ‖w - 1‖ := by
          have := Complex.abs_re_le_norm (w - 1); simp at this; linarith [le_abs_self (w.re - 1)]
        exact div_le_one_of_le₀ (by nlinarith) (by positivity)
      rw [hL2_eq]
      have := norm_sub_le (L2 w) (1 / (w - 1) ^ 2)
      nlinarith [le_max_right M₀ 0]

/-- `t ↦ log(|t| + 3) / (1 + t²)` is integrable on `ℝ` and vanishes at `±∞`. -/
lemma log_div_one_add_sq_props :
    Integrable (fun t : ℝ => Real.log (|t| + 3) / (1 + t ^ 2)) ∧
    Tendsto (fun t : ℝ => Real.log (|t| + 3) / (1 + t ^ 2)) atTop (𝓝 0) ∧
    Tendsto (fun t : ℝ => Real.log (|t| + 3) / (1 + t ^ 2)) atBot (𝓝 0) := by
  have hlog_le : ∀ t : ℝ, Real.log (|t| + 3) ≤ 4 * (|t| + 3) ^ ((1 : ℝ) / 2) := by
    intro t
    have hpos : 0 < |t| + 3 := by linarith [abs_nonneg t]
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hpos ((1 : ℝ) / 2))
    rw [Real.log_rpow hpos] at h1
    have hnn : 0 ≤ (|t| + 3) ^ ((1 : ℝ) / 2) := by positivity
    linarith
  have hlim_top : Tendsto (fun t : ℝ => Real.log (|t| + 3) / (1 + t ^ 2)) atTop (𝓝 0) := by
    have hdom : ∀ᶠ t : ℝ in atTop, Real.log (|t| + 3) / (1 + t ^ 2) ≤ 4 / Real.sqrt t := by
      filter_upwards [eventually_ge_atTop (3 : ℝ)] with t ht
      have ht0 : 0 < t := by linarith
      rw [abs_of_pos ht0]
      have h1 : Real.log (t + 3) ≤ 4 * Real.sqrt (2 * t) := by
        have h := hlog_le t; rw [abs_of_pos ht0, ← Real.sqrt_eq_rpow] at h
        exact h.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) (by norm_num))
      have hsq : Real.sqrt (2 * t) ≤ 2 * Real.sqrt t := by
        rw [Real.sqrt_mul (by norm_num)]
        have : Real.sqrt 2 ≤ 2 := by
          calc Real.sqrt 2 ≤ Real.sqrt (2 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
            _ = 2 := Real.sqrt_sq (by norm_num)
        nlinarith [Real.sqrt_nonneg t]
      rw [div_le_div_iff₀ (by positivity) (Real.sqrt_pos.mpr ht0)]
      have hsqt : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht0.le
      nlinarith [sq_nonneg (t - 1), Real.sqrt_nonneg t]
    refine squeeze_zero' (Eventually.of_forall fun t =>
        div_nonneg (Real.log_nonneg (by linarith [abs_nonneg t])) (by positivity))
      hdom (tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop)
  have hlim_bot : Tendsto (fun t : ℝ => Real.log (|t| + 3) / (1 + t ^ 2)) atBot (𝓝 0) := by
    have heven : (fun t : ℝ => Real.log (|t| + 3) / (1 + t ^ 2)) =
        (fun t : ℝ => Real.log (|t| + 3) / (1 + t ^ 2)) ∘ Neg.neg := by
      ext t; simp [Function.comp, abs_neg]
    rw [heven]; exact hlim_top.comp tendsto_neg_atBot_atTop
  have hint : Integrable (fun t : ℝ => Real.log (|t| + 3) / (1 + t ^ 2)) := by
    have hdom : Integrable (fun t : ℝ => 16 * (1 + t ^ 2) ^ (-(3 / 4 : ℝ))) := by
      have hcont_rpow : Continuous (fun t : ℝ => (1 + t ^ 2) ^ (-(3 / 4 : ℝ))) :=
        (continuous_const.add (continuous_id.pow 2)).rpow_const fun t => Or.inl (by positivity : (1 : ℝ) + t ^ 2 ≠ 0)
      have h1 : IntegrableOn (fun t : ℝ => (1 + t ^ 2) ^ (-(3 / 4 : ℝ))) (Icc (-1 : ℝ) 1) :=
        hcont_rpow.continuousOn.integrableOn_Icc
      have h2 : IntegrableOn (fun t : ℝ => (1 + t ^ 2) ^ (-(3 / 4 : ℝ))) (Ioi (1 : ℝ)) := by
        refine (integrableOn_Ioi_rpow_of_lt (by norm_num : -(3 / 2 : ℝ) < -1) zero_lt_one).mono'
          hcont_rpow.aestronglyMeasurable
          (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_)
        have ht1 : 1 < t := mem_Ioi.mp ht
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
        calc (1 + t ^ 2) ^ (-(3 / 4 : ℝ)) ≤ (t ^ 2) ^ (-(3 / 4 : ℝ)) :=
              Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
          _ = t ^ (-(3 / 2 : ℝ)) := by
              rw [← Real.rpow_natCast t 2, ← Real.rpow_mul (by linarith)]; norm_num
      have h3 : IntegrableOn (fun t : ℝ => (1 + t ^ 2) ^ (-(3 / 4 : ℝ))) (Iio (-1 : ℝ)) := by
        have hcomp : IntegrableOn (fun t : ℝ => (1 + (-t) ^ 2) ^ (-(3 / 4 : ℝ))) (Neg.neg ⁻¹' Ioi (1 : ℝ)) :=
          h2.comp_neg
        have hset : Neg.neg ⁻¹' Ioi (1 : ℝ) = Iio (-1 : ℝ) := by ext t; simp
        rw [hset] at hcomp
        exact hcomp.congr_fun (fun t _ => by simp) measurableSet_Iio
      have hunion : IntegrableOn (fun t : ℝ => (1 + t ^ 2) ^ (-(3 / 4 : ℝ))) univ := by
        have hu : (univ : Set ℝ) = Iio (-1) ∪ (Icc (-1) 1 ∪ Ioi 1) := by
          ext t; simp only [mem_univ, mem_union, mem_Iio, mem_Icc, mem_Ioi, true_iff]
          rcases lt_or_ge t (-1) with h | h
          · exact Or.inl h
          · rcases le_or_gt t 1 with h2 | h2
            · exact Or.inr (Or.inl ⟨h, h2⟩)
            · exact Or.inr (Or.inr h2)
        rw [hu]; exact h3.union (h1.union h2)
      exact (integrableOn_univ.mp hunion).const_mul 16
    refine hdom.mono' ?_ (Eventually.of_forall fun t => ?_)
    · have hc : Continuous (fun t : ℝ => Real.log (|t| + 3)) :=
        Continuous.log (continuous_abs.add continuous_const) fun t => ne_of_gt (by linarith [abs_nonneg t])
      exact (hc.div (continuous_const.add (continuous_id.pow 2)) fun t => (by positivity : (1 : ℝ) + t ^ 2 ≠ 0)).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (div_nonneg (Real.log_nonneg (by linarith [abs_nonneg t])) (by positivity))]
      have h1 := hlog_le t
      have h2 : (|t| + 3) ^ ((1 : ℝ) / 2) ≤ 4 * (1 + t ^ 2) ^ ((1 : ℝ) / 4) := by
        have hsq : (|t| + 3) ^ 2 ≤ 16 ^ 2 * (1 + t ^ 2) := by
          have : |t| ^ 2 = t ^ 2 := sq_abs t; nlinarith [abs_nonneg t]
        have hr1 : (|t| + 3) ^ ((1 : ℝ) / 2) = ((|t| + 3) ^ 2) ^ ((1 : ℝ) / 4) := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by linarith [abs_nonneg t])]; norm_num
        rw [hr1]
        calc ((|t| + 3) ^ 2) ^ ((1 : ℝ) / 4)
            ≤ (16 ^ 2 * (1 + t ^ 2)) ^ ((1 : ℝ) / 4) :=
              Real.rpow_le_rpow (by positivity) hsq (by norm_num)
          _ = (16 ^ 2 : ℝ) ^ ((1 : ℝ) / 4) * (1 + t ^ 2) ^ ((1 : ℝ) / 4) :=
              Real.mul_rpow (by positivity) (by positivity)
          _ = 4 * (1 + t ^ 2) ^ ((1 : ℝ) / 4) := by
              rw [show (16 ^ 2 : ℝ) = 4 ^ 4 by norm_num, ← Real.rpow_natCast (4 : ℝ) 4,
                ← Real.rpow_mul (by norm_num)]; norm_num
      calc Real.log (|t| + 3) / (1 + t ^ 2)
          ≤ (16 * (1 + t ^ 2) ^ ((1 : ℝ) / 4)) / (1 + t ^ 2) :=
            div_le_div_of_nonneg_right (by linarith) (by positivity)
        _ = 16 * (1 + t ^ 2) ^ (-(3 / 4 : ℝ)) := by
            rw [mul_div_assoc]; congr 1
            conv_lhs => arg 2; rw [← Real.rpow_one (1 + t ^ 2)]
            rw [← Real.rpow_sub (by positivity)]; norm_num
  exact ⟨hint, hlim_top, hlim_bot⟩

/-- Lower bound `‖4 - (σ + it)²‖ ≥ (1/4)(1 + t²)` for `σ ∈ [-1/4, 3/2]`. -/
lemma norm_four_sub_sq_ge {σ t : ℝ} (hlo : -(1 / 4 : ℝ) ≤ σ) (hhi : σ ≤ 3 / 2) :
    (1 / 4 : ℝ) * (1 + t ^ 2) ≤ ‖(4 : ℂ) - ((σ : ℂ) + (t : ℂ) * Complex.I) ^ 2‖ := by
  have hfac : (4 : ℂ) - ((σ : ℂ) + (t : ℂ) * Complex.I) ^ 2 =
      (((2 + σ : ℝ) : ℂ) + (t : ℂ) * Complex.I) * (((2 - σ : ℝ) : ℂ) - (t : ℂ) * Complex.I) := by
    push_cast; ring
  rw [hfac, norm_mul]
  have h1 : (1 / 2 : ℝ) ^ 2 + t ^ 2 ≤ ‖((2 + σ : ℝ) : ℂ) + (t : ℂ) * Complex.I‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hre : (((2 + σ : ℝ) : ℂ) + (t : ℂ) * Complex.I).re = 2 + σ := by simp
    have him : (((2 + σ : ℝ) : ℂ) + (t : ℂ) * Complex.I).im = t := by simp
    rw [hre, him]; nlinarith
  have h2 : (1 / 2 : ℝ) ^ 2 + t ^ 2 ≤ ‖((2 - σ : ℝ) : ℂ) - (t : ℂ) * Complex.I‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hre : (((2 - σ : ℝ) : ℂ) - (t : ℂ) * Complex.I).re = 2 - σ := by simp
    have him : (((2 - σ : ℝ) : ℂ) - (t : ℂ) * Complex.I).im = -t := by simp
    rw [hre, him]; nlinarith
  have hnn : 0 ≤ ‖((2 + σ : ℝ) : ℂ) + (t : ℂ) * Complex.I‖ *
      ‖((2 - σ : ℝ) : ℂ) - (t : ℂ) * Complex.I‖ := by positivity
  have hle1 : (1 / 4 : ℝ) * (1 + t ^ 2) ≤ (1 / 2 : ℝ) ^ 2 + t ^ 2 := by nlinarith
  have hprod := mul_le_mul (hle1.trans h1) (hle1.trans h2) (by positivity) (by positivity)
  have hsq : ((1 / 4 : ℝ) * (1 + t ^ 2)) ^ 2 ≤
      (‖((2 + σ : ℝ) : ℂ) + (t : ℂ) * Complex.I‖ * ‖((2 - σ : ℝ) : ℂ) - (t : ℂ) * Complex.I‖) ^ 2 := by
    rw [sq, mul_pow]; exact hprod
  nlinarith

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `zetaReg 1 = 1` and `L2 2 = 1 + L2_reg 2`. -/
example : zetaReg 1 = 1 ∧ L2 2 = 1 + L2_reg 2 := by
  refine ⟨zetaReg_one, ?_⟩
  have h := L2_eq_inv_sq_add_L2_reg (w := 2) (by norm_num)
  norm_num at h; exact h

end HardGapBarrier1.SubHorizonRS2
