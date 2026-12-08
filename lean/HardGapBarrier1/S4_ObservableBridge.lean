/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import HardGapBarrier1.S4_BridgeDefs
import HardGapBarrier1.SubHorizonRS2.T2B_RS2L1
import HardGapBarrier1.AdjointConservation.T2C_AdjointDischarge
import HardGapBarrier1.HarperComb.T3B_PeriodicComb
import HardGapBarrier1.HarperComb.T3B_PointwiseLittlewood
import HardGapBarrier1.ShellLowerBound.T3D_ShellDischarge

/-!
# Stage 4 — Observable Bridge & Gap-Free Barrier-1 Contradiction (`S4_ObservableBridge`)

100% pure-Mathlib master assembly module (`0` `sorry`, `0` custom axioms, `0` external-hypothesis structures):
1. Defines the genuine mathematical predicate `UncorrelatedBlockPhaseRealization` (and parametric
   `UncorrelatedBlockPhaseRealizationWith`) capturing ONLY the uncorrelated block-phase
   `(1/2)ℤ`-lattice model's defining hypotheses (pair-correlation realization + `Mobius-shell` boundary-jump
   energy decomposition; zero hidden theorems of `ζ(s)`).
2. Proves `rh_forces_min_block_length_M`: combining Section (`rs2_l1_bound_from_RH`,
   `unfolding_beta_bound`) with Section (`c0Val_sub_cuePairing_psiStarFun_ge`, `l1_lower_psiStar`,
   `ae_norm_weakDeriv_psiStar_le_largeM`), under `RiemannHypothesis` and pair-correlation realization,
   `M ≥ c_eff_of_model m * m.v1 * log T₀` for all `M ≥ M0_margin m.v_max` and `T₀ ≥ T_min(m)`.
3. Proves `barrier1_hardgap_contradiction_all_M_with` and `barrier1_hardgap_contradiction_all_M`:
   combining Section (`exists_shell_energy_ge_of_rh`, zero exceptional set!), Section + 2C
   (`rh_forces_min_block_length_M`), Section (`comb_cut_bound` + `v1_cancellation_seam` and
   `pointwise_littlewood_cut_bound`), and `M_trichotomy`, establishing the 100% gap-free
   contradiction across ALL `M ≥ M0_margin m.v_max` uniformly.
-/

set_option autoImplicit false

open scoped BigOperators Classical Real
open Complex MeasureTheory Real Set AddCircle
open Foundations.LibOp
open HardGapBarrier1.SubHorizonRS2
open HardGapBarrier1.AdjointConservation
open HardGapBarrier1.HarperComb
open HardGapBarrier1.ShellLowerBound

namespace HardGapBarrier1

noncomputable section

/-! ## 1. Genuine Mathematical Realization Predicate (Zero Hidden Theorems of `ζ`) -/

/-- Direct analytic consequence of `ShellBoundaryJumpDecomposition` via Section's
`shellEnergySmooth_le_two_mul_unweighted`: the Fejér-smoothed `Mobius-shell` shell energy is controlled
by `2 * (C_br * E_cut + C_err / log₂ T₀)`. -/
theorem shellEnergySmooth_le_of_boundary_jump
    {m : UncorrelatedBlockPhaseModel} {δ_gap β c₀ C_br C_err M T₀ : ℝ}
    (hT₀ : 0 < T₀)
    (hbr : ShellBoundaryJumpDecomposition m δ_gap β c₀ C_br C_err M T₀) :
    shellEnergySmooth c₀ T₀ ≤
      2 * (C_br * E_cut m δ_gap β M T₀ + C_err / Real.log (Real.log T₀)) := by
  unfold ShellBoundaryJumpDecomposition at hbr
  exact (shellEnergySmooth_le_two_mul_unweighted hT₀).trans (by linarith)

/-! ## 2. RH + Pair-Correlation Realization Forces `M ≥ c_eff(m) * v₁ * log T₀` -/

lemma c_eff_of_model_pos (m : UncorrelatedBlockPhaseModel) : 0 < c_eff_of_model m := by
  unfold c_eff_of_model
  have h1mv : 0 < 1 - m.v_max := sub_pos.mpr m.hv_max_lt_one
  positivity

private lemma inv_one_sub_vmax_sq_le_M0_margin (m : UncorrelatedBlockPhaseModel) :
    (1 - m.v_max)⁻¹ ^ 2 ≤ M0_margin m.v_max := by
  have h1mv : 0 < 1 - m.v_max := sub_pos.mpr m.hv_max_lt_one
  have h1mv_le : 1 - m.v_max ≤ 1 := by
    have hv_nn : 0 ≤ m.v_max := le_trans m.v1_pos.le m.v1_le_vmax
    linarith
  have hbase : (1 - m.v_max)⁻¹ ≤ 10000 / (1 - m.v_max) ^ 2 := by
    rw [inv_eq_one_div, div_le_div_iff₀ h1mv (sq_pos_of_pos h1mv)]
    nlinarith
  have hsq : (1 - m.v_max)⁻¹ ^ 2 ≤ (10000 / (1 - m.v_max) ^ 2) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hbase 2
  exact hsq.trans (le_max_right _ _)

private lemma continuous_blockPhaseDensity_of_cont (m : UncorrelatedBlockPhaseModel)
    {M : ℝ} (hM : 0 < M) {f_u : AddCircle (2 : ℝ) → ℝ} (hfu_cont : Continuous f_u)
    (f_uL2 : Circle2L2) :
    Continuous (blockPhaseDensity m M hM f_u f_uL2) := by
  set N : ℕ := Nat.floor (2 * M)
  have hs_Kf : Summable (fun k : ℤ => ‖fourierEquiv2 (fejerOp M hM f_uL2) k‖) := by
    refine summable_of_ne_finset_zero (s := Finset.Icc (-(N : ℤ)) (N : ℤ)) fun k hk => ?_
    rw [fourierEquiv2_fejerOp]
    simp only [Finset.mem_Icc, not_and_or, not_le] at hk
    have hfl : 2 * M < (N : ℝ) + 1 := Nat.lt_floor_add_one (2 * M)
    have hge : 2 * M ≤ |(k : ℝ)| := by
      rcases hk with h | h
      · have h1 : (N : ℝ) + 1 ≤ -(k : ℝ) := by exact_mod_cast (show (N : ℤ) + 1 ≤ -k by omega)
        rw [abs_of_neg (by linarith)]; linarith
      · have h1 : (N : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (show (N : ℤ) + 1 ≤ k by omega)
        rw [abs_of_pos (by linarith)]; linarith
    rw [fejerWeight_eq_zero_of_ge hM hge]; simp
  unfold blockPhaseDensity
  exact ((continuous_const.sub (continuous_v1Circle m)).mul hfu_cont).add
    ((continuous_v1Circle m).mul ((Complex.continuous_re.comp (continuous_fourierEval hs_Kf)).add
      (continuous_const.mul (continuous_fejerKernelReal M))))

/-- **Section + Section Seam Theorem (`rh_forces_min_block_length_M`):**
Combines Section (`rs2_l1_bound_from_RH`, `unfolding_beta_bound`) with Section
(`c0Val_sub_cuePairing_psiStarFun_ge`, `l1_lower_psiStar`, `ae_norm_weakDeriv_psiStar_le_largeM`):
for every `UncorrelatedBlockPhaseModel` `m`, there exists `T_min > exp(exp 1)` (independent of `M`)
such that under `RiemannHypothesis`, for ALL `M ≥ M0_margin m.v_max` and `T₀ ≥ T_min`,
`PairCorrelationRealization m M T₀` forces `M ≥ c_eff_of_model m * m.v1 * log T₀`. -/
theorem rh_forces_min_block_length_M (m : UncorrelatedBlockPhaseModel) :
    ∃ T_min : ℝ, Real.exp (Real.exp 1) < T_min ∧
      (RiemannHypothesis → ∀ M T₀ : ℝ, M0_margin m.v_max ≤ M → T_min ≤ T₀ →
        PairCorrelationRealization m M T₀ →
        c_eff_of_model m * m.v1 * Real.log T₀ ≤ M) := by
  obtain ⟨T_RS2, hT_RS2_gt, hRS2⟩ := rs2_l1_bound_from_RH
  let T_min : ℝ := max T_RS2 (Real.pi * Real.exp 20)
  refine ⟨T_min, lt_of_lt_of_le hT_RS2_gt (le_max_left _ _), fun hRH M T₀ hM hT₀ hReal => ?_⟩
  have hM1 : 1 ≤ M := le_trans (one_le_M0_margin m.hv_max_lt_one) hM
  have hM_pos : 0 < M := by linarith
  have hM_lg : (1 - m.v_max)⁻¹ ^ 2 ≤ M := le_trans (inv_one_sub_vmax_sq_le_M0_margin m) hM
  have hT_RS2_le : T_RS2 ≤ T₀ := le_trans (le_max_left _ _) hT₀
  have hT_pi20 : Real.pi * Real.exp 20 ≤ T₀ := le_trans (le_max_right _ _) hT₀
  have hT_ee : Real.exp (Real.exp 1) < T₀ := lt_of_lt_of_le hT_RS2_gt hT_RS2_le
  have hT_pos : 0 < T₀ := lt_trans (Real.exp_pos _) hT_ee
  have hX_ge : Real.exp 20 ≤ T₀ / Real.pi := by rw [le_div_iff₀ Real.pi_pos]; linarith
  have hX_pos : 0 < T₀ / Real.pi := lt_of_lt_of_le (Real.exp_pos 20) hX_ge
  have h4pi : 4 * Real.pi ≤ T₀ := by
    have h4e : (4 : ℝ) ≤ Real.exp 20 := by
      have : (21 : ℝ) ≤ Real.exp 20 := by linarith [Real.add_one_le_exp (20 : ℝ)]
      linarith
    nlinarith [Real.pi_pos]
  have hlogX_ge20 : (20 : ℝ) ≤ Real.log (T₀ / Real.pi) := by
    rw [← Real.log_exp 20]; exact Real.log_le_log (Real.exp_pos 20) hX_ge
  have hlogX_pos : 0 < Real.log (T₀ / Real.pi) := by linarith
  have hlogpi_le2 : Real.log Real.pi ≤ 2 := by
    calc Real.log Real.pi ≤ Real.log (Real.exp 2) := Real.log_le_log Real.pi_pos (by
          rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
          nlinarith [Real.exp_one_gt_d9, Real.pi_lt_d2])
      _ = 2 := Real.log_exp 2
  have hlogpi_nn : 0 ≤ Real.log Real.pi := Real.log_nonneg (by linarith [Real.pi_gt_three])
  have hlogX_eq : Real.log (T₀ / Real.pi) = Real.log T₀ - Real.log Real.pi :=
    Real.log_div hT_pos.ne' Real.pi_ne_zero
  have hlogT_pos : 0 < Real.log T₀ := by linarith
  have hlogX_ratio : (9 / 10 : ℝ) * Real.log T₀ ≤ Real.log (T₀ / Real.pi) := by linarith
  -- Unpack pair-correlation realization
  rcases hReal with ⟨hM', f_u, f_uL2, hcont, heven, hevenL2, hrealL2, hae, hmass, hmatch⟩
  -- 1. Section lower bound
  have hlow : (1 / 750 : ℝ) * m.v1 / M ≤
      ∫ α in (0 : ℝ)..1, |blockPhaseDensity m M hM' f_u f_uL2 (α : AddCircle (2 : ℝ)) - α| :=
    le_trans (c0Val_sub_cuePairing_psiStarFun_ge m hM)
      (l1_lower_psiStar m hM' hcont heven hevenL2 hrealL2 hae hmass)
  -- 2. Section upper bound on `F_Y_dyad`
  have hup_rs2 : (∫ α in (0 : ℝ)..1, |F_Y_dyad M T₀ α - α|) ≤ (16.5 : ℝ) / Real.log T₀ :=
    hRS2 hRH M T₀ hM1 hT_RS2_le
  -- 3. Unfolding + Lipschitz bridge upper bound via `unfolding_beta_bound` & `ae_norm_weakDeriv_psiStar_le_largeM`
  have hunf : 1 - ((unfoldBeta T₀ T₀) ^ 2)⁻¹ ≤ (2 : ℝ) / Real.log T₀ := by
    have hb := (unfolding_beta_bound h4pi le_rfl (by linarith)).2
    have hlog2 : Real.log 2 < 0.7 := lt_trans Real.log_two_lt_d9 (by norm_num)
    calc 1 - ((unfoldBeta T₀ T₀) ^ 2)⁻¹
        ≤ 2 * Real.log 2 / Real.log (T₀ / Real.pi) := hb
      _ ≤ 2 * Real.log 2 / ((9 / 10 : ℝ) * Real.log T₀) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hlogX_ratio
      _ ≤ (2 : ℝ) / Real.log T₀ := by
          rw [div_le_div_iff₀ (by positivity) hlogT_pos]; nlinarith
  have hL_ae := ae_norm_weakDeriv_psiStar_le_largeM m hM1 hM_lg
  have hmatch_bd := hmatch (63 * m.v1 / (1 - m.v_max) ^ 2) hL_ae
  have h1mv : 0 < 1 - m.v_max := sub_pos.mpr m.hv_max_lt_one
  have hlip_bd : (3 / 4 + Real.log 2) * (63 * m.v1 / (1 - m.v_max) ^ 2) ≤
      95 / (1 - m.v_max) ^ 2 := by
    have hlog2 : Real.log 2 < 0.7 := lt_trans Real.log_two_lt_d9 (by norm_num)
    have hv1 : m.v1 < 1 := m.v1_lt_one
    have hnum : (3 / 4 + Real.log 2) * (63 * m.v1) ≤ 95 := by nlinarith [m.v1_pos]
    calc (3 / 4 + Real.log 2) * (63 * m.v1 / (1 - m.v_max) ^ 2)
        = ((3 / 4 + Real.log 2) * (63 * m.v1)) / (1 - m.v_max) ^ 2 := by ring
      _ ≤ 95 / (1 - m.v_max) ^ 2 := div_le_div_of_nonneg_right hnum (sq_nonneg _)
  have hmatch_clean :
      (∫ α in (0 : ℝ)..1,
        |blockPhaseDensity m M hM' f_u f_uL2 (α : AddCircle (2 : ℝ)) - F_Y_dyad M T₀ α|) ≤
        (2 + 95 / (1 - m.v_max) ^ 2) / Real.log T₀ := by
    have h2 : (3 / 4 + Real.log 2) * (63 * m.v1 / (1 - m.v_max) ^ 2) / Real.log T₀ ≤
        (95 / (1 - m.v_max) ^ 2) / Real.log T₀ :=
      div_le_div_of_nonneg_right hlip_bd hlogT_pos.le
    calc _ ≤ (1 - ((unfoldBeta T₀ T₀) ^ 2)⁻¹) +
              (3 / 4 + Real.log 2) * (63 * m.v1 / (1 - m.v_max) ^ 2) / Real.log T₀ := hmatch_bd
      _ ≤ 2 / Real.log T₀ + (95 / (1 - m.v_max) ^ 2) / Real.log T₀ := add_le_add hunf h2
      _ = (2 + 95 / (1 - m.v_max) ^ 2) / Real.log T₀ := by ring
  -- 4. Triangle inequality on `[0, 1]` using continuity of both densities
  have hcont_bp : Continuous (fun α : ℝ => blockPhaseDensity m M hM' f_u f_uL2 (α : AddCircle (2 : ℝ))) :=
    (continuous_blockPhaseDensity_of_cont m hM' hcont f_uL2).comp QuotientAddGroup.continuous_mk
  have hcont_FY : ContinuousOn (fun α : ℝ => F_Y_dyad M T₀ α) (Set.Icc 0 1) := by
    unfold F_Y_dyad
    have hF_c : ContinuousOn (fun α : ℝ => F_dyad α (T₀ / Real.pi) T₀) (Set.Icc 0 1) :=
      (continuous_F_dyad hX_pos T₀).continuousOn
    have hE_c : ContinuousOn (fun α : ℝ => (T₀ / Real.pi) ^ (-(2 * α)) * Real.log (T₀ / Real.pi)) (Set.Icc 0 1) :=
      ((continuous_const.rpow (continuous_const.mul continuous_id).neg fun _ => Or.inl hX_pos.ne').mul
        continuous_const).continuousOn
    exact hF_c.sub hE_c
  have hi_lhs : IntervalIntegrable
      (fun α : ℝ => |blockPhaseDensity m M hM' f_u f_uL2 (α : AddCircle (2 : ℝ)) - α|) volume 0 1 :=
    ((hcont_bp.sub continuous_id).abs).intervalIntegrable 0 1
  have hi_d1 : IntervalIntegrable
      (fun α : ℝ => |blockPhaseDensity m M hM' f_u f_uL2 (α : AddCircle (2 : ℝ)) - F_Y_dyad M T₀ α|) volume 0 1 :=
    ((hcont_bp.continuousOn.sub hcont_FY).abs).intervalIntegrable_of_Icc zero_le_one
  have hi_d2 : IntervalIntegrable (fun α : ℝ => |F_Y_dyad M T₀ α - α|) volume 0 1 :=
    ((hcont_FY.sub continuousOn_id).abs).intervalIntegrable_of_Icc zero_le_one
  have htri : (∫ α in (0 : ℝ)..1, |blockPhaseDensity m M hM' f_u f_uL2 (α : AddCircle (2 : ℝ)) - α|) ≤
      (∫ α in (0 : ℝ)..1, |blockPhaseDensity m M hM' f_u f_uL2 (α : AddCircle (2 : ℝ)) - F_Y_dyad M T₀ α|) +
      (∫ α in (0 : ℝ)..1, |F_Y_dyad M T₀ α - α|) := by
    calc _ ≤ ∫ α in (0 : ℝ)..1,
            (|blockPhaseDensity m M hM' f_u f_uL2 (α : AddCircle (2 : ℝ)) - F_Y_dyad M T₀ α| +
             |F_Y_dyad M T₀ α - α|) :=
          intervalIntegral.integral_mono_on zero_le_one hi_lhs (hi_d1.add hi_d2) fun α _ => abs_sub_le _ _ _
      _ = _ := intervalIntegral.integral_add hi_d1 hi_d2
  have hcomb : (1 / 750 : ℝ) * m.v1 / M ≤ (19 + 95 / (1 - m.v_max) ^ 2) / Real.log T₀ := by
    have hsum : (2 + 95 / (1 - m.v_max) ^ 2) / Real.log T₀ + (16.5 : ℝ) / Real.log T₀ ≤
        (19 + 95 / (1 - m.v_max) ^ 2) / Real.log T₀ := by
      have hnum : (2 + 95 / (1 - m.v_max) ^ 2) + 16.5 ≤ 19 + 95 / (1 - m.v_max) ^ 2 := by linarith
      rw [← add_div]
      exact div_le_div_of_nonneg_right hnum hlogT_pos.le
    exact (hlow.trans htri).trans ((add_le_add hmatch_clean hup_rs2).trans hsum)
  have hcross : (1 / 750 : ℝ) * m.v1 * Real.log T₀ ≤ (19 + 95 / (1 - m.v_max) ^ 2) * M :=
    (div_le_div_iff₀ hM_pos hlogT_pos).mp hcomb
  unfold c_eff_of_model
  have hden : 0 < 19 + 95 / (1 - m.v_max) ^ 2 := by positivity
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hden]
  linarith

/-! ## 3. Super-Comb Decay Helper & Zero-Exceptional-Set Gap-Free Contradiction -/

private lemma sq_div_four_le_exp {x : ℝ} (hx : 0 ≤ x) : x ^ 2 / 4 ≤ Real.exp x := by
  have h1 : x / 2 + 1 ≤ Real.exp (x / 2) := Real.add_one_le_exp (x / 2)
  have hsq : (x / 2 + 1) ^ 2 ≤ Real.exp (x / 2) ^ 2 := pow_le_pow_left₀ (by linarith) h1 2
  have hexp : Real.exp (x / 2) ^ 2 = Real.exp x := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  rw [hexp] at hsq
  nlinarith

private lemma littlewood_super_comb_lt {C c T₀ : ℝ} (hC : 0 < C) (hc : 0 < c)
    (hT_ee : Real.exp (Real.exp 1) < T₀)
    (hT1 : Real.exp (Real.exp (40 * C)) ≤ T₀)
    (hT2 : Real.exp (400 * C / c + 1) ≤ T₀) :
    C * (Real.log T₀ / T₀ ^ (3 / 20 : ℝ)) *
      Real.exp (2 * C * Real.log T₀ / Real.log (Real.log T₀)) < c := by
  set u : ℝ := Real.log T₀
  have hT_pos : 0 < T₀ := lt_trans (Real.exp_pos _) hT_ee
  have hu_gt_e : Real.exp 1 < u := by
    rw [← Real.log_exp (Real.exp 1)]; exact Real.log_lt_log (Real.exp_pos _) hT_ee
  have hu_pos : 0 < u := lt_trans (Real.exp_pos 1) hu_gt_e
  have hlu_pos : 0 < Real.log u :=
    Real.log_pos (lt_trans (Real.one_lt_exp_iff.mpr (by norm_num)) hu_gt_e)
  have hlu_ge : 40 * C ≤ Real.log u := by
    have hu_ge : Real.exp (40 * C) ≤ u := by
      rw [← Real.log_exp (Real.exp (40 * C))]; exact Real.log_le_log (Real.exp_pos _) hT1
    rw [← Real.log_exp (40 * C)]; exact Real.log_le_log (Real.exp_pos _) hu_ge
  have hu_ge2 : 400 * C / c + 1 ≤ u := by
    rw [← Real.log_exp (400 * C / c + 1)]; exact Real.log_le_log (Real.exp_pos _) hT2
  have hpow : T₀ ^ (3 / 20 : ℝ) = Real.exp ((3 / 20 : ℝ) * u) := by
    rw [Real.rpow_def_of_pos hT_pos]; congr 1; ring
  have hratio : 2 * C * u / Real.log u ≤ (1 / 20 : ℝ) * u := by
    rw [div_le_iff₀ hlu_pos]; nlinarith
  have hexp_comb : Real.exp (2 * C * u / Real.log u) / Real.exp ((3 / 20 : ℝ) * u) ≤
      Real.exp (-((1 / 10 : ℝ) * u)) := by
    rw [← Real.exp_sub]; exact Real.exp_le_exp.mpr (by linarith)
  have hdecay : Real.exp (-((1 / 10 : ℝ) * u)) ≤ 400 / u ^ 2 := by
    rw [Real.exp_neg, le_div_iff₀ (sq_pos_of_pos hu_pos), inv_mul_le_iff₀ (Real.exp_pos _)]
    have hq := sq_div_four_le_exp (x := (1 / 10 : ℝ) * u) (by positivity)
    nlinarith
  have hbound : C * (u / T₀ ^ (3 / 20 : ℝ)) * Real.exp (2 * C * u / Real.log u) ≤
      400 * C / u := by
    rw [hpow]
    have hrew : C * (u / Real.exp ((3 / 20 : ℝ) * u)) * Real.exp (2 * C * u / Real.log u) =
        C * u * (Real.exp (2 * C * u / Real.log u) / Real.exp ((3 / 20 : ℝ) * u)) := by ring
    rw [hrew]
    calc C * u * (Real.exp (2 * C * u / Real.log u) / Real.exp ((3 / 20 : ℝ) * u))
        ≤ C * u * (400 / u ^ 2) :=
          mul_le_mul_of_nonneg_left (le_trans hexp_comb hdecay) (by positivity)
      _ = 400 * C / u := by field_simp [hu_pos.ne']
  have hstrict : 400 * C / u < c := by
    rw [div_lt_iff₀ hu_pos]
    have := (div_lt_iff₀ hc).mp (show 400 * C / c < u by linarith)
    linarith
  exact lt_of_le_of_lt hbound hstrict

/-- **Parametric Zero-Exceptional-Set Gap-Free Barrier-1 Contradiction:**
For EVERY `UncorrelatedBlockPhaseModel` `m`, EVERY `δ_gap ∈ (0, 1/2]`, `β > 0`, `c₀ ≥ 1`, and
ARBITRARY bridge constants `C_br > 0`, `C_err ≥ 0`, under `RiemannHypothesis`, there exists
`ω₀ ≥ 4` such that for every `ω ≥ ω₀` there exists `X_eff ≥ 16` such that for ALL `X ≥ X_eff`
and ALL `M ≥ M0_margin m.v_max` uniformly, window `HardGap δ_gap` and
`UncorrelatedBlockPhaseRealizationWith m δ_gap β c₀ C_br C_err M` on `[X / ω, X]` are
mutually inconsistent (`→ False`). -/
theorem barrier1_hardgap_contradiction_all_M_with
    (hRH : RiemannHypothesis)
    (m : UncorrelatedBlockPhaseModel)
    {δ_gap β c₀ C_br C_err : ℝ}
    (hδ0 : 0 < δ_gap) (hδ_half : δ_gap ≤ 1 / 2)
    (hβ0 : 0 < β) (hc₀ : 1 ≤ c₀) (hCbr : 0 < C_br) :
    ∃ ω₀ : ℝ, 4 ≤ ω₀ ∧
      ∀ ω : ℝ, ω₀ ≤ ω →
        ∃ X_eff : ℝ, 16 ≤ X_eff ∧
          ∀ X : ℝ, X_eff ≤ X →
            ∀ M : ℝ, M0_margin m.v_max ≤ M →
              (∀ T₀ ∈ Set.Icc (X / ω) X, HardGap δ_gap T₀) →
              (∀ T₀ ∈ Set.Icc (X / ω) X,
                UncorrelatedBlockPhaseRealizationWith m δ_gap β c₀ C_br C_err M T₀) →
              False := by
  obtain ⟨ω₀, hω₀, hshell⟩ := exists_shell_energy_ge_of_rh hRH hc₀
  obtain ⟨T_min, hT_min_gt, hM_force⟩ := rh_forces_min_block_length_M m
  obtain ⟨K_Har, T_comb_base, hK_pos, hT_comb_gt, hcomb⟩ := comb_cut_bound hδ0 hδ_half hβ0
  obtain ⟨C_Lit, hCL1, hlit⟩ := pointwise_littlewood_cut_bound (β := β) hδ0 hδ_half hβ0
  have hCL_pos : 0 < C_Lit := lt_of_lt_of_le zero_lt_one hCL1
  let c_eff : ℝ := c_eff_of_model m
  have hc_eff : 0 < c_eff := c_eff_of_model_pos m
  let T_err : ℝ := Real.exp (Real.exp (40 * C_err + 2))
  let T_comb_eff : ℝ := Real.exp (Real.exp (40 * C_br * K_Har * (m.v_max + 1 / c_eff) / β + 1))
  let T_lit1 : ℝ := Real.exp (Real.exp (40 * C_Lit))
  let T_lit2 : ℝ := Real.exp (400 * C_Lit / (1 / (40 * C_br)) + 1)
  let T_req : ℝ := max (max (max T_min T_comb_base) T_err) (max T_comb_eff (max T_lit1 T_lit2))
  refine ⟨ω₀, hω₀, fun ω hω => ?_⟩
  obtain ⟨X₀, hX₀, hX₀_ok⟩ := hshell ω hω
  have hω_pos : 0 < ω := by linarith
  refine ⟨max X₀ (ω * T_req), le_trans hX₀ (le_max_left _ _), fun X hX M hM hHG_win hReal_win => ?_⟩
  obtain ⟨T₀, hT₀_mem, _, hUnw⟩ := hX₀_ok X (le_trans (le_max_left _ _) hX)
  have hT_req_le : T_req ≤ T₀ := by
    have hX_ge : ω * T_req ≤ X := le_trans (le_max_right _ _) hX
    have hdiv : T_req ≤ X / ω := (le_div_iff₀ hω_pos).mpr (by linarith)
    exact hdiv.trans hT₀_mem.1
  have hT_min_le : T_min ≤ T₀ :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) hT_req_le
  have hT_comb_base_le : T_comb_base ≤ T₀ :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) hT_req_le
  have hT_err_le : T_err ≤ T₀ :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hT_req_le
  have hT_comb_eff_le : T_comb_eff ≤ T₀ :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hT_req_le
  have hT_lit1_le : T_lit1 ≤ T₀ :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hT_req_le
  have hT_lit2_le : T_lit2 ≤ T₀ :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) hT_req_le
  have hT_ee : Real.exp (Real.exp 1) < T₀ := lt_of_lt_of_le hT_min_gt hT_min_le
  have hlogT_gt_e : Real.exp 1 < Real.log T₀ := by
    rw [← Real.log_exp (Real.exp 1)]; exact Real.log_lt_log (Real.exp_pos _) hT_ee
  have hlogT_pos : 0 < Real.log T₀ := lt_trans (Real.exp_pos 1) hlogT_gt_e
  have hlog2T_pos : 0 < Real.log (Real.log T₀) :=
    Real.log_pos (lt_trans (Real.one_lt_exp_iff.mpr one_pos) hlogT_gt_e)
  have hM1 : 1 ≤ M := le_trans (one_le_M0_margin m.hv_max_lt_one) hM
  have hHG : HardGap δ_gap T₀ := hHG_win T₀ hT₀_mem
  obtain ⟨hPair, hJump⟩ := hReal_win T₀ hT₀_mem
  unfold ShellBoundaryJumpDecomposition at hJump
  have htail_le : C_err / Real.log (Real.log T₀) ≤ 1 / 40 := by
    have h1 : Real.exp (40 * C_err + 2) ≤ Real.log T₀ := by
      rw [← Real.log_exp (Real.exp _)]; exact Real.log_le_log (Real.exp_pos _) hT_err_le
    have h2 : 40 * C_err + 2 ≤ Real.log (Real.log T₀) := by
      rw [← Real.log_exp (40 * C_err + 2)]; exact Real.log_le_log (Real.exp_pos _) h1
    rw [div_le_iff₀ hlog2T_pos]; linarith
  -- Apply the 100% gap-free M-trichotomy
  rcases M_trichotomy c_eff m.v1 T₀ M with hReg1 | ⟨hReg2_lo, hReg2_hi⟩ | hReg3
  · -- Regime 1: M < c_eff * v₁ * log T₀ — killed by Section + Section (`rh_forces_min_block_length_M`)
    have hM_ge := hM_force hRH M T₀ hM hT_min_le hPair
    linarith
  · -- Regime 2: c_eff * v₁ * log T₀ ≤ M ≤ T₀^{3/20} — killed by Section Comb + `v1_cancellation_seam`
    have hE_le := hcomb m M T₀ hM1 hT_comb_base_le hRH hHG hReg2_hi
    have hcancel := v1_cancellation_seam hK_pos.le m.v1_pos m.v1_le_vmax
      hc_eff hβ0 hlogT_pos hlog2T_pos hReg2_lo
    have hE_ub : C_br * E_cut m δ_gap β M T₀ < 1 / 40 := by
      have h1 : Real.exp (40 * C_br * K_Har * (m.v_max + 1 / c_eff) / β + 1) ≤ Real.log T₀ := by
        rw [← Real.log_exp (Real.exp _)]; exact Real.log_le_log (Real.exp_pos _) hT_comb_eff_le
      have h2 : 40 * C_br * K_Har * (m.v_max + 1 / c_eff) / β + 1 ≤ Real.log (Real.log T₀) := by
        rw [← Real.log_exp (40 * C_br * K_Har * (m.v_max + 1 / c_eff) / β + 1)]
        exact Real.log_le_log (Real.exp_pos _) h1
      have h3 : C_br * (K_Har * (m.v_max + 1 / c_eff) / (β * Real.log (Real.log T₀))) < 1 / 40 := by
        have hden : 0 < β * Real.log (Real.log T₀) := mul_pos hβ0 hlog2T_pos
        have hgt : 40 * C_br * K_Har * (m.v_max + 1 / c_eff) / β < Real.log (Real.log T₀) := by linarith
        have hmul := (div_lt_iff₀ hβ0).mp hgt
        rw [mul_div_assoc', div_lt_iff₀ hden]; linarith
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hE_le.trans hcancel) hCbr.le) h3
    linarith [hUnw, hJump, htail_le, hE_ub]
  · -- Regime 3: M > T₀^{3/20} — killed by Section Pointwise Hard-Gap Littlewood
    have hE_le := hlit m M T₀ hM1 hT_ee hRH hHG
    have hTpow_pos : 0 < T₀ ^ (3 / 20 : ℝ) := Real.rpow_pos_of_pos (lt_trans (Real.exp_pos _) hT_ee) _
    have hinv_le : Real.log T₀ / M ≤ Real.log T₀ / T₀ ^ (3 / 20 : ℝ) :=
      div_le_div_of_nonneg_left hlogT_pos.le hTpow_pos hReg3.le
    have hmono : C_Lit * (Real.log T₀ / M) *
        Real.exp (2 * C_Lit * Real.log T₀ / Real.log (Real.log T₀)) ≤
        C_Lit * (Real.log T₀ / T₀ ^ (3 / 20 : ℝ)) *
        Real.exp (2 * C_Lit * Real.log T₀ / Real.log (Real.log T₀)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv_le hCL_pos.le) (Real.exp_pos _).le
    have hlt := littlewood_super_comb_lt hCL_pos (by positivity : 0 < 1 / (40 * C_br))
      hT_ee hT_lit1_le hT_lit2_le
    have hE_ub : C_br * E_cut m δ_gap β M T₀ < 1 / 40 := by
      have h1 : E_cut m δ_gap β M T₀ < 1 / (40 * C_br) := lt_of_le_of_lt (hE_le.trans hmono) hlt
      have h2 := mul_lt_mul_of_pos_left h1 hCbr
      rwa [show C_br * (1 / (40 * C_br)) = 1 / 40 by field_simp [hCbr.ne']] at h2
    linarith [hUnw, hJump, htail_le, hE_ub]

/-- **Headline Zero-Exceptional-Set Gap-Free Barrier-1 Contradiction (`barrier1_hardgap_contradiction_all_M`):**
Under `RiemannHypothesis`, for EVERY `UncorrelatedBlockPhaseModel` `m`, EVERY `δ_gap ∈ (0, 1/2]`,
`β > 0`, and `c₀ ≥ 1`, there exist `ω₀ ≥ 4` and `X_eff ≥ 16` such that for ALL `X ≥ X_eff` and
ALL `M ≥ M0_margin m.v_max` uniformly, window `HardGap δ_gap` and
`UncorrelatedBlockPhaseRealization m δ_gap β c₀ M` on `[X / ω₀, X]` are mutually inconsistent! -/
theorem barrier1_hardgap_contradiction_all_M
    (hRH : RiemannHypothesis)
    (m : UncorrelatedBlockPhaseModel)
    {δ_gap β c₀ : ℝ}
    (hδ0 : 0 < δ_gap) (hδ_half : δ_gap ≤ 1 / 2)
    (hβ0 : 0 < β) (hc₀ : 1 ≤ c₀) :
    ∃ ω₀ : ℝ, 4 ≤ ω₀ ∧
      ∃ X_eff : ℝ, 16 ≤ X_eff ∧
        ∀ X : ℝ, X_eff ≤ X →
          ∀ M : ℝ, M0_margin m.v_max ≤ M →
            (∀ T₀ ∈ Set.Icc (X / ω₀) X, HardGap δ_gap T₀) →
            (∀ T₀ ∈ Set.Icc (X / ω₀) X,
              UncorrelatedBlockPhaseRealization m δ_gap β c₀ M T₀) →
            False := by
  obtain ⟨ω₀, hω₀, hω_ok⟩ :=
    barrier1_hardgap_contradiction_all_M_with hRH m hδ0 hδ_half hβ0 hc₀ one_pos (C_err := 1)
  obtain ⟨X_eff, hX_eff, hcontra⟩ := hω_ok ω₀ le_rfl
  exact ⟨ω₀, hω₀, X_eff, hX_eff, hcontra⟩

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: `c_eff_of_model m > 0`, `rh_forces_min_block_length_M`, and
`barrier1_hardgap_contradiction_all_M` instantiate cleanly at `δ_gap = 1 / 2`, `β = 1 / 50`, `c₀ = 1`. -/
example (hRH : RiemannHypothesis) (m : UncorrelatedBlockPhaseModel) :
    0 < c_eff_of_model m ∧
    (∃ ω₀ : ℝ, 4 ≤ ω₀ ∧
      ∃ X_eff : ℝ, 16 ≤ X_eff ∧
        ∀ X : ℝ, X_eff ≤ X →
          ∀ M : ℝ, M0_margin m.v_max ≤ M →
            (∀ T₀ ∈ Set.Icc (X / ω₀) X, HardGap (1 / 2) T₀) →
            (∀ T₀ ∈ Set.Icc (X / ω₀) X,
              UncorrelatedBlockPhaseRealization m (1 / 2) (1 / 50) 1 M T₀) →
            False) :=
  ⟨c_eff_of_model_pos m,
   barrier1_hardgap_contradiction_all_M hRH m (by norm_num) le_rfl (by norm_num) le_rfl⟩

end HardGapBarrier1
