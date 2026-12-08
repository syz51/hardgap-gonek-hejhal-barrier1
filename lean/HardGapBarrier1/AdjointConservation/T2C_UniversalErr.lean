/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import HardGapBarrier1.AdjointConservation.T2C_UniversalMainTerm

/-!
# Barrier 1 Section — Universal Positive Adjoint Margin `c₀ - ⟨ψ*, F_CUE⟩` (`T2C_UniversalMargin`)

100% Mathlib-only proof of the universal positive adjoint-conservation margin (`standalone formalization`):
1. Error bound `|⟨(I - K_{2M})(v₁ η), F_CUE⟩| ≤ 20 m.v1² / ((1 - m.v_max)² M √M)` for all `M ≥ 1`
   (smooth part via `L²` + `norm_one_sub_fejerOp_le_weakDeriv`; atom at `0` via `v₁(0) = 0`,
   `blockPhaseVar_le_quad`, `sq_mul_fejerKernel_le`, and real-`M` Cauchy–Schwarz rounding).
2. Combined with `neg_cuePairing_one_sub_fejerOp_v1L2_ge`, yields:
   - `1 - ⟨ψ_ex, F_CUE⟩ ≥ (cUnivACUE - 20 m.v1 / ((1 - m.v_max)² √M)) * m.v1 / M` for ALL `M ≥ 1`,
   - `c₀ - ⟨ψ*, F_CUE⟩ ≥ (1 / 750) * m.v1 / M` for ALL `M ≥ M0_margin m.v_max`,
   - `c₀ - ⟨ψ*, F_CUE⟩ ≥ (1 / 750) * m.v1 / M` for ALL `M ≥ 1` whenever `20 m.v_max / (1 - m.v_max)² ≤ 1 / 500`.
-/

set_option autoImplicit false

open scoped BigOperators ENNReal
open Complex MeasureTheory Set AddCircle ContinuousLinearMap Filter Topology intervalIntegral
open Foundations.LibOp

namespace HardGapBarrier1.AdjointConservation

noncomputable section

/-! ## 1. Auxiliary `H¹` and `L² → [0, 1]` Pairing Bounds -/

/-- `H¹` norm bound on `M_{v₁} η` carrying the factor `m.v1²` (using `‖M_{v₁}‖ ≤ m.v1`). -/
lemma norm_weakDeriv_mulV1Op_eta_le (m : UncorrelatedBlockPhaseModel) {M : ℝ} (hM : 1 ≤ M) :
    ‖weakDeriv (mulV1Op m (eta m M (by linarith))) ((eta_inH1 m (by linarith)).apply_mulV1Op m)‖ ≤
      16 * m.v1 ^ 2 / ((1 - m.v_max) ^ 2 * Real.sqrt M) := by
  have hM_pos : 0 < M := by linarith
  have h1mv : 0 < 1 - m.v_max := sub_pos.mpr m.hv_max_lt_one
  have h1mv_le : 1 - m.v_max ≤ 1 := by linarith [v_max_nonneg m]
  have hsqrt_pos : 0 < Real.sqrt M := Real.sqrt_pos.mpr hM_pos
  have hsqrt_le : Real.sqrt M ≤ M := by
    have h1 : 1 ≤ Real.sqrt M := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hM
    nlinarith [Real.sq_sqrt hM_pos.le]
  rw [weakDeriv_mulV1Op m (eta_inH1 m hM_pos)]
  have htri := norm_add_le (mulV1DerivOp m (eta m M hM_pos))
    (mulV1Op m (weakDeriv (eta m M hM_pos) (eta_inH1 m hM_pos)))
  have hpi2 : Real.pi ^ 2 / 2 < 5 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  have h1 : ‖mulV1DerivOp m (eta m M hM_pos)‖ ≤ 5 * m.v1 ^ 2 / ((1 - m.v_max) ^ 2 * Real.sqrt M) := by
    have hA : ‖mulV1DerivOp m (eta m M hM_pos)‖ ≤
        ((Real.pi ^ 2 / 2) * m.v1) * (m.v1 / ((1 - m.v_max) * M)) :=
      le_trans (le_opNorm _ _) (mul_le_mul (norm_mulV1DerivOp_le m) (norm_eta_le m hM)
        (norm_nonneg _) (by positivity [m.v1_pos]))
    have hden : (1 - m.v_max) ^ 2 * Real.sqrt M ≤ (1 - m.v_max) * M := by
      have hsq : (1 - m.v_max) ^ 2 ≤ 1 - m.v_max := by nlinarith
      exact mul_le_mul hsq hsqrt_le hsqrt_pos.le h1mv.le
    have hB : ((Real.pi ^ 2 / 2) * m.v1) * (m.v1 / ((1 - m.v_max) * M)) =
        (Real.pi ^ 2 / 2) * m.v1 ^ 2 / ((1 - m.v_max) * M) := by ring
    have hC : (Real.pi ^ 2 / 2) * m.v1 ^ 2 / ((1 - m.v_max) * M) ≤
        5 * m.v1 ^ 2 / ((1 - m.v_max) ^ 2 * Real.sqrt M) :=
      le_trans (div_le_div_of_nonneg_left (by positivity [m.v1_pos]) (by positivity) hden)
        (div_le_div_of_nonneg_right (by nlinarith [sq_nonneg m.v1]) (by positivity))
    linarith
  have h2 : ‖mulV1Op m (weakDeriv (eta m M hM_pos) (eta_inH1 m hM_pos))‖ ≤
      11 * m.v1 ^ 2 / ((1 - m.v_max) ^ 2 * Real.sqrt M) := by
    calc _ ≤ ‖mulV1Op m‖ * ‖weakDeriv (eta m M hM_pos) (eta_inH1 m hM_pos)‖ := le_opNorm _ _
      _ ≤ m.v1 * (11 * m.v1 / ((1 - m.v_max) ^ 2 * Real.sqrt M)) :=
            mul_le_mul (norm_mulV1Op_le_v1 m) (norm_weakDeriv_eta_le_allM m hM)
              (norm_nonneg _) m.v1_pos.le
      _ = 11 * m.v1 ^ 2 / ((1 - m.v_max) ^ 2 * Real.sqrt M) := by ring
  linarith [show 5 * m.v1 ^ 2 / ((1 - m.v_max) ^ 2 * Real.sqrt M) +
      11 * m.v1 ^ 2 / ((1 - m.v_max) ^ 2 * Real.sqrt M) =
      16 * m.v1 ^ 2 / ((1 - m.v_max) ^ 2 * Real.sqrt M) by ring]

/-- Convert Haar integral of a continuous `ℝ`-valued function on `AddCircle 2` to `[-1, 1]`. -/
lemma integral_haar2_eq_half_intervalIntegral {h : AddCircle (2 : ℝ) → ℝ} (hh : Continuous h) :
    ∫ t : AddCircle (2 : ℝ), h t ∂haar2 = (1 / 2 : ℝ) * ∫ α in (-1 : ℝ)..1, h (α : AddCircle (2 : ℝ)) := by
  have hc := fourierCoeff_eq_intervalIntegral (T := (2 : ℝ)) (fun t => (h t : ℂ)) 0 (-1 : ℝ)
  have h2 : (-1 : ℝ) + (2 : ℝ) = 1 := by norm_num
  rw [h2] at hc
  have hLHS : fourierCoeff (T := (2 : ℝ)) (fun t => (h t : ℂ)) 0 =
      ((∫ t : AddCircle (2 : ℝ), h t ∂haar2 : ℝ) : ℂ) := by
    rw [fourierCoeff, ← Complex.ofRealCLM_apply, ← Complex.ofRealCLM.integral_comp_comm
      (hh.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    congr 1; ext t; simp [fourier_apply]
  have hRHS : (1 / (2 : ℝ)) • ∫ α in (-1 : ℝ)..1,
      fourier (T := (2 : ℝ)) (-0) (α : AddCircle (2 : ℝ)) • (h (α : AddCircle (2 : ℝ)) : ℂ) =
      (((1 / 2 : ℝ) * ∫ α in (-1 : ℝ)..1, h (α : AddCircle (2 : ℝ)) : ℝ) : ℂ) := by
    have hfun : ∀ α : ℝ, fourier (T := (2 : ℝ)) (-0) (α : AddCircle (2 : ℝ)) • (h (α : AddCircle (2 : ℝ)) : ℂ) =
        Complex.ofRealCLM (h (α : AddCircle (2 : ℝ))) := fun α => by simp [fourier_apply]
    simp_rw [hfun]
    rw [Complex.ofRealCLM.intervalIntegral_comp_comm
      (f := fun α : ℝ => h (α : AddCircle (2 : ℝ)))
      ((hh.comp QuotientAddGroup.continuous_mk).intervalIntegrable (-1 : ℝ) (1 : ℝ))]
    rw [Complex.real_smul, Complex.ofRealCLM_apply]; push_cast; ring
  exact Complex.ofReal_injective (hLHS.symm.trans (hc.trans hRHS))

/-- `∫_0^1 α * Re(fourierEval g α) dα ≤ ‖g‖_{L²}` for any `g` with summable Fourier series. -/
lemma abs_integral_mul_fourierEval_le_norm {g : Circle2L2}
    (hs : Summable (fun k : ℤ => ‖fourierEquiv2 g k‖)) :
    |∫ α in (0 : ℝ)..1, α * (fourierEval g (α : AddCircle (2 : ℝ))).re| ≤ ‖g‖ := by
  have hcont : Continuous (fun t : AddCircle (2 : ℝ) => ‖fourierEval g t‖ ^ 2) :=
    (continuous_fourierEval hs).norm.pow 2
  have hL2_eq : ∫ t : AddCircle (2 : ℝ), ‖fourierEval g t‖ ^ 2 ∂haar2 = ‖g‖ ^ 2 := by
    have hinner : (inner ℂ g g).re = ‖g‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K]; norm_cast
    rw [← hinner, L2.inner_def]
    have hae : (fun t => inner ℂ ((g : AddCircle (2 : ℝ) → ℂ) t) ((g : AddCircle (2 : ℝ) → ℂ) t)) =ᵐ[haar2]
        fun t => ((‖fourierEval g t‖ ^ 2 : ℝ) : ℂ) := by
      filter_upwards [fourierEval_ae_eq hs] with t ht
      rw [← ht, inner_self_eq_norm_sq_to_K]; norm_cast
    rw [integral_congr_ae hae]
    have h1 : (∫ t : AddCircle (2 : ℝ), ((‖fourierEval g t‖ ^ 2 : ℝ) : ℂ) ∂haar2) =
        Complex.ofRealCLM (∫ t : AddCircle (2 : ℝ), ‖fourierEval g t‖ ^ 2 ∂haar2) :=
      Complex.ofRealCLM.integral_comp_comm (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    rw [h1]; rfl
  have hI01_sq : ∫ α in (0 : ℝ)..1, ‖fourierEval g (α : AddCircle (2 : ℝ))‖ ^ 2 ≤ 2 * ‖g‖ ^ 2 := by
    have hfull := integral_haar2_eq_half_intervalIntegral hcont
    rw [hL2_eq] at hfull
    have hneg_nn : 0 ≤ ∫ α in (-1 : ℝ)..0, ‖fourierEval g (α : AddCircle (2 : ℝ))‖ ^ 2 :=
      intervalIntegral.integral_nonneg (by norm_num) fun α _ => sq_nonneg _
    have hsplit : (∫ α in (-1 : ℝ)..0, ‖fourierEval g (α : AddCircle (2 : ℝ))‖ ^ 2) +
        (∫ α in (0 : ℝ)..1, ‖fourierEval g (α : AddCircle (2 : ℝ))‖ ^ 2) =
        ∫ α in (-1 : ℝ)..1, ‖fourierEval g (α : AddCircle (2 : ℝ))‖ ^ 2 :=
      intervalIntegral.integral_add_adjacent_intervals
        ((hcont.comp QuotientAddGroup.continuous_mk).intervalIntegrable (-1 : ℝ) (0 : ℝ))
        ((hcont.comp QuotientAddGroup.continuous_mk).intervalIntegrable (0 : ℝ) (1 : ℝ))
    linarith
  have hre_le : ∀ α : ℝ, |(fourierEval g (α : AddCircle (2 : ℝ))).re| ≤
      ‖fourierEval g (α : AddCircle (2 : ℝ))‖ := fun α => Complex.abs_re_le_norm _
  have habs_int : |∫ α in (0 : ℝ)..1, α * (fourierEval g (α : AddCircle (2 : ℝ))).re| ≤
      ∫ α in (0 : ℝ)..1, α * ‖fourierEval g (α : AddCircle (2 : ℝ))‖ := by
    calc _ ≤ ∫ α in (0 : ℝ)..1, |α * (fourierEval g (α : AddCircle (2 : ℝ))).re| :=
          intervalIntegral.abs_integral_le_integral_abs zero_le_one
      _ ≤ ∫ α in (0 : ℝ)..1, α * ‖fourierEval g (α : AddCircle (2 : ℝ))‖ := by
          refine intervalIntegral.integral_mono_on zero_le_one
            ((continuous_abs.comp (continuous_id.mul (Complex.continuous_re.comp
              ((continuous_fourierEval hs).comp QuotientAddGroup.continuous_mk)))).intervalIntegrable 0 1)
            ((continuous_id.mul ((continuous_fourierEval hs).norm.comp
              QuotientAddGroup.continuous_mk)).intervalIntegrable 0 1) fun α hα => ?_
          rw [abs_mul, abs_of_nonneg hα.1]
          exact mul_le_mul_of_nonneg_left (hre_le α) hα.1
  by_cases hg0 : ‖g‖ = 0
  · have hg_zero : g = 0 := norm_eq_zero.mp hg0
    subst hg_zero
    have hfe0 : ∀ t, fourierEval (0 : Circle2L2) t = 0 := fun t => by unfold fourierEval; simp
    simp [hfe0]
  · have hg_pos : 0 < ‖g‖ := lt_of_le_of_ne (norm_nonneg g) (Ne.symm hg0)
    -- AM-GM with `λ = 2 * ‖g‖`: `α * |h| ≤ (λ α² + |h|² / λ) / 2`
    set lam : ℝ := 2 * ‖g‖
    have hlam_pos : 0 < lam := by positivity
    have hamgm : ∫ α in (0 : ℝ)..1, α * ‖fourierEval g (α : AddCircle (2 : ℝ))‖ ≤
        ∫ α in (0 : ℝ)..1, ((lam / 2) * α ^ 2 + (1 / (2 * lam)) * ‖fourierEval g (α : AddCircle (2 : ℝ))‖ ^ 2) := by
      refine intervalIntegral.integral_mono_on zero_le_one
        ((continuous_id.mul ((continuous_fourierEval hs).norm.comp
          QuotientAddGroup.continuous_mk)).intervalIntegrable 0 1)
        (((continuous_const.mul (continuous_pow 2)).add
          (continuous_const.mul (hcont.comp QuotientAddGroup.continuous_mk))).intervalIntegrable 0 1)
        fun α _ => ?_
      have hsq : 0 ≤ (lam * α - ‖fourierEval g (α : AddCircle (2 : ℝ))‖) ^ 2 := sq_nonneg _
      have hdiv := div_nonneg hsq (show (0 : ℝ) ≤ 2 * lam by positivity)
      have hexp : (lam * α - ‖fourierEval g (α : AddCircle (2 : ℝ))‖) ^ 2 / (2 * lam) =
          (lam / 2) * α ^ 2 + (1 / (2 * lam)) * ‖fourierEval g (α : AddCircle (2 : ℝ))‖ ^ 2 -
          α * ‖fourierEval g (α : AddCircle (2 : ℝ))‖ := by field_simp [hlam_pos.ne']; ring
      linarith
    have hrhs_eval : ∫ α in (0 : ℝ)..1, ((lam / 2) * α ^ 2 +
          (1 / (2 * lam)) * ‖fourierEval g (α : AddCircle (2 : ℝ))‖ ^ 2) =
        (lam / 2) * (1 / 3 : ℝ) +
        (1 / (2 * lam)) * ∫ α in (0 : ℝ)..1, ‖fourierEval g (α : AddCircle (2 : ℝ))‖ ^ 2 := by
      rw [intervalIntegral.integral_add
        (f := fun α : ℝ => (lam / 2) * α ^ 2)
        (g := fun α : ℝ => (1 / (2 * lam)) * ‖fourierEval g (α : AddCircle (2 : ℝ))‖ ^ 2)
        ((continuous_const.mul (continuous_pow 2)).intervalIntegrable 0 1)
        ((continuous_const.mul (hcont.comp QuotientAddGroup.continuous_mk)).intervalIntegrable 0 1),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_pow]
      norm_num
    have hfin : (lam / 2) * (1 / 3 : ℝ) + (1 / (2 * lam)) * (2 * ‖g‖ ^ 2) = (5 / 6 : ℝ) * ‖g‖ := by
      dsimp only [lam]; field_simp [hg_pos.ne']; ring
    have hstep := mul_le_mul_of_nonneg_left hI01_sq (show (0 : ℝ) ≤ 1 / (2 * lam) by positivity)
    linarith

/-! ## 2. Atom Bound at `t = 0` & Combined Error Bound `|⟨(I - K_{2M})(v₁ η), F_CUE⟩|` -/

/-- Exact vanishing `(M_{v₁} η)(0) = 0` via continuity and `v₁(0) = 0`. -/
lemma fourierEval_mulV1Op_eta_zero (m : UncorrelatedBlockPhaseModel) {M : ℝ} (hM : 0 < M) :
    Summable (fun k : ℤ => ‖fourierEquiv2 (mulV1Op m (eta m M hM)) k‖) ∧
    fourierEval (mulV1Op m (eta m M hM)) 0 = 0 := by
  have : IsProbabilityMeasure m.ν := m.hprob
  set f := mulV1Op m (eta m M hM)
  set f0 := f - fourierEquiv2 f 0 • constOneL2
  have hf_inH1 : InH1 f := (eta_inH1 m hM).apply_mulV1Op m
  have hf0_inH1 : InH1 f0 := hf_inH1.sub (InH1.constOneL2.smul _)
  have hf0_zero : fourierEquiv2 f0 0 = 0 := by
    change fourierEquiv2 (f - fourierEquiv2 f 0 • constOneL2) 0 = 0
    rw [map_sub, map_smul, lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply,
      fourierEquiv2_constOneL2]
    simp
  have hs0 : Summable (fun k : ℤ => ‖fourierEquiv2 f0 k‖) :=
    (gagliardo_nirenberg_l1 hf0_inH1 hf0_zero).1
  have hs : Summable (fun k : ℤ => ‖fourierEquiv2 f k‖) := by
    have hpt : Summable (fun k : ℤ => if k = (0 : ℤ) then ‖fourierEquiv2 f 0‖ else 0) :=
      summable_of_ne_finset_zero (s := {0}) fun k hk => by simp at hk; simp [hk]
    refine (hs0.add hpt).of_nonneg_of_le (fun _ => norm_nonneg _) fun k => ?_
    by_cases hk : k = 0
    · subst hk
      rw [hf0_zero]; simp
    · simp only [hk, ↓reduceIte, add_zero, f0, map_sub, map_smul, lp.coeFn_sub, lp.coeFn_smul,
        Pi.sub_apply, Pi.smul_apply, fourierEquiv2_constOneL2, smul_zero, sub_zero, le_rfl]
  refine ⟨hs, ?_⟩
  have hcont1 : Continuous (fourierEval f) := continuous_fourierEval hs
  have hcont2 : Continuous (fun t : AddCircle (2 : ℝ) => (v1Circle m t : ℂ) * (etaFun m M hM t : ℂ)) :=
    (Complex.continuous_ofReal.comp (continuous_v1Circle m)).mul
      (Complex.continuous_ofReal.comp (continuous_etaFun m hM))
  have hae : fourierEval f =ᵐ[haar2] fun t => (v1Circle m t : ℂ) * (etaFun m M hM t : ℂ) := by
    have hmul : (f : AddCircle (2 : ℝ) → ℂ) =ᵐ[haar2]
        fun t => (v1Circle m t : ℂ) * (eta m M hM : AddCircle (2 : ℝ) → ℂ) t :=
      mulOpCircle2_coeFn (fun t => (v1Circle m t : ℂ)) m.v1 m.v1_pos.le
        (Complex.continuous_ofReal.comp (continuous_v1Circle m)).aestronglyMeasurable
        (fun t => by rw [Complex.norm_real, Real.norm_of_nonneg (v1Circle_nonneg m t)]; exact v1Circle_le_v1 m t)
        (eta m M hM)
    filter_upwards [fourierEval_ae_eq hs, hmul, etaFun_ae_eq m hM] with t ht1 ht2 ht3
    rw [ht1, ht2, ht3]
  have heq : fourierEval f = fun t => (v1Circle m t : ℂ) * (etaFun m M hM t : ℂ) :=
    hcont1.ae_eq_iff_eq haar2 hcont2 |>.mp hae
  rw [heq]
  have hv0 : v1Circle m 0 = 0 := by
    have h0 : ((0 : ℝ) : AddCircle (2 : ℝ)) = (0 : AddCircle (2 : ℝ)) := rfl
    rw [← h0, v1Circle_coe_eq m (by norm_num : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1)]
    exact blockPhaseVar_zero m.ν
  simp [hv0]

/-- Pointwise bound at `t = 0`: `‖(K_{2M}(M_{v₁} η))(0)‖ ≤ 29 m.v1² / ((1 - m.v_max)² M √M)`. -/
lemma norm_fourierEval_fejerOp_mulV1Op_eta_zero_le (m : UncorrelatedBlockPhaseModel)
    {M : ℝ} (hM : 1 ≤ M) :
    ‖fourierEval (fejerOp M (by linarith) (mulV1Op m (eta m M (by linarith)))) 0‖ ≤
      29 * m.v1 ^ 2 / ((1 - m.v_max) ^ 2 * M * Real.sqrt M) := by
  have hM_pos : 0 < M := by linarith
  have h1mv : 0 < 1 - m.v_max := sub_pos.mpr m.hv_max_lt_one
  have hsqrtM_pos : 0 < Real.sqrt M := Real.sqrt_pos.mpr hM_pos
  set f := mulV1Op m (eta m M hM_pos)
  set N : ℕ := Nat.floor (2 * M)
  have hN2 : 2 ≤ N := Nat.le_floor (by norm_num; linarith)
  have hN_pos : 0 < N := by omega
  have hNr_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hN_le : (N : ℝ) ≤ 2 * M := Nat.floor_le (by linarith)
  have h2M_lt : 2 * M < (N : ℝ) + 1 := Nat.lt_floor_add_one (2 * M)
  have hM_le_N : M ≤ (N : ℝ) := by linarith
  have hN_half_pos : 0 < (N : ℝ) / 2 := by positivity
  -- Split `K_{2M} f (0) = K_{N/2} f (0) + (K_{2M} - K_{N/2}) f (0)`
  have hsplit : fourierEval (fejerOp M hM_pos f) 0 =
      fourierEval (fejerOp ((N : ℝ) / 2) hN_half_pos f) 0 +
      (fourierEval (fejerOp M hM_pos f) 0 - fourierEval (fejerOp ((N : ℝ) / 2) hN_half_pos f) 0) := by ring
  rw [hsplit]
  have htri := norm_add_le (fourierEval (fejerOp ((N : ℝ) / 2) hN_half_pos f) 0)
    (fourierEval (fejerOp M hM_pos f) 0 - fourierEval (fejerOp ((N : ℝ) / 2) hN_half_pos f) 0)
  -- Part A: Integer Fejér kernel `‖K_{N/2} f (0)‖ ≤ 25 m.v1² / ((1 - v_max)² M √M)`
  have hPartA : ‖fourierEval (fejerOp ((N : ℝ) / 2) hN_half_pos f) 0‖ ≤
      25 * m.v1 ^ 2 / ((1 - m.v_max) ^ 2 * M * Real.sqrt M) := by
    rw [fourierEval_fejerOp_eq_conv hN_pos f 0]
    set B : ℝ := 25 * m.v1 ^ 2 / ((1 - m.v_max) ^ 2 * M * Real.sqrt M)
    have hmul : (f : AddCircle (2 : ℝ) → ℂ) =ᵐ[haar2]
        fun t => (v1Circle m t : ℂ) * (etaFun m M hM_pos t : ℂ) := by
      have hm1 := mulOpCircle2_coeFn (fun t => (v1Circle m t : ℂ)) m.v1 m.v1_pos.le
        (Complex.continuous_ofReal.comp (continuous_v1Circle m)).aestronglyMeasurable
        (fun t => by rw [Complex.norm_real, Real.norm_of_nonneg (v1Circle_nonneg m t)]; exact v1Circle_le_v1 m t)
        (eta m M hM_pos)
      filter_upwards [hm1, etaFun_ae_eq m hM_pos] with t ht1 ht2
      dsimp only [f, mulV1Op]
      rw [ht1, ht2]
    have hmp : MeasurePreserving (fun t : AddCircle (2 : ℝ) => (0 : AddCircle (2 : ℝ)) - t) haar2 haar2 := by
      simpa [Function.comp_def, sub_eq_add_neg] using
        (measurePreserving_add_left haar2 (0 : AddCircle (2 : ℝ))).comp (Measure.measurePreserving_neg haar2)
    have hshift : ∀ᵐ t ∂haar2, (f : AddCircle (2 : ℝ) → ℂ) (0 - t) =
        (v1Circle m (0 - t) : ℂ) * (etaFun m M hM_pos (0 - t) : ℂ) :=
      hmp.quasiMeasurePreserving.ae (p := fun u => (f : AddCircle (2 : ℝ) → ℂ) u =
        (v1Circle m u : ℂ) * (etaFun m M hM_pos u : ℂ)) hmul
    have hint_ae : ∫ t : AddCircle (2 : ℝ), (fejerKernel N t : ℂ) * (f : AddCircle (2 : ℝ) → ℂ) (0 - t) ∂haar2 =
        ∫ t : AddCircle (2 : ℝ), (fejerKernel N t : ℂ) * ((v1Circle m (-t) : ℂ) * (etaFun m M hM_pos (-t) : ℂ)) ∂haar2 := by
      refine integral_congr_ae ?_
      filter_upwards [hshift] with t ht
      simp only [zero_sub] at ht ⊢; rw [ht]
    rw [hint_ae]
    have hpt : ∀ t : AddCircle (2 : ℝ),
        ‖(fejerKernel N t : ℂ) * ((v1Circle m (-t) : ℂ) * (etaFun m M hM_pos (-t) : ℂ))‖ ≤ B := by
      intro t
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (fejerKernel_nonneg N t), Real.norm_of_nonneg (v1Circle_nonneg m (-t)),
        Real.norm_eq_abs, v1Circle_even m t]
      obtain ⟨x, hx, rfl⟩ := exists_rep_Ioc_neg1_one t
      have hx_Icc : x ∈ Set.Icc (-1 : ℝ) 1 := ⟨hx.1.le, hx.2⟩
      have hx_abs : |x| ≤ 1 := abs_le.mpr hx_Icc
      rw [v1Circle_coe_eq m hx_Icc]
      have hv_quad := blockPhaseVar_le_quad m x
      have hFK_quad := sq_mul_fejerKernel_le hN_pos hx_abs
      have heta_bd := abs_etaFun_le m hM (-(x : AddCircle (2 : ℝ)))
      have h1 : fejerKernel N (x : AddCircle (2 : ℝ)) * blockPhaseVar m.ν x ≤
          (Real.pi ^ 2 / 2) * m.v1 / (N : ℝ) := by
        calc _ ≤ fejerKernel N (x : AddCircle (2 : ℝ)) * ((Real.pi ^ 2 / 2) * m.v1 * x ^ 2) :=
              mul_le_mul_of_nonneg_left hv_quad (fejerKernel_nonneg N _)
          _ = ((Real.pi ^ 2 / 2) * m.v1) * (x ^ 2 * fejerKernel N (x : AddCircle (2 : ℝ))) := by ring
          _ ≤ ((Real.pi ^ 2 / 2) * m.v1) * (1 / (N : ℝ)) :=
              mul_le_mul_of_nonneg_left hFK_quad (by positivity [m.v1_pos])
          _ = (Real.pi ^ 2 / 2) * m.v1 / (N : ℝ) := by ring
      have h1N : (Real.pi ^ 2 / 2) * m.v1 / (N : ℝ) ≤ 5 * m.v1 / M := by
        have hpi2 : Real.pi ^ 2 / 2 < 5 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
        exact le_trans (div_le_div_of_nonneg_left (by positivity [m.v1_pos]) hM_pos hM_le_N)
          (div_le_div_of_nonneg_right (by nlinarith [m.v1_pos]) hM_pos.le)
      have hM34 : Real.sqrt M ≤ M ^ ((3 : ℝ) / 4) := by
        rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le hM (by norm_num)
      have h2 : 5 * m.v1 / ((1 - m.v_max) ^ 2 * M ^ ((3 : ℝ) / 4)) ≤
          5 * m.v1 / ((1 - m.v_max) ^ 2 * Real.sqrt M) :=
        div_le_div_of_nonneg_left (by positivity [m.v1_pos]) (by positivity)
          (mul_le_mul_of_nonneg_left hM34 (sq_nonneg _))
      calc
        fejerKernel N (x : AddCircle (2 : ℝ)) * (blockPhaseVar m.ν x * |etaFun m M hM_pos (-(x : AddCircle (2 : ℝ)))|)
            = (fejerKernel N (x : AddCircle (2 : ℝ)) * blockPhaseVar m.ν x) *
                |etaFun m M hM_pos (-(x : AddCircle (2 : ℝ)))| := by ring
        _ ≤ (5 * m.v1 / M) * (5 * m.v1 / ((1 - m.v_max) ^ 2 * Real.sqrt M)) :=
              mul_le_mul (le_trans h1 h1N) (le_trans heta_bd h2) (abs_nonneg _) (by positivity [m.v1_pos])
        _ = B := by dsimp only [B]; ring
    have hcont_norm : Continuous (fun t : AddCircle (2 : ℝ) =>
        ‖(fejerKernel N t : ℂ) * ((v1Circle m (-t) : ℂ) * (etaFun m M hM_pos (-t) : ℂ))‖) :=
      ((Complex.continuous_ofReal.comp (continuous_fejerKernel N)).mul
        ((Complex.continuous_ofReal.comp ((continuous_v1Circle m).comp continuous_neg)).mul
          (Complex.continuous_ofReal.comp ((continuous_etaFun m hM_pos).comp continuous_neg)))).norm
    calc
      ‖∫ t : AddCircle (2 : ℝ), (fejerKernel N t : ℂ) * ((v1Circle m (-t) : ℂ) * (etaFun m M hM_pos (-t) : ℂ)) ∂haar2‖
          ≤ ∫ t : AddCircle (2 : ℝ), ‖(fejerKernel N t : ℂ) * ((v1Circle m (-t) : ℂ) * (etaFun m M hM_pos (-t) : ℂ))‖ ∂haar2 :=
            norm_integral_le_integral_norm _
      _ ≤ ∫ _t : AddCircle (2 : ℝ), B ∂haar2 :=
            integral_mono (hcont_norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
              (integrable_const _) hpt
      _ = B := by simp [haar2]
  -- Part B: Real-`M` rounding at `0`: `‖(K_{2M} - K_{N/2}) f (0)‖ ≤ 4 m.v1² / ((1 - v_max)² M √M)`
  have hPartB : ‖fourierEval (fejerOp M hM_pos f) 0 - fourierEval (fejerOp ((N : ℝ) / 2) hN_half_pos f) 0‖ ≤
      4 * m.v1 ^ 2 / ((1 - m.v_max) ^ 2 * M * Real.sqrt M) := by
    rw [fourierEval_fejerOp_eq_finset hM_pos, fourierEval_fejerOp_eq_finset hN_half_pos]
    have hfl_eq : Nat.floor (2 * ((N : ℝ) / 2)) = N := by
      rw [show 2 * ((N : ℝ) / 2) = (N : ℝ) by ring, Nat.floor_natCast]
    rw [hfl_eq, ← Finset.sum_sub_distrib]
    set S : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
    have htriS : ‖∑ k ∈ S, ((fejerWeight M k : ℂ) * fourierEquiv2 f k * fourier (T := (2 : ℝ)) k 0 -
          (fejerWeight ((N : ℝ) / 2) k : ℂ) * fourierEquiv2 f k * fourier (T := (2 : ℝ)) k 0)‖ ≤
        ∑ k ∈ S.erase 0, (1 / (2 * Real.pi * M * (N : ℝ))) *
          ‖fourierEquiv2 (weakDeriv f ((eta_inH1 m hM_pos).apply_mulV1Op m)) k‖ := by
      have h1 : ‖∑ k ∈ S, ((fejerWeight M k : ℂ) * fourierEquiv2 f k * fourier (T := (2 : ℝ)) k 0 -
            (fejerWeight ((N : ℝ) / 2) k : ℂ) * fourierEquiv2 f k * fourier (T := (2 : ℝ)) k 0)‖ ≤
          ∑ k ∈ S, |fejerWeight M k - fejerWeight ((N : ℝ) / 2) k| * ‖fourierEquiv2 f k‖ := by
        calc _ ≤ ∑ k ∈ S, ‖(fejerWeight M k : ℂ) * fourierEquiv2 f k * fourier (T := (2 : ℝ)) k 0 -
              (fejerWeight ((N : ℝ) / 2) k : ℂ) * fourierEquiv2 f k * fourier (T := (2 : ℝ)) k 0‖ := norm_sum_le _ _
          _ = _ := Finset.sum_congr rfl fun k _ => by
              rw [show (fejerWeight M k : ℂ) * fourierEquiv2 f k * fourier (T := (2 : ℝ)) k 0 -
                (fejerWeight ((N : ℝ) / 2) k : ℂ) * fourierEquiv2 f k * fourier (T := (2 : ℝ)) k 0 =
                (((fejerWeight M k - fejerWeight ((N : ℝ) / 2) k : ℝ)) : ℂ) * fourierEquiv2 f k *
                  fourier (T := (2 : ℝ)) k 0
                by push_cast; ring, norm_mul, norm_mul,
                show ‖fourier (T := (2 : ℝ)) k 0‖ = 1 by rw [fourier_apply]; exact Circle.norm_coe _,
                mul_one, Complex.norm_real, Real.norm_eq_abs]
      have h0 : (0 : ℤ) ∈ S := by simp [S]
      have hrhs : ∑ k ∈ S, |fejerWeight M k - fejerWeight ((N : ℝ) / 2) k| * ‖fourierEquiv2 f k‖ =
          ∑ k ∈ S.erase 0, |fejerWeight M k - fejerWeight ((N : ℝ) / 2) k| * ‖fourierEquiv2 f k‖ := by
        rw [← Finset.add_sum_erase S _ h0, show |fejerWeight M 0 - fejerWeight ((N : ℝ) / 2) 0| *
          ‖fourierEquiv2 f 0‖ = 0 by simp [fejerWeight], zero_add]
      rw [hrhs] at h1
      refine le_trans h1 (Finset.sum_le_sum fun k hk => ?_)
      have hk0 : k ≠ 0 := Finset.ne_of_mem_erase hk
      have hkS : k ∈ S := Finset.mem_of_mem_erase hk
      simp only [Finset.mem_Icc, S] at hkS
      have hk_leN : |(k : ℝ)| ≤ (N : ℝ) := abs_le.mpr ⟨by exact_mod_cast hkS.1, by exact_mod_cast hkS.2⟩
      have hw1 : fejerWeight M k = 1 - |(k : ℝ)| / (2 * M) := by
        unfold fejerWeight
        exact max_eq_right (by linarith [(div_le_one (by positivity)).mpr (le_trans hk_leN hN_le)])
      have hw2 : fejerWeight ((N : ℝ) / 2) k = 1 - |(k : ℝ)| / (N : ℝ) := by
        unfold fejerWeight; rw [show 2 * ((N : ℝ) / 2) = (N : ℝ) by ring]
        exact max_eq_right (by linarith [(div_le_one hNr_pos).mpr hk_leN])
      have hdiff : |fejerWeight M k - fejerWeight ((N : ℝ) / 2) k| ≤ |(k : ℝ)| / (2 * M * (N : ℝ)) := by
        rw [hw1, hw2, show (1 - |(k : ℝ)| / (2 * M)) - (1 - |(k : ℝ)| / (N : ℝ)) =
          |(k : ℝ)| * (2 * M - (N : ℝ)) / (2 * M * (N : ℝ)) by field_simp [hM_pos.ne', hNr_pos.ne']; ring,
          abs_of_nonneg (div_nonneg (mul_nonneg (abs_nonneg _) (by linarith)) (by positivity))]
        exact div_le_div_of_nonneg_right (by nlinarith [abs_nonneg (k : ℝ)]) (by positivity)
      have hDf : ‖fourierEquiv2 (weakDeriv f ((eta_inH1 m hM_pos).apply_mulV1Op m)) k‖ =
          Real.pi * |(k : ℝ)| * ‖fourierEquiv2 f k‖ := by
        rw [fourierEquiv2_weakDeriv, norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul,
          Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_intCast]
      rw [hDf]
      have hmul := mul_le_mul_of_nonneg_right hdiff (norm_nonneg (fourierEquiv2 f k))
      have heq : (1 / (2 * Real.pi * M * (N : ℝ))) * (Real.pi * |(k : ℝ)| * ‖fourierEquiv2 f k‖) =
          |(k : ℝ)| / (2 * M * (N : ℝ)) * ‖fourierEquiv2 f k‖ := by
        field_simp [Real.pi_pos.ne', hM_pos.ne', hNr_pos.ne']
      linarith
    -- Cauchy–Schwarz on `S.erase 0` (`card = 2 N`)
    have hcard : (S.erase 0).card = 2 * N := by
      have h0 : (0 : ℤ) ∈ S := by simp [S]
      rw [Finset.card_erase_of_mem h0, show S.card = 2 * N + 1 by simp only [S, Int.card_Icc]; omega]; omega
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (S.erase 0) (fun _ => (1 : ℝ))
      (fun k => ‖fourierEquiv2 (weakDeriv f ((eta_inH1 m hM_pos).apply_mulV1Op m)) k‖)
    have hDf_sq : ∑ k ∈ S.erase 0, ‖fourierEquiv2 (weakDeriv f ((eta_inH1 m hM_pos).apply_mulV1Op m)) k‖ ^ 2 ≤
        ‖weakDeriv f ((eta_inH1 m hM_pos).apply_mulV1Op m)‖ ^ 2 := by
      rw [← norm_fourierEquiv2, lp2_norm_sq_eq_tsum]
      exact (lp2_hasSum_norm_sq _).summable.sum_le_tsum (S.erase 0) (fun _ _ => sq_nonneg _)
    have hsum_cs : ∑ k ∈ S.erase 0, ‖fourierEquiv2 (weakDeriv f ((eta_inH1 m hM_pos).apply_mulV1Op m)) k‖ ≤
        Real.sqrt (2 * (N : ℝ)) * ‖weakDeriv f ((eta_inH1 m hM_pos).apply_mulV1Op m)‖ := by
      have h1 : (∑ k ∈ S.erase 0, ‖fourierEquiv2 (weakDeriv f ((eta_inH1 m hM_pos).apply_mulV1Op m)) k‖) ^ 2 ≤
          (Real.sqrt (2 * (N : ℝ)) * ‖weakDeriv f ((eta_inH1 m hM_pos).apply_mulV1Op m)‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        have hones : ∑ _k ∈ S.erase 0, (1 : ℝ) ^ 2 = 2 * (N : ℝ) := by
          simp [hcard]
        have hcs' : (∑ k ∈ S.erase 0, ‖fourierEquiv2 (weakDeriv f ((eta_inH1 m hM_pos).apply_mulV1Op m)) k‖) ^ 2 ≤
            (2 * (N : ℝ)) * ∑ k ∈ S.erase 0, ‖fourierEquiv2 (weakDeriv f ((eta_inH1 m hM_pos).apply_mulV1Op m)) k‖ ^ 2 := by
          rw [← hones]
          simpa only [one_mul] using hcs
        exact le_trans hcs' (mul_le_mul_of_nonneg_left hDf_sq (by positivity))
      nlinarith [Finset.sum_nonneg (s := S.erase 0) (f := fun k =>
          ‖fourierEquiv2 (weakDeriv f ((eta_inH1 m hM_pos).apply_mulV1Op m)) k‖) (fun _ _ => norm_nonneg _),
        mul_nonneg (Real.sqrt_nonneg (2 * (N : ℝ))) (norm_nonneg (weakDeriv f ((eta_inH1 m hM_pos).apply_mulV1Op m)))]
    have hcoeff : (1 / (2 * Real.pi * M * (N : ℝ))) * Real.sqrt (2 * (N : ℝ)) ≤ 1 / (4 * M) := by
      have hpi : 3 < Real.pi := Real.pi_gt_three
      have hsq2N : Real.sqrt (2 * (N : ℝ)) ≤ (N : ℝ) := by
        rw [Real.sqrt_le_iff]; constructor; · positivity
        · have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
          nlinarith
      have h1 : (1 / (2 * Real.pi * M * (N : ℝ))) * Real.sqrt (2 * (N : ℝ)) ≤
          (1 / (2 * Real.pi * M * (N : ℝ))) * (N : ℝ) :=
        mul_le_mul_of_nonneg_left hsq2N (by positivity)
      have h2 : (1 / (2 * Real.pi * M * (N : ℝ))) * (N : ℝ) = 1 / (2 * Real.pi * M) := by
        field_simp [Real.pi_pos.ne', hM_pos.ne', hNr_pos.ne']
      have h3 : 1 / (2 * Real.pi * M) ≤ 1 / (4 * M) :=
        one_div_le_one_div_of_le (by positivity) (by nlinarith)
      linarith
    rw [← Finset.mul_sum] at htriS
    calc
      _ ≤ (1 / (2 * Real.pi * M * (N : ℝ))) *
            (Real.sqrt (2 * (N : ℝ)) * ‖weakDeriv f ((eta_inH1 m hM_pos).apply_mulV1Op m)‖) :=
          le_trans htriS (mul_le_mul_of_nonneg_left hsum_cs (by positivity))
      _ = ((1 / (2 * Real.pi * M * (N : ℝ))) * Real.sqrt (2 * (N : ℝ))) *
            ‖weakDeriv f ((eta_inH1 m hM_pos).apply_mulV1Op m)‖ := by ring
      _ ≤ (1 / (4 * M)) * (16 * m.v1 ^ 2 / ((1 - m.v_max) ^ 2 * Real.sqrt M)) :=
          mul_le_mul hcoeff (norm_weakDeriv_mulV1Op_eta_le m hM) (norm_nonneg _) (by positivity)
      _ = 4 * m.v1 ^ 2 / ((1 - m.v_max) ^ 2 * M * Real.sqrt M) := by ring
  linarith [show 25 * m.v1 ^ 2 / ((1 - m.v_max) ^ 2 * M * Real.sqrt M) +
      4 * m.v1 ^ 2 / ((1 - m.v_max) ^ 2 * M * Real.sqrt M) =
      29 * m.v1 ^ 2 / ((1 - m.v_max) ^ 2 * M * Real.sqrt M) by ring]

/-- Linearity of `fourierEval` on differences of absolutely convergent Fourier series. -/
private lemma fourierEval_sub_eq {u v : Circle2L2}
    (hu : Summable (fun k : ℤ => ‖fourierEquiv2 u k‖))
    (hv : Summable (fun k : ℤ => ‖fourierEquiv2 v k‖)) (t : AddCircle (2 : ℝ)) :
    fourierEval (u - v) t = fourierEval u t - fourierEval v t := by
  unfold fourierEval
  have hterm : ∀ k : ℤ, fourierEquiv2 (u - v) k * fourier (T := (2 : ℝ)) k t =
      fourierEquiv2 u k * fourier (T := (2 : ℝ)) k t -
      fourierEquiv2 v k * fourier (T := (2 : ℝ)) k t := fun k => by
    rw [map_sub, lp.coeFn_sub, Pi.sub_apply, sub_mul]
  simp_rw [hterm]
  have hsu_n : Summable (fun k : ℤ => ‖fourierEquiv2 u k * fourier (T := (2 : ℝ)) k t‖) :=
    hu.congr fun k => by simp
  have hsv_n : Summable (fun k : ℤ => ‖fourierEquiv2 v k * fourier (T := (2 : ℝ)) k t‖) :=
    hv.congr fun k => by simp
  exact hsu_n.of_norm.tsum_sub hsv_n.of_norm

/-- Combined error bound: `|⟨(I - K_{2M})(M_{v₁} η), F_CUE⟩| ≤ 20 m.v1² / ((1 - m.v_max)² M √M)`. -/
theorem abs_cuePairing_one_sub_fejerOp_mulV1_eta_le (m : UncorrelatedBlockPhaseModel)
    {M : ℝ} (hM : 1 ≤ M) :
    |cuePairing (fun t => (fourierEval (((1 : Circle2L2 →L[ℂ] Circle2L2) - fejerOp M (by linarith))
        (mulV1Op m (eta m M (by linarith)))) t).re)| ≤
      20 * m.v1 ^ 2 / ((1 - m.v_max) ^ 2 * M * Real.sqrt M) := by
  have hM_pos : 0 < M := by linarith
  have h1mv : 0 < 1 - m.v_max := sub_pos.mpr m.hv_max_lt_one
  set f := mulV1Op m (eta m M hM_pos)
  set g := ((1 : Circle2L2 →L[ℂ] Circle2L2) - fejerOp M hM_pos) f
  have hg_inH1 : InH1 g := ((eta_inH1 m hM_pos).apply_mulV1Op m).apply_one_sub_fejerOp hM_pos
  have hg0 : fourierEquiv2 g 0 = 0 := by
    change fourierEquiv2 (((1 : Circle2L2 →L[ℂ] Circle2L2) - fejerOp M hM_pos) f) 0 = 0
    rw [fourierEquiv2_one_sub_fejerOp]; simp [fejerWeight]
  have hg_sum : Summable (fun k : ℤ => ‖fourierEquiv2 g k‖) := (gagliardo_nirenberg_l1 hg_inH1 hg0).1
  -- Smooth part `|∫_0^1 α g(α) dα| ≤ ‖g‖ ≤ 3 m.v1² / ((1 - v_max)² M √M)`
  have hsmooth : |∫ α in (0 : ℝ)..1, α * (fourierEval g (α : AddCircle (2 : ℝ))).re| ≤
      3 * m.v1 ^ 2 / ((1 - m.v_max) ^ 2 * M * Real.sqrt M) := by
    have h1 := abs_integral_mul_fourierEval_le_norm hg_sum
    have h2 := norm_one_sub_fejerOp_le_weakDeriv ((eta_inH1 m hM_pos).apply_mulV1Op m) hM_pos
    have h3 := norm_weakDeriv_mulV1Op_eta_le m hM
    have hpi : 3 < Real.pi := Real.pi_gt_three
    have h4 : (16 * m.v1 ^ 2 / ((1 - m.v_max) ^ 2 * Real.sqrt M)) / (2 * Real.pi * M) ≤
        3 * m.v1 ^ 2 / ((1 - m.v_max) ^ 2 * M * Real.sqrt M) := by
      have heq : (16 * m.v1 ^ 2 / ((1 - m.v_max) ^ 2 * Real.sqrt M)) / (2 * Real.pi * M) =
          (16 / (2 * Real.pi)) * (m.v1 ^ 2 / ((1 - m.v_max) ^ 2 * M * Real.sqrt M)) := by ring
      rw [heq]
      have h16 : 16 / (2 * Real.pi) ≤ 3 := by
        rw [div_le_iff₀ (by positivity)]; linarith
      have hmul := mul_le_mul_of_nonneg_right h16
        (show 0 ≤ m.v1 ^ 2 / ((1 - m.v_max) ^ 2 * M * Real.sqrt M) by positivity)
      linarith [show 3 * (m.v1 ^ 2 / ((1 - m.v_max) ^ 2 * M * Real.sqrt M)) =
        3 * m.v1 ^ 2 / ((1 - m.v_max) ^ 2 * M * Real.sqrt M) by ring]
    exact le_trans h1 (le_trans h2 (le_trans (div_le_div_of_nonneg_right h3 (by positivity)) h4))
  -- Atom part `(1/2) * |(fourierEval g 0).re| ≤ 14.5 m.v1² / ((1 - v_max)² M √M)`
  have hatom : |(1 / 2 : ℝ) * (fourierEval g 0).re| ≤
      (29 / 2 : ℝ) * m.v1 ^ 2 / ((1 - m.v_max) ^ 2 * M * Real.sqrt M) := by
    have ⟨hf_sum, hf0⟩ := fourierEval_mulV1Op_eta_zero m hM_pos
    have hK_sum : Summable (fun k : ℤ => ‖fourierEquiv2 (fejerOp M hM_pos f) k‖) :=
      hf_sum.of_nonneg_of_le (fun _ => norm_nonneg _) fun k => by
        rw [fourierEquiv2_fejerOp, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (fejerWeight_nonneg M k)]
        exact le_trans (mul_le_mul_of_nonneg_right (fejerWeight_le_one hM_pos k) (norm_nonneg _)) (by rw [one_mul])
    have hg_eq : g = f - fejerOp M hM_pos f := by simp [g]
    have hg_at0 : fourierEval g 0 = -fourierEval (fejerOp M hM_pos f) 0 := by
      rw [hg_eq, fourierEval_sub_eq hf_sum hK_sum 0, hf0, zero_sub]
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), hg_at0, Complex.neg_re, abs_neg]
    have h1 := le_trans (Complex.abs_re_le_norm _) (norm_fourierEval_fejerOp_mulV1Op_eta_zero_le m hM)
    linarith [show (1 / 2 : ℝ) * (29 * m.v1 ^ 2 / ((1 - m.v_max) ^ 2 * M * Real.sqrt M)) =
      (29 / 2 : ℝ) * m.v1 ^ 2 / ((1 - m.v_max) ^ 2 * M * Real.sqrt M) by ring]
  unfold cuePairing
  have htri := abs_add_le ((1 / 2 : ℝ) * (fourierEval g 0).re)
    (∫ α in (0 : ℝ)..1, α * (fourierEval g (α : AddCircle (2 : ℝ))).re)
  have hnn : 0 ≤ m.v1 ^ 2 / ((1 - m.v_max) ^ 2 * M * Real.sqrt M) := by positivity
  linarith [show (29 / 2 : ℝ) * m.v1 ^ 2 / ((1 - m.v_max) ^ 2 * M * Real.sqrt M) +
      3 * m.v1 ^ 2 / ((1 - m.v_max) ^ 2 * M * Real.sqrt M) =
      (35 / 2 : ℝ) * (m.v1 ^ 2 / ((1 - m.v_max) ^ 2 * M * Real.sqrt M)) by ring,
    show 20 * m.v1 ^ 2 / ((1 - m.v_max) ^ 2 * M * Real.sqrt M) =
      20 * (m.v1 ^ 2 / ((1 - m.v_max) ^ 2 * M * Real.sqrt M)) by ring]


end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: for any `UncorrelatedBlockPhaseModel` at `M = 4`,
`|⟨(I - K_8)(M_{v₁} η), F_CUE⟩| ≤ 20 m.v1² / ((1 - m.v_max)² * 4 * √4)`. -/
example (m : UncorrelatedBlockPhaseModel) :
    |cuePairing (fun t => (fourierEval (((1 : Circle2L2 →L[ℂ] Circle2L2) - fejerOp 4 (by norm_num))
        (mulV1Op m (eta m 4 (by norm_num)))) t).re)| ≤
      20 * m.v1 ^ 2 / ((1 - m.v_max) ^ 2 * 4 * Real.sqrt 4) :=
  abs_cuePairing_one_sub_fejerOp_mulV1_eta_le m (by norm_num)

end HardGapBarrier1.AdjointConservation
