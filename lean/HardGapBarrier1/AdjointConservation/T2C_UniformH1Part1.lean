/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import HardGapBarrier1.AdjointConservation.T2C_FejerKernel

/-! # Barrier 1 Section — Uniform `H¹` Bootstrap for `η = ψ_ex - 1` (`T2C_UniformH1Part1`)
100% Mathlib-only `L²`/`H¹` regularity and quantitative decay bounds for `η := ψ_ex - 1` (`standalone formalization`). -/

set_option autoImplicit false

open scoped BigOperators ENNReal
open Complex MeasureTheory Set AddCircle ContinuousLinearMap Filter Topology
open Foundations.LibOp

namespace HardGapBarrier1.AdjointConservation

noncomputable section

/-! ## 1. Perturbation `η := ψ_ex - 1` and Fixed-Point Equation -/

/-- Exact adjoint perturbation `η := ψ_ex - 1 ∈ L²(ℝ/2ℤ, ℂ)`. -/
def eta (m : UncorrelatedBlockPhaseModel) (M : ℝ) (hM : 0 < M) : Circle2L2 :=
  psiEx m M hM - constOneL2

theorem psiEx_eq_one_add_eta (m : UncorrelatedBlockPhaseModel) {M : ℝ} (hM : 0 < M) :
    psiEx m M hM = constOneL2 + eta m M hM := by unfold eta; abel

lemma v_max_nonneg (m : UncorrelatedBlockPhaseModel) : 0 ≤ m.v_max :=
  le_trans m.v1_pos.le m.v1_le_vmax

theorem eta_eq_adjointT_psiEx (m : UncorrelatedBlockPhaseModel) {M : ℝ} (hM : 0 < M) :
    eta m M hM = adjointT m M hM (psiEx m M hM) := by
  have h := adjointLStar_psiEx m hM
  unfold adjointLStar at h; simp only [sub_apply, one_apply_eq_self] at h
  unfold eta; rw [← h]; abel

theorem eta_eq_T_add (m : UncorrelatedBlockPhaseModel) {M : ℝ} (hM : 0 < M) :
    eta m M hM = ((1 : Circle2L2 →L[ℂ] Circle2L2) - fejerOp M hM) (v1L2 m) +
      adjointT m M hM (eta m M hM) := by
  calc
    eta m M hM = adjointT m M hM (psiEx m M hM) := eta_eq_adjointT_psiEx m hM
    _ = adjointT m M hM (constOneL2 + eta m M hM) := by rw [psiEx_eq_one_add_eta m hM]
    _ = adjointT m M hM constOneL2 + adjointT m M hM (eta m M hM) := map_add _ _ _
    _ = _ := rfl

theorem adjointLStar_eta (m : UncorrelatedBlockPhaseModel) {M : ℝ} (hM : 0 < M) :
    adjointLStar m M hM (eta m M hM) =
      ((1 : Circle2L2 →L[ℂ] Circle2L2) - fejerOp M hM) (v1L2 m) := by
  unfold adjointLStar; simp only [sub_apply, one_apply_eq_self]
  exact sub_eq_of_eq_add (eta_eq_T_add m hM)

theorem eta_eq_neumannInv (m : UncorrelatedBlockPhaseModel) {M : ℝ} (hM : 0 < M) :
    eta m M hM = neumannInv (adjointT m M hM)
      (((1 : Circle2L2 →L[ℂ] Circle2L2) - fejerOp M hM) (v1L2 m)) := by
  rw [← adjointLStar_eta m hM]
  simpa only [comp_apply, one_apply_eq_self] using
    (congr_arg (fun L : Circle2L2 →L[ℂ] Circle2L2 => L (eta m M hM))
      (neumannInv_comp_adjointLStar m hM)).symm

theorem fourierEquiv2_eta_zero (m : UncorrelatedBlockPhaseModel) {M : ℝ} (hM : 0 < M) :
    fourierEquiv2 (eta m M hM) 0 = 0 := by
  rw [eta_eq_adjointT_psiEx m hM]
  change fourierEquiv2 (((1 : Circle2L2 →L[ℂ] Circle2L2) - fejerOp M hM)
    (mulV1Op m (psiEx m M hM))) 0 = 0
  rw [fourierEquiv2_one_sub_fejerOp]; simp [fejerWeight]

theorem eta_mem_evenSubspace (m : UncorrelatedBlockPhaseModel) {M : ℝ} (hM : 0 < M) :
    eta m M hM ∈ EvenSubspace :=
  EvenSubspace.sub_mem (psiEx_mem_evenSubspace m hM) constOneL2_mem_evenSubspace

theorem eta_isRealL2 (m : UncorrelatedBlockPhaseModel) {M : ℝ} (hM : 0 < M) :
    IsRealL2 (eta m M hM) := fun k => by
  unfold eta; simp only [map_sub, lp.coeFn_sub, Pi.sub_apply]
  rw [psiEx_isRealL2 m hM k, constOneL2_isRealL2 k]

/-! ## 2. Exact `H¹` Regularity via Differentiating the Neumann Series -/

private lemma pow_adjointT_inH1 (m : UncorrelatedBlockPhaseModel) {M : ℝ} (hM : 0 < M) :
    ∀ n : ℕ, InH1 (((adjointT m M hM) ^ n) constOneL2)
  | 0 => by simpa using InH1.constOneL2
  | n + 1 => by
      rw [pow_succ']
      change InH1 (((1 : Circle2L2 →L[ℂ] Circle2L2) - fejerOp M hM)
        (mulV1Op m (((adjointT m M hM) ^ n) constOneL2)))
      exact (pow_adjointT_inH1 m hM n |>.apply_mulV1Op m).apply_one_sub_fejerOp hM

private lemma clm_norm_pow_le {A : Circle2L2 →L[ℂ] Circle2L2} {r : ℝ} (hA : ‖A‖ ≤ r) :
    ∀ n : ℕ, ‖A ^ n‖ ≤ r ^ n
  | 0 => by
      have h1 : (A ^ 0 : Circle2L2 →L[ℂ] Circle2L2) = ContinuousLinearMap.id ℂ Circle2L2 := rfl
      rw [h1, pow_zero]
      exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by simp
  | n + 1 => by
      rw [pow_succ', pow_succ']
      calc ‖A * A ^ n‖ ≤ ‖A‖ * ‖A ^ n‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ r * r ^ n := mul_le_mul hA (clm_norm_pow_le hA n) (norm_nonneg _)
              (le_trans (norm_nonneg A) hA)

private lemma norm_pow_adjointT_constOneL2_le (m : UncorrelatedBlockPhaseModel) {M : ℝ} (hM : 0 < M)
    (n : ℕ) : ‖((adjointT m M hM) ^ n) constOneL2‖ ≤ m.v_max ^ n := by
  calc
    ‖((adjointT m M hM) ^ n) constOneL2‖
        ≤ ‖(adjointT m M hM) ^ n‖ * ‖constOneL2‖ := le_opNorm _ _
    _ = ‖(adjointT m M hM) ^ n‖ := by rw [norm_constOneL2, mul_one]
    _ ≤ m.v_max ^ n := clm_norm_pow_le (norm_adjointT_le_vmax m hM) n

private lemma norm_weakDeriv_pow_adjointT_le (m : UncorrelatedBlockPhaseModel) {M : ℝ} (hM : 0 < M) :
    ∀ n : ℕ, ‖weakDeriv (((adjointT m M hM) ^ n) constOneL2) (pow_adjointT_inH1 m hM n)‖ ≤
      (n : ℝ) * (Real.pi ^ 2 / 2) * m.v_max ^ n
  | 0 => by
      have h0 : weakDeriv (((adjointT m M hM) ^ 0) constOneL2) (pow_adjointT_inH1 m hM 0) = 0 := by
        apply weakDeriv_eq_of_fourier
        intro k
        have h1 : (((adjointT m M hM) ^ 0) constOneL2) = constOneL2 := by simp
        rw [h1, ← fourierEquiv2_weakDeriv InH1.constOneL2, weakDeriv_constOneL2]
      rw [h0, norm_zero]; simp
  | n + 1 => by
      have hT : (((adjointT m M hM) ^ (n + 1)) constOneL2) =
          ((1 : Circle2L2 →L[ℂ] Circle2L2) - fejerOp M hM)
            (mulV1Op m (((adjointT m M hM) ^ n) constOneL2)) := by
        rw [pow_succ']; rfl
      have hn := pow_adjointT_inH1 m hM n
      have hD : weakDeriv (((adjointT m M hM) ^ (n + 1)) constOneL2) (pow_adjointT_inH1 m hM (n + 1)) =
          ((1 : Circle2L2 →L[ℂ] Circle2L2) - fejerOp M hM)
            (mulV1DerivOp m (((adjointT m M hM) ^ n) constOneL2) +
              mulV1Op m (weakDeriv (((adjointT m M hM) ^ n) constOneL2) hn)) := by
        apply weakDeriv_eq_of_fourier
        intro k
        rw [hT, ← fourierEquiv2_weakDeriv ((hn.apply_mulV1Op m).apply_one_sub_fejerOp hM),
          weakDeriv_one_sub_fejerOp_comm (hn.apply_mulV1Op m) hM, weakDeriv_mulV1Op m hn]
      rw [hD]
      have h1 : ‖((1 : Circle2L2 →L[ℂ] Circle2L2) - fejerOp M hM)
            (mulV1DerivOp m (((adjointT m M hM) ^ n) constOneL2) +
              mulV1Op m (weakDeriv (((adjointT m M hM) ^ n) constOneL2) hn))‖ ≤
          ‖mulV1DerivOp m (((adjointT m M hM) ^ n) constOneL2) +
            mulV1Op m (weakDeriv (((adjointT m M hM) ^ n) constOneL2) hn)‖ := by
        calc
          _ ≤ ‖(1 : Circle2L2 →L[ℂ] Circle2L2) - fejerOp M hM‖ * _ := le_opNorm _ _
          _ ≤ 1 * _ := mul_le_mul_of_nonneg_right (norm_one_sub_fejerOp_le_one hM) (norm_nonneg _)
          _ = _ := one_mul _
      have h2 : ‖mulV1DerivOp m (((adjointT m M hM) ^ n) constOneL2)‖ ≤
          (Real.pi ^ 2 / 2) * m.v_max ^ (n + 1) := by
        calc
          _ ≤ ‖mulV1DerivOp m‖ * ‖((adjointT m M hM) ^ n) constOneL2‖ := le_opNorm _ _
          _ ≤ ((Real.pi ^ 2 / 2) * m.v1) * m.v_max ^ n :=
                mul_le_mul (norm_mulV1DerivOp_le m) (norm_pow_adjointT_constOneL2_le m hM n)
                  (norm_nonneg _) (by positivity [m.v1_pos])
          _ ≤ ((Real.pi ^ 2 / 2) * m.v_max) * m.v_max ^ n :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left m.v1_le_vmax (by positivity))
                  (pow_nonneg (v_max_nonneg m) n)
          _ = (Real.pi ^ 2 / 2) * m.v_max ^ (n + 1) := by rw [pow_succ']; ring
      have h3 : ‖mulV1Op m (weakDeriv (((adjointT m M hM) ^ n) constOneL2) hn)‖ ≤
          (n : ℝ) * (Real.pi ^ 2 / 2) * m.v_max ^ (n + 1) := by
        calc
          _ ≤ ‖mulV1Op m‖ * ‖weakDeriv (((adjointT m M hM) ^ n) constOneL2) hn‖ := le_opNorm _ _
          _ ≤ m.v_max * ((n : ℝ) * (Real.pi ^ 2 / 2) * m.v_max ^ n) :=
                mul_le_mul (norm_mulV1Op_le_vmax m) (norm_weakDeriv_pow_adjointT_le m hM n)
                  (norm_nonneg _) (v_max_nonneg m)
          _ = (n : ℝ) * (Real.pi ^ 2 / 2) * m.v_max ^ (n + 1) := by rw [pow_succ']; ring
      have htri := norm_add_le (mulV1DerivOp m (((adjointT m M hM) ^ n) constOneL2))
        (mulV1Op m (weakDeriv (((adjointT m M hM) ^ n) constOneL2) hn))
      have hcast : ((n + 1 : ℕ) : ℝ) * (Real.pi ^ 2 / 2) * m.v_max ^ (n + 1) =
          (Real.pi ^ 2 / 2) * m.v_max ^ (n + 1) + (n : ℝ) * (Real.pi ^ 2 / 2) * m.v_max ^ (n + 1) := by
        push_cast; ring
      linarith

/-- Exact `H¹` regularity of `ψ_ex = (L*)⁻¹ 1` for every `M > 0`. -/
theorem psiEx_inH1 (m : UncorrelatedBlockPhaseModel) {M : ℝ} (hM : 0 < M) :
    InH1 (psiEx m M hM) := by
  have hsum_norm : Summable (fun n : ℕ =>
      ‖weakDeriv (((adjointT m M hM) ^ n) constOneL2) (pow_adjointT_inH1 m hM n)‖) := by
    have hmul : Summable (fun n : ℕ => ((n : ℝ) ^ 1 * m.v_max ^ n) * (Real.pi ^ 2 / 2)) :=
      (summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1
        (by rw [Real.norm_of_nonneg (v_max_nonneg m)]; exact m.hv_max_lt_one)).mul_right _
    refine hmul.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
    have h := norm_weakDeriv_pow_adjointT_le m hM n
    simpa [pow_one, mul_assoc, mul_comm, mul_left_comm] using h
  have hsum_D : Summable (fun n : ℕ =>
      weakDeriv (((adjointT m M hM) ^ n) constOneL2) (pow_adjointT_inH1 m hM n)) :=
    hsum_norm.of_norm
  refine ⟨∑' n : ℕ, weakDeriv (((adjointT m M hM) ^ n) constOneL2) (pow_adjointT_inH1 m hM n), ?_⟩
  intro k
  let ev : Circle2L2 →L[ℂ] ℂ :=
    (lp.evalCLM ℂ (fun _ : ℤ => ℂ) 2 k).comp fourierEquiv2.toLinearIsometry.toContinuousLinearMap
  have hev_apply : ∀ f : Circle2L2, ev f = fourierEquiv2 f k := fun _ => rfl
  have hLHS : fourierEquiv2 (∑' n : ℕ,
      weakDeriv (((adjointT m M hM) ^ n) constOneL2) (pow_adjointT_inH1 m hM n)) k =
      ∑' n : ℕ, fourierEquiv2
        (weakDeriv (((adjointT m M hM) ^ n) constOneL2) (pow_adjointT_inH1 m hM n)) k := by
    rw [← hev_apply, ev.map_tsum hsum_D]; rfl
  have hsum_T : Summable (fun n : ℕ => (adjointT m M hM) ^ n) :=
    ((summable_geometric_of_lt_one (norm_nonneg _) (norm_adjointT_lt_one m hM)).of_nonneg_of_le
      (fun _ => norm_nonneg _) (fun n => clm_norm_pow_le le_rfl n)).of_norm
  have hsum_T1 : Summable (fun n : ℕ => ((adjointT m M hM) ^ n) constOneL2) :=
    (ContinuousLinearMap.apply ℂ Circle2L2 constOneL2).summable hsum_T
  have hpsi_tsum : psiEx m M hM = ∑' n : ℕ, ((adjointT m M hM) ^ n) constOneL2 := by
    unfold psiEx neumannInv
    exact (ContinuousLinearMap.apply ℂ Circle2L2 constOneL2).map_tsum hsum_T
  have hRHS : fourierEquiv2 (psiEx m M hM) k =
      ∑' n : ℕ, fourierEquiv2 (((adjointT m M hM) ^ n) constOneL2) k := by
    rw [hpsi_tsum, ← hev_apply, ev.map_tsum hsum_T1]; rfl
  rw [hLHS, hRHS, ← tsum_mul_left]
  congr 1; ext n
  exact fourierEquiv2_weakDeriv (pow_adjointT_inH1 m hM n) k

theorem eta_inH1 (m : UncorrelatedBlockPhaseModel) {M : ℝ} (hM : 0 < M) : InH1 (eta m M hM) :=
  (psiEx_inH1 m hM).sub InH1.constOneL2
theorem weakDeriv_psiEx_eq_weakDeriv_eta (m : UncorrelatedBlockPhaseModel) {M : ℝ} (hM : 0 < M) :
    weakDeriv (psiEx m M hM) (psiEx_inH1 m hM) = weakDeriv (eta m M hM) (eta_inH1 m hM) := by
  unfold eta; rw [weakDeriv_sub (psiEx_inH1 m hM) InH1.constOneL2, weakDeriv_constOneL2, sub_zero]

/-! ## 3. Elementary Tail Sums & Quantitative `L²`/`H¹` Bounds for `η` -/

/-- Telescoping bound `∑_{n=0}^∞ 1 / (n + N + 1)² ≤ 1 / N` for every `N ≥ 1`. -/
lemma tsum_inv_sq_succ_shift_le {N : ℕ} (hN : 0 < N) :
    ∑' n : ℕ, (1 : ℝ) / ((n + N + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (N : ℝ) := by
  have htele : HasSum (fun n : ℕ => (1 : ℝ) / ((n + N : ℕ) : ℝ) - 1 / ((n + N + 1 : ℕ) : ℝ))
      (1 / (N : ℝ)) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun n => sub_nonneg.mpr
      (one_div_le_one_div_of_le (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast (by omega : n + N ≤ n + N + 1))))]
    have hsum : ∀ K : ℕ, ∑ n ∈ Finset.range K,
        ((1 : ℝ) / ((n + N : ℕ) : ℝ) - 1 / ((n + N + 1 : ℕ) : ℝ)) =
        1 / (N : ℝ) - 1 / ((K + N : ℕ) : ℝ) := fun K => by
      induction K with
      | zero => simp
      | succ K ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
    simp_rw [hsum]
    have htend : Tendsto (fun K : ℕ => (1 : ℝ) / ((K + N : ℕ) : ℝ)) atTop (𝓝 0) :=
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat (N - 1))).congr
        fun K => by
          simp only [Function.comp_apply, Nat.cast_add]; congr 1
          have : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by rw [Nat.cast_sub hN, Nat.cast_one]; ring
          linarith
    simpa [sub_zero] using tendsto_const_nhds.sub htend
  have hle : ∀ n : ℕ, (1 : ℝ) / ((n + N + 1 : ℕ) : ℝ) ^ 2 ≤
      1 / ((n + N : ℕ) : ℝ) - 1 / ((n + N + 1 : ℕ) : ℝ) := fun n => by
    have h1 : (0 : ℝ) < ((n + N : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have h2 : (0 : ℝ) < ((n + N + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hdiff : 1 / ((n + N : ℕ) : ℝ) - 1 / ((n + N + 1 : ℕ) : ℝ) =
        1 / (((n + N : ℕ) : ℝ) * ((n + N + 1 : ℕ) : ℝ)) := by
      have hstep : ((n + N + 1 : ℕ) : ℝ) - ((n + N : ℕ) : ℝ) = 1 := by push_cast; ring
      field_simp [h1.ne', h2.ne']; linarith
    rw [hdiff]
    exact one_div_le_one_div_of_le (by positivity) (by
      have : ((n + N : ℕ) : ℝ) ≤ ((n + N + 1 : ℕ) : ℝ) := by push_cast; linarith
      nlinarith)
  exact le_trans ((htele.summable.of_nonneg_of_le (fun _ => by positivity) hle).tsum_le_tsum hle htele.summable)
    htele.tsum_eq.le

lemma summable_inv_sq_nat_succ :
    Summable (fun n : ℕ => (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2) :=
  ((summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2))).congr
    fun n => by simp [one_div]

/-- Elementary bound `∑_{n=0}^∞ 1 / (n + 1)² ≤ 2`. -/
lemma tsum_inv_sq_nat_succ_le_two :
    ∑' n : ℕ, (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2 ≤ 2 := by
  have htail := tsum_inv_sq_succ_shift_le (N := 1) Nat.one_pos
  rw [summable_inv_sq_nat_succ.tsum_eq_zero_add]
  have h0 : (1 : ℝ) / ((0 + 1 : ℕ) : ℝ) ^ 2 = 1 := by norm_num
  have h1 : ∑' n : ℕ, (1 : ℝ) / ((n + 1 + 1 : ℕ) : ℝ) ^ 2 ≤ 1 := by simpa using htail
  linarith

/-- Helper: splitting a `ℤ`-tsum of an even nonnegative function into `0` and `2 * ∑_{n ≥ 1}`. -/
private lemma tsum_int_of_even_nonneg {f : ℤ → ℝ} (hf0 : f 0 = 0) (heven : ∀ k, f (-k) = f k)
    (hs : Summable (fun n : ℕ => f ((n + 1 : ℕ) : ℤ))) :
    Summable f ∧ ∑' k : ℤ, f k = 2 * ∑' n : ℕ, f ((n + 1 : ℕ) : ℤ) := by
  have hs_nat : Summable (fun n : ℕ => f (n : ℤ)) := (summable_nat_add_iff 1).mp hs
  have hs_neg_succ : Summable (fun n : ℕ => f (-((n : ℤ) + 1))) :=
    hs.congr fun n => by rw [← heven]; congr 1
  have hs_int : Summable f := by
    rw [summable_int_iff_summable_nat_and_neg]
    refine ⟨hs_nat, (summable_nat_add_iff 1).mp ?_⟩
    exact hs_neg_succ.congr fun n => by congr 1
  refine ⟨hs_int, ?_⟩
  rw [tsum_of_nat_of_neg_add_one hs_nat hs_neg_succ, hs_nat.tsum_eq_zero_add]
  have hneg_eq : ∑' n : ℕ, f (-((n : ℤ) + 1)) = ∑' n : ℕ, f ((n + 1 : ℕ) : ℤ) := by
    congr 1; ext n; rw [heven]; congr 1
  rw [Nat.cast_zero, hf0, zero_add, hneg_eq]; ring

/-- Quantitative `L²` bound: `‖(I - K_{2M}) v₁‖_{L²} ≤ m.v1 / M` for all `M ≥ 1`. -/
theorem norm_one_sub_fejerOp_v1L2_le (m : UncorrelatedBlockPhaseModel) {M : ℝ} (hM : 1 ≤ M) :
    ‖((1 : Circle2L2 →L[ℂ] Circle2L2) - fejerOp M (by linarith)) (v1L2 m)‖ ≤ m.v1 / M := by
  have hM_pos : 0 < M := by linarith
  have hsq : ‖((1 : Circle2L2 →L[ℂ] Circle2L2) - fejerOp M hM_pos) (v1L2 m)‖ ^ 2 ≤ (m.v1 / M) ^ 2 := by
    rw [← norm_fourierEquiv2, lp2_norm_sq_eq_tsum]
    let g : ℤ → ℝ := fun k => if k = 0 then 0 else (m.v1 ^ 2 / (4 * M ^ 2)) * (1 / (k : ℝ) ^ 2)
    have hg_nat : Summable (fun n : ℕ => g ((n + 1 : ℕ) : ℤ)) :=
      (summable_inv_sq_nat_succ.mul_left (m.v1 ^ 2 / (4 * M ^ 2))).congr fun n => by
        have hne : ((n + 1 : ℕ) : ℤ) ≠ 0 := by omega
        simp only [g, hne, ↓reduceIte, Int.cast_natCast]
    have ⟨hg_int, hg_eq⟩ := tsum_int_of_even_nonneg (f := g) (by simp [g]) (fun k => by
      by_cases hk : k = 0
      · subst hk; simp [g]
      · simp [g, hk]) hg_nat
    have hle : ∀ k : ℤ,
        ‖fourierEquiv2 (((1 : Circle2L2 →L[ℂ] Circle2L2) - fejerOp M hM_pos) (v1L2 m)) k‖ ^ 2 ≤ g k := by
      intro k
      rw [fourierEquiv2_one_sub_fejerOp, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (one_sub_fejerWeight_nonneg hM_pos k)]
      by_cases hk : k = 0
      · subst hk; simp [g, fejerWeight]
      · simp only [g, hk, ↓reduceIte]
        have hw : 1 - fejerWeight M k ≤ |(k : ℝ)| / (2 * M) := by
          rw [one_sub_fejerWeight_eq]; exact min_le_right _ _
        have hfc := norm_fourierEquiv2_v1L2_le m hk
        have hprod : (1 - fejerWeight M k) * ‖fourierEquiv2 (v1L2 m) k‖ ≤
            (|(k : ℝ)| / (2 * M)) * (m.v1 / (k : ℝ) ^ 2) :=
          mul_le_mul hw hfc (norm_nonneg _) (by positivity)
        have hsq_p := pow_le_pow_left₀ (mul_nonneg (one_sub_fejerWeight_nonneg hM_pos k) (norm_nonneg _)) hprod 2
        have hk_ne : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
        have hsimp : ((|(k : ℝ)| / (2 * M)) * (m.v1 / (k : ℝ) ^ 2)) ^ 2 =
            (m.v1 ^ 2 / (4 * M ^ 2)) * (1 / (k : ℝ) ^ 2) := by
          rw [mul_pow, div_pow, div_pow, sq_abs]; field_simp [hk_ne, hM_pos.ne']; ring
        rwa [hsimp] at hsq_p
    have hhs := (lp2_hasSum_norm_sq (fourierEquiv2
      (((1 : Circle2L2 →L[ℂ] Circle2L2) - fejerOp M hM_pos) (v1L2 m)))).summable
    calc
      ∑' k : ℤ, ‖fourierEquiv2 (((1 : Circle2L2 →L[ℂ] Circle2L2) - fejerOp M hM_pos) (v1L2 m)) k‖ ^ 2
          ≤ ∑' k : ℤ, g k := hhs.tsum_le_tsum hle hg_int
      _ = 2 * ∑' n : ℕ, (m.v1 ^ 2 / (4 * M ^ 2)) * (1 / ((n + 1 : ℕ) : ℝ) ^ 2) := by
            rw [hg_eq]; refine congr_arg (2 * ·) (tsum_congr fun n => ?_)
            have hne : ((n + 1 : ℕ) : ℤ) ≠ 0 := by omega
            simp only [g, hne, ↓reduceIte, Int.cast_natCast]
      _ = 2 * (m.v1 ^ 2 / (4 * M ^ 2)) * ∑' n : ℕ, (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2 := by
            rw [tsum_mul_left]; ring
      _ ≤ 2 * (m.v1 ^ 2 / (4 * M ^ 2)) * 2 :=
            mul_le_mul_of_nonneg_left tsum_inv_sq_nat_succ_le_two (by positivity)
      _ = (m.v1 / M) ^ 2 := by field_simp [hM_pos.ne']; ring
  nlinarith [norm_nonneg (((1 : Circle2L2 →L[ℂ] Circle2L2) - fejerOp M hM_pos) (v1L2 m)),
    show (0 : ℝ) ≤ m.v1 / M by positivity [m.v1_pos]]

/-- Quantitative `H¹` bound: `‖D((I - K_{2M}) v₁)‖_{L²} ≤ 6 m.v1 / √M` for all `M ≥ 1`. -/
theorem norm_weakDeriv_one_sub_fejerOp_v1L2_le (m : UncorrelatedBlockPhaseModel) {M : ℝ} (hM : 1 ≤ M) :
    ‖weakDeriv (((1 : Circle2L2 →L[ℂ] Circle2L2) - fejerOp M (by linarith)) (v1L2 m))
      ((v1L2_inH1 m).apply_one_sub_fejerOp (by linarith))‖ ≤ 6 * m.v1 / Real.sqrt M := by
  have hM_pos : 0 < M := by linarith
  set N : ℕ := Nat.floor (2 * M)
  have hN2 : 2 ≤ N := Nat.le_floor (by norm_num; linarith)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_le : (N : ℝ) ≤ 2 * M := Nat.floor_le (by linarith)
  have hM_le_N : M ≤ (N : ℝ) := by
    have hlt : 2 * M < (N : ℝ) + 1 := Nat.lt_floor_add_one (2 * M)
    linarith
  rw [weakDeriv_one_sub_fejerOp_comm (v1L2_inH1 m) hM_pos, weakDeriv_v1L2]
  have hsq : ‖((1 : Circle2L2 →L[ℂ] Circle2L2) - fejerOp M hM_pos) (v1DerivL2 m)‖ ^ 2 ≤
      (6 * m.v1 / Real.sqrt M) ^ 2 := by
    rw [← norm_fourierEquiv2, lp2_norm_sq_eq_tsum]
    let g : ℤ → ℝ := fun k =>
      if k = 0 then 0
      else if k.natAbs ≤ N then (Real.pi * m.v1) ^ 2 / (4 * M ^ 2)
      else (Real.pi * m.v1) ^ 2 / (k : ℝ) ^ 2
    have hg_nat_sum : Summable (fun n : ℕ => g ((n + 1 : ℕ) : ℤ)) := by
      have htail : Summable (fun n : ℕ => (Real.pi * m.v1) ^ 2 * (1 / ((n + 1 : ℕ) : ℝ) ^ 2)) :=
        summable_inv_sq_nat_succ.mul_left _
      refine (summable_nat_add_iff N).mp ?_
      have hshift : (fun n : ℕ => g (((n + N) + 1 : ℕ) : ℤ)) =
          fun n : ℕ => (Real.pi * m.v1) ^ 2 * (1 / (((n + N) + 1 : ℕ) : ℝ) ^ 2) := by
        ext n
        have hgt : ¬ ((n + N + 1 : ℕ) : ℤ).natAbs ≤ N := by simp; omega
        have hne : ((n + N + 1 : ℕ) : ℤ) ≠ 0 := by omega
        simp only [g, hne, hgt, ↓reduceIte, Int.cast_natCast]; ring
      rw [hshift]
      exact (summable_nat_add_iff N).mpr htail
    have ⟨hg_int, hg_eq⟩ := tsum_int_of_even_nonneg (f := g) (by simp [g]) (fun k => by
      by_cases hk : k = 0
      · subst hk; simp [g]
      · simp [g, hk, Int.natAbs_neg]) hg_nat_sum
    have hle : ∀ k : ℤ,
        ‖fourierEquiv2 (((1 : Circle2L2 →L[ℂ] Circle2L2) - fejerOp M hM_pos) (v1DerivL2 m)) k‖ ^ 2 ≤ g k := by
      intro k
      rw [fourierEquiv2_one_sub_fejerOp, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (one_sub_fejerWeight_nonneg hM_pos k)]
      by_cases hk : k = 0
      · subst hk; simp [g, fejerWeight]
      · have hfc := norm_fourierEquiv2_v1DerivL2_le m hk
        have hk_ne : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
        by_cases hkn : k.natAbs ≤ N
        · simp only [g, hk, hkn, ↓reduceIte]
          have hw : 1 - fejerWeight M k ≤ |(k : ℝ)| / (2 * M) := by
            rw [one_sub_fejerWeight_eq]; exact min_le_right _ _
          have hprod : (1 - fejerWeight M k) * ‖fourierEquiv2 (v1DerivL2 m) k‖ ≤
              (|(k : ℝ)| / (2 * M)) * (Real.pi * m.v1 / |(k : ℝ)|) :=
            mul_le_mul hw hfc (norm_nonneg _) (by positivity)
          have hsq_p := pow_le_pow_left₀
            (mul_nonneg (one_sub_fejerWeight_nonneg hM_pos k) (norm_nonneg _)) hprod 2
          have hsimp : ((|(k : ℝ)| / (2 * M)) * (Real.pi * m.v1 / |(k : ℝ)|)) ^ 2 =
              (Real.pi * m.v1) ^ 2 / (4 * M ^ 2) := by
            have habs_ne : |(k : ℝ)| ≠ 0 := abs_ne_zero.mpr hk_ne
            field_simp [habs_ne, hM_pos.ne']; ring
          rwa [hsimp] at hsq_p
        · simp only [g, hk, hkn, ↓reduceIte]
          have hprod : (1 - fejerWeight M k) * ‖fourierEquiv2 (v1DerivL2 m) k‖ ≤
              1 * (Real.pi * m.v1 / |(k : ℝ)|) :=
            mul_le_mul (one_sub_fejerWeight_le_one M k) hfc (norm_nonneg _) zero_le_one
          have hsq_p := pow_le_pow_left₀
            (mul_nonneg (one_sub_fejerWeight_nonneg hM_pos k) (norm_nonneg _)) hprod 2
          rw [one_mul, div_pow, sq_abs] at hsq_p
          exact hsq_p
    have hsplit : ∑' n : ℕ, g ((n + 1 : ℕ) : ℤ) ≤ 3 * (Real.pi * m.v1) ^ 2 / (2 * M) := by
      rw [← hg_nat_sum.sum_add_tsum_nat_add N]
      have hhead : ∑ n ∈ Finset.range N, g ((n + 1 : ℕ) : ℤ) =
          (N : ℝ) * ((Real.pi * m.v1) ^ 2 / (4 * M ^ 2)) := by
        have hconst : ∀ n ∈ Finset.range N, g ((n + 1 : ℕ) : ℤ) = (Real.pi * m.v1) ^ 2 / (4 * M ^ 2) := by
          intro n hn
          rw [Finset.mem_range] at hn
          have hne : ((n + 1 : ℕ) : ℤ) ≠ 0 := by omega
          have hleN : ((n + 1 : ℕ) : ℤ).natAbs ≤ N := by simp; omega
          simp only [g, hne, hleN, ↓reduceIte]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hhead_le : (N : ℝ) * ((Real.pi * m.v1) ^ 2 / (4 * M ^ 2)) ≤ (Real.pi * m.v1) ^ 2 / (2 * M) := by
        have h1 := mul_le_mul_of_nonneg_right hN_le (show (0 : ℝ) ≤ (Real.pi * m.v1) ^ 2 / (4 * M ^ 2) by positivity)
        have h2 : (2 * M) * ((Real.pi * m.v1) ^ 2 / (4 * M ^ 2)) = (Real.pi * m.v1) ^ 2 / (2 * M) := by
          field_simp [hM_pos.ne']; ring
        linarith
      have htail_eq : ∑' n : ℕ, g (((n + N) + 1 : ℕ) : ℤ) =
          (Real.pi * m.v1) ^ 2 * ∑' n : ℕ, (1 : ℝ) / ((n + N + 1 : ℕ) : ℝ) ^ 2 := by
        rw [← tsum_mul_left]
        congr 1; ext n
        have hne : ((n + N + 1 : ℕ) : ℤ) ≠ 0 := by omega
        have hgt : ¬ ((n + N + 1 : ℕ) : ℤ).natAbs ≤ N := by simp; omega
        simp only [g, hne, hgt, ↓reduceIte, Int.cast_natCast]; ring
      have htail_le : ∑' n : ℕ, g (((n + N) + 1 : ℕ) : ℤ) ≤ (Real.pi * m.v1) ^ 2 / M := by
        rw [htail_eq]
        have h1 := mul_le_mul_of_nonneg_left (tsum_inv_sq_succ_shift_le (by omega : 0 < N))
          (sq_nonneg (Real.pi * m.v1))
        have h2 : (1 : ℝ) / (N : ℝ) ≤ 1 / M := one_div_le_one_div_of_le hM_pos hM_le_N
        have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg (Real.pi * m.v1))
        linarith [show (Real.pi * m.v1) ^ 2 * (1 / M) = (Real.pi * m.v1) ^ 2 / M by ring]
      linarith [show (Real.pi * m.v1) ^ 2 / (2 * M) + (Real.pi * m.v1) ^ 2 / M =
        3 * (Real.pi * m.v1) ^ 2 / (2 * M) by field_simp [hM_pos.ne']; ring]
    have hhs := (lp2_hasSum_norm_sq (fourierEquiv2
      (((1 : Circle2L2 →L[ℂ] Circle2L2) - fejerOp M hM_pos) (v1DerivL2 m)))).summable
    have hpi : Real.pi ^ 2 < 12 := by
      have h1 := Real.pi_lt_d2; have h2 := Real.pi_pos; nlinarith
    calc
      ∑' k : ℤ, ‖fourierEquiv2 (((1 : Circle2L2 →L[ℂ] Circle2L2) - fejerOp M hM_pos) (v1DerivL2 m)) k‖ ^ 2
          ≤ ∑' k : ℤ, g k := hhs.tsum_le_tsum hle hg_int
      _ = 2 * ∑' n : ℕ, g ((n + 1 : ℕ) : ℤ) := hg_eq
      _ ≤ 2 * (3 * (Real.pi * m.v1) ^ 2 / (2 * M)) := by linarith
      _ = 3 * Real.pi ^ 2 * m.v1 ^ 2 / M := by ring
      _ ≤ 36 * m.v1 ^ 2 / M := by
            apply div_le_div_of_nonneg_right _ hM_pos.le
            nlinarith [sq_nonneg m.v1]
      _ = (6 * m.v1 / Real.sqrt M) ^ 2 := by
            rw [div_pow, Real.sq_sqrt hM_pos.le]; ring
  nlinarith [norm_nonneg (((1 : Circle2L2 →L[ℂ] Circle2L2) - fejerOp M hM_pos) (v1DerivL2 m)),
    show (0 : ℝ) ≤ 6 * m.v1 / Real.sqrt M by positivity [m.v1_pos]]

/-- Quantitative `L²` bound on `η`: `‖η‖_{L²} ≤ m.v1 / ((1 - m.v_max) * M)` for all `M ≥ 1`. -/
theorem norm_eta_le (m : UncorrelatedBlockPhaseModel) {M : ℝ} (hM : 1 ≤ M) :
    ‖eta m M (by linarith)‖ ≤ m.v1 / ((1 - m.v_max) * M) := by
  have hM_pos : 0 < M := by linarith
  have h1mv : 0 < 1 - m.v_max := sub_pos.mpr m.hv_max_lt_one
  rw [eta_eq_neumannInv m hM_pos]
  calc
    ‖neumannInv (adjointT m M hM_pos)
        (((1 : Circle2L2 →L[ℂ] Circle2L2) - fejerOp M hM_pos) (v1L2 m))‖
        ≤ ‖neumannInv (adjointT m M hM_pos)‖ *
            ‖((1 : Circle2L2 →L[ℂ] Circle2L2) - fejerOp M hM_pos) (v1L2 m)‖ := le_opNorm _ _
    _ ≤ (1 - m.v_max)⁻¹ * (m.v1 / M) :=
          mul_le_mul (norm_neumannInv_adjointT_le m hM_pos) (norm_one_sub_fejerOp_v1L2_le m hM)
            (norm_nonneg _) (by positivity)
    _ = m.v1 / ((1 - m.v_max) * M) := by field_simp [h1mv.ne', hM_pos.ne']

/-- Core `H¹` inequality: `(1 - m.v_max) ‖D η‖ ≤ 6 m.v1 / √M + (π² / 2) m.v1² / ((1 - m.v_max) M)`. -/
lemma one_sub_vmax_mul_norm_weakDeriv_eta_le (m : UncorrelatedBlockPhaseModel) {M : ℝ} (hM : 1 ≤ M) :
    (1 - m.v_max) * ‖weakDeriv (eta m M (by linarith)) (eta_inH1 m (by linarith))‖ ≤
      6 * m.v1 / Real.sqrt M + (Real.pi ^ 2 / 2) * m.v1 * (m.v1 / ((1 - m.v_max) * M)) := by
  have hM_pos : 0 < M := by linarith
  have heta := eta_inH1 m hM_pos
  have hD : weakDeriv (eta m M hM_pos) heta =
      weakDeriv (((1 : Circle2L2 →L[ℂ] Circle2L2) - fejerOp M hM_pos) (v1L2 m))
        ((v1L2_inH1 m).apply_one_sub_fejerOp hM_pos) +
      ((1 : Circle2L2 →L[ℂ] Circle2L2) - fejerOp M hM_pos)
        (mulV1DerivOp m (eta m M hM_pos) + mulV1Op m (weakDeriv (eta m M hM_pos) heta)) := by
    apply weakDeriv_eq_of_fourier
    intro k
    have h1 := eta_eq_T_add m hM_pos
    have h2 : InH1 (((1 : Circle2L2 →L[ℂ] Circle2L2) - fejerOp M hM_pos) (v1L2 m)) :=
      (v1L2_inH1 m).apply_one_sub_fejerOp hM_pos
    have h3 : InH1 (adjointT m M hM_pos (eta m M hM_pos)) :=
      (heta.apply_mulV1Op m).apply_one_sub_fejerOp hM_pos
    have hsumD : weakDeriv (((1 : Circle2L2 →L[ℂ] Circle2L2) - fejerOp M hM_pos) (v1L2 m) +
        adjointT m M hM_pos (eta m M hM_pos)) (h2.add h3) =
      weakDeriv (((1 : Circle2L2 →L[ℂ] Circle2L2) - fejerOp M hM_pos) (v1L2 m)) h2 +
      ((1 : Circle2L2 →L[ℂ] Circle2L2) - fejerOp M hM_pos)
        (mulV1DerivOp m (eta m M hM_pos) + mulV1Op m (weakDeriv (eta m M hM_pos) heta)) := by
      rw [weakDeriv_add h2 h3]
      congr 1
      exact (weakDeriv_one_sub_fejerOp_comm (heta.apply_mulV1Op m) hM_pos).trans
        (by rw [weakDeriv_mulV1Op m heta])
    rw [← hsumD, fourierEquiv2_weakDeriv (h2.add h3), ← h1]
  have htri : ‖weakDeriv (eta m M hM_pos) heta‖ ≤
      ‖weakDeriv (((1 : Circle2L2 →L[ℂ] Circle2L2) - fejerOp M hM_pos) (v1L2 m))
        ((v1L2_inH1 m).apply_one_sub_fejerOp hM_pos)‖ +
      ‖mulV1DerivOp m (eta m M hM_pos)‖ + ‖mulV1Op m (weakDeriv (eta m M hM_pos) heta)‖ := by
    have hnorm := congr_arg norm hD
    have hA := norm_add_le
      (weakDeriv (((1 : Circle2L2 →L[ℂ] Circle2L2) - fejerOp M hM_pos) (v1L2 m))
        ((v1L2_inH1 m).apply_one_sub_fejerOp hM_pos))
      (((1 : Circle2L2 →L[ℂ] Circle2L2) - fejerOp M hM_pos)
        (mulV1DerivOp m (eta m M hM_pos) + mulV1Op m (weakDeriv (eta m M hM_pos) heta)))
    have hB : ‖((1 : Circle2L2 →L[ℂ] Circle2L2) - fejerOp M hM_pos)
          (mulV1DerivOp m (eta m M hM_pos) + mulV1Op m (weakDeriv (eta m M hM_pos) heta))‖ ≤
        ‖mulV1DerivOp m (eta m M hM_pos)‖ + ‖mulV1Op m (weakDeriv (eta m M hM_pos) heta)‖ :=
      le_trans (le_opNorm _ _) (le_trans (mul_le_mul_of_nonneg_right (norm_one_sub_fejerOp_le_one hM_pos) (norm_nonneg _))
        (by rw [one_mul]; exact norm_add_le _ _))
    linarith
  have hterm1 := norm_weakDeriv_one_sub_fejerOp_v1L2_le m hM
  have hterm2 : ‖mulV1DerivOp m (eta m M hM_pos)‖ ≤
      (Real.pi ^ 2 / 2) * m.v1 * (m.v1 / ((1 - m.v_max) * M)) :=
    le_trans (le_opNorm _ _) (mul_le_mul (norm_mulV1DerivOp_le m) (norm_eta_le m hM)
      (norm_nonneg _) (by positivity [m.v1_pos]))
  have hterm3 : ‖mulV1Op m (weakDeriv (eta m M hM_pos) heta)‖ ≤
      m.v_max * ‖weakDeriv (eta m M hM_pos) heta‖ :=
    le_trans (le_opNorm _ _) (mul_le_mul_of_nonneg_right (norm_mulV1Op_le_vmax m) (norm_nonneg _))
  linarith

/-- Quantitative `H¹` bound valid for ALL `M ≥ 1`: `‖D η‖_{L²} ≤ 11 m.v1 / ((1 - m.v_max)² √M)`. -/
theorem norm_weakDeriv_eta_le_allM (m : UncorrelatedBlockPhaseModel) {M : ℝ} (hM : 1 ≤ M) :
    ‖weakDeriv (eta m M (by linarith)) (eta_inH1 m (by linarith))‖ ≤
      11 * m.v1 / ((1 - m.v_max) ^ 2 * Real.sqrt M) := by
  have hM_pos : 0 < M := by linarith
  have h1mv : 0 < 1 - m.v_max := sub_pos.mpr m.hv_max_lt_one
  have hsqrt_pos : 0 < Real.sqrt M := Real.sqrt_pos.mpr hM_pos
  have hsqrt_le : Real.sqrt M ≤ M := by
    have h1 : 1 ≤ Real.sqrt M := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hM
    nlinarith [Real.sq_sqrt hM_pos.le]
  have hcore := one_sub_vmax_mul_norm_weakDeriv_eta_le m hM
  have hpi2 : Real.pi ^ 2 / 2 < 5 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  have hv1_lt1 : m.v1 < 1 := lt_of_le_of_lt m.v1_le_vmax m.hv_max_lt_one
  have h2 : (Real.pi ^ 2 / 2) * m.v1 * (m.v1 / ((1 - m.v_max) * M)) ≤
      5 * m.v1 / ((1 - m.v_max) * Real.sqrt M) := by
    have hA : (Real.pi ^ 2 / 2) * m.v1 ≤ 5 := by nlinarith [m.v1_pos]
    have hB : m.v1 / ((1 - m.v_max) * M) ≤ m.v1 / ((1 - m.v_max) * Real.sqrt M) :=
      div_le_div_of_nonneg_left m.v1_pos.le (by positivity) (mul_le_mul_of_nonneg_left hsqrt_le h1mv.le)
    calc _ ≤ 5 * (m.v1 / ((1 - m.v_max) * Real.sqrt M)) := mul_le_mul hA hB (by positivity [m.v1_pos]) (by norm_num)
      _ = _ := by ring
  have h1 : 6 * m.v1 / Real.sqrt M ≤ 6 * m.v1 / ((1 - m.v_max) * Real.sqrt M) :=
    div_le_div_of_nonneg_left (by positivity [m.v1_pos]) (by positivity) (by nlinarith [v_max_nonneg m])
  have hsum : (1 - m.v_max) * ‖weakDeriv (eta m M hM_pos) (eta_inH1 m hM_pos)‖ ≤
      11 * m.v1 / ((1 - m.v_max) * Real.sqrt M) := by
    linarith [show 6 * m.v1 / ((1 - m.v_max) * Real.sqrt M) + 5 * m.v1 / ((1 - m.v_max) * Real.sqrt M) =
      11 * m.v1 / ((1 - m.v_max) * Real.sqrt M) by ring]
  rw [le_div_iff₀ (by positivity)]
  have hmul := mul_le_mul_of_nonneg_right hsum (by positivity : 0 ≤ (1 - m.v_max) * Real.sqrt M)
  rw [div_mul_cancel₀ _ (by positivity)] at hmul
  nlinarith

/-- Sharp `H¹` bound for `M ≥ (1 - m.v_max)⁻²`: `‖D η‖_{L²} ≤ 11 m.v1 / ((1 - m.v_max) √M)`. -/
theorem norm_weakDeriv_eta_le_largeM (m : UncorrelatedBlockPhaseModel) {M : ℝ} (hM : 1 ≤ M)
    (hM_lg : (1 - m.v_max)⁻¹ ^ 2 ≤ M) :
    ‖weakDeriv (eta m M (by linarith)) (eta_inH1 m (by linarith))‖ ≤
      11 * m.v1 / ((1 - m.v_max) * Real.sqrt M) := by
  have hM_pos : 0 < M := by linarith
  have h1mv : 0 < 1 - m.v_max := sub_pos.mpr m.hv_max_lt_one
  have hsqrt_pos : 0 < Real.sqrt M := Real.sqrt_pos.mpr hM_pos
  have h1_le_prod : 1 ≤ (1 - m.v_max) * Real.sqrt M := by
    have hsq : (1 - m.v_max)⁻¹ ≤ Real.sqrt M := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ (1 - m.v_max)⁻¹)]; exact Real.sqrt_le_sqrt hM_lg
    simpa [mul_inv_cancel₀ h1mv.ne'] using mul_le_mul_of_nonneg_left hsq h1mv.le
  have hcore := one_sub_vmax_mul_norm_weakDeriv_eta_le m hM
  have hpi2 : Real.pi ^ 2 / 2 < 5 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  have hv1_lt1 : m.v1 < 1 := lt_of_le_of_lt m.v1_le_vmax m.hv_max_lt_one
  have h2 : (Real.pi ^ 2 / 2) * m.v1 * (m.v1 / ((1 - m.v_max) * M)) ≤ 5 * m.v1 / Real.sqrt M := by
    have hden : Real.sqrt M ≤ (1 - m.v_max) * M := by
      have := mul_le_mul_of_nonneg_right h1_le_prod hsqrt_pos.le
      rwa [one_mul, mul_assoc, Real.mul_self_sqrt hM_pos.le] at this
    calc _ ≤ 5 * (m.v1 / Real.sqrt M) :=
            mul_le_mul (by nlinarith [m.v1_pos]) (div_le_div_of_nonneg_left m.v1_pos.le hsqrt_pos hden)
              (by positivity [m.v1_pos]) (by norm_num)
      _ = _ := by ring
  have hsum : (1 - m.v_max) * ‖weakDeriv (eta m M hM_pos) (eta_inH1 m hM_pos)‖ ≤
      11 * m.v1 / Real.sqrt M := by
    linarith [show 6 * m.v1 / Real.sqrt M + 5 * m.v1 / Real.sqrt M = 11 * m.v1 / Real.sqrt M by ring]
  rw [le_div_iff₀ (by positivity)]
  have hmul := mul_le_mul_of_nonneg_right hsum hsqrt_pos.le
  rw [div_mul_cancel₀ _ hsqrt_pos.ne'] at hmul; linarith

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: for any `UncorrelatedBlockPhaseModel` at `M = 4`, `η ∈ H¹`, `η̂(0) = 0`,
and `‖η‖_{L²} ≤ m.v1 / (4 * (1 - m.v_max))`. -/
example (m : UncorrelatedBlockPhaseModel) :
    InH1 (eta m 4 (by norm_num)) ∧
    fourierEquiv2 (eta m 4 (by norm_num)) 0 = 0 ∧
    ‖eta m 4 (by norm_num)‖ ≤ m.v1 / ((1 - m.v_max) * 4) :=
  ⟨eta_inH1 m (by norm_num), fourierEquiv2_eta_zero m (by norm_num),
   norm_eta_le m (by norm_num)⟩

end HardGapBarrier1.AdjointConservation
