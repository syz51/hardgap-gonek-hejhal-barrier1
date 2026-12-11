/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
/-
Foundations of `Lib-Op` (`standalone formalization`, Milestone M2):
Trace Functional `opTrace`, Orthonormal-Basis Independence, Positivity,
Trace Duality, Cyclicity & Self-Adjoint / Normal Spectral Trace (Lidskii).

For trace-class operators on complex Hilbert spaces:
1. Defines the basis-free trace functional
   `opTrace T := ∑'_n s_n(T) ⟪u_n(T), v_n(T)⟫_ℂ` on `H →L[ℂ] H`.
2. Proves **orthonormal-basis independence**: `opTrace T = ∑'_i ⟪b i, T (b i)⟫_ℂ` for every
   `b : HilbertBasis ι ℂ H` (and every finite `OrthonormalBasis ι ℂ H`).
3. Proves linearity, adjoint conjugation, rank-one trace `opTrace (rankOne ℂ v u) = ⟪u, v⟫_ℂ`,
   and the HS bridge `opTrace (A ∘L B) = hsInner (A†) B`.
4. Proves **positivity** (`opTrace T = (∑'_n s_n(T) : ℂ)` for `T.IsPositive`,
   `opTrace |T| = (traceNorm T : ℂ)`), **trace duality** (`‖opTrace (A ∘L T)‖ ≤ ‖A‖ * traceNorm T`,
   sharply attained by `A = U†`), and **cyclicity** `opTrace (A ∘L B) = opTrace (B ∘L A)` for both
   `S_2 · S_2` and `B(H) · S_1`.
5. Proves the **spectral-trace (Lidskii) formula** for self-adjoint (`opTrace T = ∑'_n λ_n(T)`)
   and diagonalizable (compact normal) trace-class operators.
-/
import Foundations.LibOp.CompactPowers

set_option autoImplicit false

namespace Foundations.LibOp

open ContinuousLinearMap InnerProductSpace Filter Topology
open scoped InnerProduct

section TraceFunctionalCore

variable {H₁ H₂ H : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The basis-free **Trace Functional** `Tr(T) := ∑'_n s_n(T) ⟪u_n(T), v_n(T)⟫_ℂ` on `H →L[ℂ] H`. -/
noncomputable def opTrace (T : H →L[ℂ] H) : ℂ :=
  ∑' n : ℕ, (singularValue T n : ℂ) * ⟪schmidtRightVec T n, schmidtLeftVec T n⟫_ℂ

/-- **Trace Norm Bound (`‖Tr(T)‖ ≤ ‖T‖_1`) directly from the definition of `opTrace`.** -/
theorem norm_opTrace_le_traceNorm {T : H →L[ℂ] H} (hT : IsTraceClass T) :
    ‖opTrace T‖ ≤ traceNorm T := by
  have hsum1 : Summable (singularValue T) := by simpa only [Real.rpow_one] using hT.2
  have hterm : ∀ n, ‖(singularValue T n : ℂ) * ⟪schmidtRightVec T n, schmidtLeftVec T n⟫_ℂ‖ ≤
      singularValue T n := fun n => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (singularValue_nonneg T n)]
    have hcs : ‖⟪schmidtRightVec T n, schmidtLeftVec T n⟫_ℂ‖ ≤ 1 := by
      by_cases hs : singularValue T n = 0
      · rw [(schmidtRightVec_eq_zero_iff hT.1 n).mpr hs, inner_zero_left, norm_zero]; norm_num
      · exact (norm_inner_le_norm _ _).trans
          (by rw [norm_schmidtRightVec_of_ne_zero hT.1 hs, norm_schmidtLeftVec_of_ne_zero hT.1 hs, mul_one])
    exact (mul_le_mul_of_nonneg_left hcs (singularValue_nonneg T n)).trans_eq (mul_one _)
  have hnorm_sum : Summable (fun n : ℕ =>
      ‖(singularValue T n : ℂ) * ⟪schmidtRightVec T n, schmidtLeftVec T n⟫_ℂ‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hsum1
  calc ‖opTrace T‖
      ≤ ∑' n : ℕ, ‖(singularValue T n : ℂ) * ⟪schmidtRightVec T n, schmidtLeftVec T n⟫_ℂ‖ :=
        norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' n : ℕ, singularValue T n := hnorm_sum.tsum_le_tsum hterm hsum1
    _ = traceNorm T := (traceNorm_eq_tsum_singularValue T).symm

private lemma summable_prod_swap {α β : Type*} {f : α → β → ℝ}
    (hf : Summable (fun p : α × β => f p.1 p.2)) :
    Summable (fun p : β × α => f p.2 p.1) :=
  hf.comp_injective Prod.swap_injective

/-- **Orthonormal-Basis Independence of `opTrace`:**
For EVERY `b : HilbertBasis ι ℂ H` and every trace-class `T : H →L[ℂ] H`,
`i ↦ ⟪b i, T (b i)⟫_ℂ` is absolutely summable and `opTrace T = ∑' i, ⟪b i, T (b i)⟫_ℂ`. -/
theorem summable_and_opTrace_eq_tsum_basis {ι : Type*} (b : HilbertBasis ι ℂ H)
    {T : H →L[ℂ] H} (hT : IsTraceClass T) :
    Summable (fun i : ι => ‖⟪b i, T (b i)⟫_ℂ‖) ∧ opTrace T = ∑' i : ι, ⟪b i, T (b i)⟫_ℂ := by
  have hsum1 : Summable (singularValue T) := by simpa only [Real.rpow_one] using hT.2
  have hterm_le : ∀ (n : ℕ) (i : ι),
      ‖(singularValue T n : ℂ) * (⟪schmidtRightVec T n, b i⟫_ℂ * ⟪b i, schmidtLeftVec T n⟫_ℂ)‖ ≤
        singularValue T n / 2 *
          (‖⟪b i, schmidtRightVec T n⟫_ℂ‖ ^ 2 + ‖⟪b i, schmidtLeftVec T n⟫_ℂ‖ ^ 2) := fun n i => by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (singularValue_nonneg T n)]
    have hconj : ‖⟪schmidtRightVec T n, b i⟫_ℂ‖ = ‖⟪b i, schmidtRightVec T n⟫_ℂ‖ := by
      rw [← inner_conj_symm, RCLike.norm_conj]
    rw [hconj]
    have hsq : 0 ≤ (‖⟪b i, schmidtRightVec T n⟫_ℂ‖ - ‖⟪b i, schmidtLeftVec T n⟫_ℂ‖) ^ 2 := sq_nonneg _
    nlinarith [singularValue_nonneg T n]
  have hprod_norm : Summable (fun p : ℕ × ι =>
      ‖(singularValue T p.1 : ℂ) * (⟪schmidtRightVec T p.1, b p.2⟫_ℂ * ⟪b p.2, schmidtLeftVec T p.1⟫_ℂ)‖) := by
    refine (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr ⟨fun n => ?_, ?_⟩
    · have hu := (hilbertBasis_hasSum_norm_sq_inner b (schmidtRightVec T n)).summable
      have hv := (hilbertBasis_hasSum_norm_sq_inner b (schmidtLeftVec T n)).summable
      exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (hterm_le n)
        ((hu.add hv).mul_left (singularValue T n / 2))
    · refine Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => norm_nonneg _) (fun n => ?_) hsum1
      have hu := hilbertBasis_hasSum_norm_sq_inner b (schmidtRightVec T n)
      have hv := hilbertBasis_hasSum_norm_sq_inner b (schmidtLeftVec T n)
      have hterm_sum : Summable (fun i : ι =>
          ‖(singularValue T n : ℂ) * (⟪schmidtRightVec T n, b i⟫_ℂ * ⟪b i, schmidtLeftVec T n⟫_ℂ)‖) :=
        Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (hterm_le n)
          ((hu.summable.add hv.summable).mul_left (singularValue T n / 2))
      have hbound : ∑' i : ι, ‖(singularValue T n : ℂ) *
          (⟪schmidtRightVec T n, b i⟫_ℂ * ⟪b i, schmidtLeftVec T n⟫_ℂ)‖ ≤
          singularValue T n / 2 * (‖schmidtRightVec T n‖ ^ 2 + ‖schmidtLeftVec T n‖ ^ 2) := by
        rw [← hu.tsum_eq, ← hv.tsum_eq, ← hu.summable.tsum_add hv.summable, ← tsum_mul_left]
        exact hterm_sum.tsum_le_tsum (hterm_le n) ((hu.summable.add hv.summable).mul_left _)
      refine hbound.trans ?_
      by_cases hs : singularValue T n = 0
      · simp [hs]
      · rw [norm_schmidtRightVec_of_ne_zero hT.1 hs, norm_schmidtLeftVec_of_ne_zero hT.1 hs]
        linarith
  have hprod : Summable (Function.uncurry fun n : ℕ => fun i : ι =>
      (singularValue T n : ℂ) * (⟪schmidtRightVec T n, b i⟫_ℂ * ⟪b i, schmidtLeftVec T n⟫_ℂ)) :=
    Summable.of_norm hprod_norm
  have hrow_i : ∀ i : ι,
      HasSum (fun n : ℕ => (singularValue T n : ℂ) *
        (⟪schmidtRightVec T n, b i⟫_ℂ * ⟪b i, schmidtLeftVec T n⟫_ℂ)) (⟪b i, T (b i)⟫_ℂ) := by
    intro i
    have hlim : Tendsto (fun N => ∑ n ∈ Finset.range N, (singularValue T n : ℂ) *
        (⟪schmidtRightVec T n, b i⟫_ℂ * ⟪b i, schmidtLeftVec T n⟫_ℂ)) atTop (𝓝 ⟪b i, T (b i)⟫_ℂ) := by
      have heq : (fun N => ∑ n ∈ Finset.range N, (singularValue T n : ℂ) *
          (⟪schmidtRightVec T n, b i⟫_ℂ * ⟪b i, schmidtLeftVec T n⟫_ℂ)) =
          fun N => ⟪b i, schmidtPartialSum T N (b i)⟫_ℂ := by
        ext N
        simp only [schmidtPartialSum, FunLike.coe_sum, Finset.sum_apply, smul_apply, rankOne_apply,
          inner_sum, inner_smul_right]
      rw [heq]
      have happly : Tendsto (fun N => schmidtPartialSum T N (b i)) atTop (𝓝 (T (b i))) :=
        ((ContinuousLinearMap.apply ℂ H (b i)).continuous.tendsto T).comp (tendsto_schmidtPartialSum hT.1)
      exact ((continuous_const.inner continuous_id).tendsto _).comp happly
    have hsum_n : Summable (fun n : ℕ => (singularValue T n : ℂ) *
        (⟪schmidtRightVec T n, b i⟫_ℂ * ⟪b i, schmidtLeftVec T n⟫_ℂ)) := by
      refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hsum1)
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (singularValue_nonneg T n)]
      have h1 : ‖⟪schmidtRightVec T n, b i⟫_ℂ‖ ≤ 1 := by
        have hnu : ‖schmidtRightVec T n‖ ≤ 1 := by
          by_cases hs : singularValue T n = 0
          · rw [(schmidtRightVec_eq_zero_iff hT.1 n).mpr hs, norm_zero]; norm_num
          · rw [norm_schmidtRightVec_of_ne_zero hT.1 hs]
        exact (norm_inner_le_norm _ _).trans (by rw [b.orthonormal.1 i, mul_one]; exact hnu)
      have h2 : ‖⟪b i, schmidtLeftVec T n⟫_ℂ‖ ≤ 1 := by
        have hnv : ‖schmidtLeftVec T n‖ ≤ 1 := by
          by_cases hs : singularValue T n = 0
          · rw [(schmidtLeftVec_eq_zero_iff hT.1 n).mpr hs, norm_zero]; norm_num
          · rw [norm_schmidtLeftVec_of_ne_zero hT.1 hs]
        exact (norm_inner_le_norm _ _).trans (by rw [b.orthonormal.1 i, one_mul]; exact hnv)
      have hprod1 : ‖⟪schmidtRightVec T n, b i⟫_ℂ‖ * ‖⟪b i, schmidtLeftVec T n⟫_ℂ‖ ≤ 1 := by
        nlinarith [norm_nonneg ⟪schmidtRightVec T n, b i⟫_ℂ, norm_nonneg ⟪b i, schmidtLeftVec T n⟫_ℂ]
      exact (mul_le_mul_of_nonneg_left hprod1 (singularValue_nonneg T n)).trans_eq (mul_one _)
    have hhas := hsum_n.hasSum
    rwa [tendsto_nhds_unique hhas.tendsto_sum_nat hlim] at hhas
  have hnorm_b : Summable (fun i : ι => ‖⟪b i, T (b i)⟫_ℂ‖) := by
    have hprod' : Summable (fun p : ι × ℕ =>
        ‖(singularValue T p.2 : ℂ) * (⟪schmidtRightVec T p.2, b p.1⟫_ℂ * ⟪b p.1, schmidtLeftVec T p.2⟫_ℂ)‖) :=
      summable_prod_swap (f := fun n i =>
        ‖(singularValue T n : ℂ) * (⟪schmidtRightVec T n, b i⟫_ℂ * ⟪b i, schmidtLeftVec T n⟫_ℂ)‖) hprod_norm
    have hmp := (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mp hprod'
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => ?_) hmp.2
    rw [← (hrow_i i).tsum_eq]
    exact norm_tsum_le_tsum_norm (hmp.1 i)
  refine ⟨hnorm_b, ?_⟩
  have hLHS : opTrace T = ∑' n : ℕ, ∑' i : ι,
      (singularValue T n : ℂ) * (⟪schmidtRightVec T n, b i⟫_ℂ * ⟪b i, schmidtLeftVec T n⟫_ℂ) := by
    unfold opTrace
    refine tsum_congr fun n => ?_
    rw [tsum_mul_left, b.tsum_inner_mul_inner]
  have hRHS : ∑' i : ι, ⟪b i, T (b i)⟫_ℂ = ∑' i : ι, ∑' n : ℕ,
      (singularValue T n : ℂ) * (⟪schmidtRightVec T n, b i⟫_ℂ * ⟪b i, schmidtLeftVec T n⟫_ℂ) :=
    tsum_congr fun i => (hrow_i i).tsum_eq.symm
  rw [hLHS, hRHS]
  exact (hprod.tsum_comm'
    (fun n => (b.summable_inner_mul_inner (schmidtRightVec T n) (schmidtLeftVec T n)).mul_left _)
    (fun i => (hrow_i i).summable)).symm

theorem opTrace_eq_tsum_basis {ι : Type*} (b : HilbertBasis ι ℂ H)
    {T : H →L[ℂ] H} (hT : IsTraceClass T) :
    opTrace T = ∑' i : ι, ⟪b i, T (b i)⟫_ℂ :=
  (summable_and_opTrace_eq_tsum_basis b hT).2

theorem summable_inner_basis_of_isTraceClass {ι : Type*} (b : HilbertBasis ι ℂ H)
    {T : H →L[ℂ] H} (hT : IsTraceClass T) :
    Summable (fun i : ι => ⟪b i, T (b i)⟫_ℂ) :=
  (summable_and_opTrace_eq_tsum_basis b hT).1.of_norm

theorem opTrace_eq_sum_orthonormalBasis {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℂ H) (T : H →L[ℂ] H) :
    opTrace T = ∑ i : ι, ⟪b i, T (b i)⟫_ℂ := by
  have hrank : HasRankLe T (Fintype.card ι) := by
    have : FiniteDimensional ℂ H := Module.Finite.of_basis b.toBasis
    refine ⟨inferInstance, (Submodule.finrank_le _).trans ?_⟩
    rw [Module.finrank_eq_card_basis b.toBasis]
  have h := opTrace_eq_tsum_basis b.toHilbertBasis (hrank.isSchatten zero_lt_one)
  simpa [OrthonormalBasis.coe_toHilbertBasis, tsum_fintype] using h

/-! ### Linearity, Rank-One Trace, Positivity, Duality, Cyclicity & Spectral Trace -/

@[simp]
theorem opTrace_zero : opTrace (0 : H →L[ℂ] H) = 0 := by simp [opTrace]

theorem opTrace_add {S T : H →L[ℂ] H} (hS : IsTraceClass S) (hT : IsTraceClass T) :
    opTrace (S + T) = opTrace S + opTrace T := by
  obtain ⟨ι, b, _⟩ := exists_hilbertBasis ℂ H
  rw [opTrace_eq_tsum_basis b (hS.add hT), opTrace_eq_tsum_basis b hS, opTrace_eq_tsum_basis b hT,
    ← (summable_inner_basis_of_isTraceClass b hS).tsum_add (summable_inner_basis_of_isTraceClass b hT)]
  refine tsum_congr fun i => by simp [inner_add_right]

theorem opTrace_smul {T : H →L[ℂ] H} (hT : IsTraceClass T) (c : ℂ) :
    opTrace (c • T) = c * opTrace T := by
  obtain ⟨ι, b, _⟩ := exists_hilbertBasis ℂ H
  rw [opTrace_eq_tsum_basis b (hT.smul c), opTrace_eq_tsum_basis b hT, ← tsum_mul_left]
  refine tsum_congr fun i => by simp [inner_smul_right]

theorem opTrace_neg {T : H →L[ℂ] H} (hT : IsTraceClass T) : opTrace (-T) = -opTrace T := by
  simpa using opTrace_smul hT (-1 : ℂ)

theorem opTrace_sub {S T : H →L[ℂ] H} (hS : IsTraceClass S) (hT : IsTraceClass T) :
    opTrace (S - T) = opTrace S - opTrace T := by
  rw [sub_eq_add_neg, opTrace_add hS hT.neg, opTrace_neg hT, sub_eq_add_neg]

theorem opTrace_adjoint {T : H →L[ℂ] H} (hT : IsTraceClass T) :
    opTrace (T†) = starRingEnd ℂ (opTrace T) := by
  obtain ⟨ι, b, _⟩ := exists_hilbertBasis ℂ H
  rw [opTrace_eq_tsum_basis b hT.adjoint, opTrace_eq_tsum_basis b hT]
  change _ = Complex.conjCLE.toContinuousLinearMap (∑' i : ι, ⟪b i, T (b i)⟫_ℂ)
  rw [Complex.conjCLE.toContinuousLinearMap.map_tsum (summable_inner_basis_of_isTraceClass b hT)]
  refine tsum_congr fun i => ?_
  rw [adjoint_inner_right, ← inner_conj_symm]; rfl

theorem opTrace_rankOne (v u : H) : opTrace (rankOne ℂ v u) = ⟪u, v⟫_ℂ := by
  obtain ⟨ι, b, _⟩ := exists_hilbertBasis ℂ H
  rw [opTrace_eq_tsum_basis b ((hasRankLe_rankOne v u).isSchatten zero_lt_one)]
  have hfun : (fun i : ι => ⟪b i, rankOne ℂ v u (b i)⟫_ℂ) = fun i => ⟪u, b i⟫_ℂ * ⟪b i, v⟫_ℂ := by
    ext i; rw [rankOne_apply, inner_smul_right]
  rw [hfun, b.tsum_inner_mul_inner]

/-- Bridge between trace and Hilbert–Schmidt inner product:
`opTrace (A ∘L B) = hsInner (A†) B` for `A : H₂ →L[ℂ] H₁` and `B : H₁ →L[ℂ] H₂` Hilbert–Schmidt. -/
theorem opTrace_comp_eq_hsInner {A : H₂ →L[ℂ] H₁} {B : H₁ →L[ℂ] H₂}
    (hA : IsHilbertSchmidt A) (hB : IsHilbertSchmidt B) :
    opTrace (A ∘L B) = hsInner (A†) B := by
  obtain ⟨ι, b, _⟩ := exists_hilbertBasis ℂ H₁
  rw [opTrace_eq_tsum_basis b (hA.comp_isTraceClass hB), hsInner_eq_tsum_basis b hA.adjoint hB]
  refine tsum_congr fun i => ?_
  exact (adjoint_inner_left A (B (b i)) (b i)).symm

/-- **Positivity of `opTrace`:** for positive trace-class `T`, `opTrace T = (∑'_n s_n(T) : ℂ)`. -/
theorem opTrace_of_isPositive {T : H →L[ℂ] H} (hP : T.IsPositive) (hT : IsTraceClass T) :
    opTrace T = ((traceNorm T : ℝ) : ℂ) := by
  have hsum1 : Summable (singularValue T) := by simpa only [Real.rpow_one] using hT.2
  rw [traceNorm_eq_tsum_singularValue]
  change opTrace T = Complex.ofRealCLM (∑' n : ℕ, singularValue T n)
  rw [Complex.ofRealCLM.map_tsum hsum1]
  unfold opTrace
  refine tsum_congr fun n => ?_
  by_cases hs : singularValue T n = 0
  · simp [hs]
  · have hT_eq_abs : T = absOp T := by
      have h0 : (0 : H →L[ℂ] H) ≤ T := ContinuousLinearMap.nonneg_iff_isPositive.mpr hP
      have hsq : T * T = T† ∘L T := by
        change T ∘L T = T† ∘L T; rw [hP.isSymmetric.clm_adjoint_eq]
      exact ((CFC.sqrt_eq_iff (T† ∘L T) T (adjoint_comp_self_nonneg T) h0).mpr hsq).symm
    have hv_eq_u : schmidtLeftVec T n = schmidtRightVec T n := by
      have h1 := absOp_apply_schmidtRightVec hT.1 n
      rw [← hT_eq_abs] at h1
      rw [apply_schmidtRightVec hT.1 n] at h1
      exact smul_right_injective H (Complex.ofReal_ne_zero.mpr hs) h1
    rw [hv_eq_u, inner_self_eq_norm_sq_to_K, norm_schmidtRightVec_of_ne_zero hT.1 hs]
    simp

/-- `opTrace |T| = (traceNorm T : ℂ)` for any trace-class operator `T : H₁ →L[ℂ] H₂`. -/
theorem opTrace_absOp {T : H₁ →L[ℂ] H₂} (hT : IsTraceClass T) :
    opTrace (absOp T) = ((traceNorm T : ℝ) : ℂ) := by
  have hEq : absOp T = absPowerOp T 1 := (absPowerOp_one hT.1).symm
  have hsv : ∀ n, singularValue (absOp T) n = singularValue T n := fun n => by
    rw [hEq, singularValue_absPowerOp hT.1 zero_lt_one, Real.rpow_one]
  have hAbs_tc : IsTraceClass (absOp T) := by
    refine ⟨isCompactOperator_absOp hT.1, ?_⟩
    simpa only [hsv] using hT.2
  rw [opTrace_of_isPositive (absOp_isPositive T) hAbs_tc, traceNorm_eq_tsum_singularValue,
    traceNorm_eq_tsum_singularValue]
  congr 1
  exact tsum_congr hsv

/-- **Trace Duality Bound:** `‖opTrace (A ∘L T)‖ ≤ ‖A‖ * traceNorm T` for bounded `A` and `T ∈ S_1`. -/
theorem norm_opTrace_comp_le {T : H₁ →L[ℂ] H₂} (hT : IsTraceClass T) (A : H₂ →L[ℂ] H₁) :
    ‖opTrace (A ∘L T)‖ ≤ ‖A‖ * traceNorm T :=
  (norm_opTrace_le_traceNorm (hT.comp_left A)).trans (schattenNorm_comp_left_le zero_lt_one hT A)

/-- **Sharp Trace Duality Attainment:** `opTrace (U† ∘L T) = (traceNorm T : ℂ)` with `‖U†‖ ≤ 1`. -/
theorem opTrace_adjoint_polar_comp {T : H₁ →L[ℂ] H₂} (hT : IsTraceClass T) :
    opTrace ((polarPartialIsometry T)† ∘L T) = ((traceNorm T : ℝ) : ℂ) := by
  rw [adjoint_polarPartialIsometry_comp, opTrace_absOp hT]

/-- **Trace Cyclicity for Hilbert–Schmidt Pairs:**
`opTrace (A ∘L B) = opTrace (B ∘L A)` for `A : H₂ →L[ℂ] H₁` and `B : H₁ →L[ℂ] H₂` in `S_2`. -/
theorem opTrace_comp_comm_hs {A : H₂ →L[ℂ] H₁} {B : H₁ →L[ℂ] H₂}
    (hA : IsHilbertSchmidt A) (hB : IsHilbertSchmidt B) :
    opTrace (A ∘L B) = opTrace (B ∘L A) := by
  rw [opTrace_comp_eq_hsInner hA hB, opTrace_comp_eq_hsInner hB hA]
  have h := hsInner_adjoint hB hA.adjoint
  rw [adjoint_adjoint] at h
  exact h.symm

/-- **Trace Cyclicity (`B(H) · S_1`):**
`opTrace (A ∘L B) = opTrace (B ∘L A)` for bounded `A : H₂ →L[ℂ] H₁` and trace-class `B : H₁ →L[ℂ] H₂`. -/
theorem opTrace_comp_comm {B : H₁ →L[ℂ] H₂} (hB : IsTraceClass B) (A : H₂ →L[ℂ] H₁) :
    opTrace (A ∘L B) = opTrace (B ∘L A) := by
  obtain ⟨X, Y, hX, hY, rfl⟩ := (isTraceClass_iff_exists_hs_comp B).mp hB
  calc opTrace (A ∘L (X ∘L Y))
      = opTrace ((A ∘L X) ∘L Y) := by rw [ContinuousLinearMap.comp_assoc]
    _ = opTrace (Y ∘L (A ∘L X)) := opTrace_comp_comm_hs (hX.comp_left A) hY
    _ = opTrace ((Y ∘L A) ∘L X) := by rw [ContinuousLinearMap.comp_assoc]
    _ = opTrace (X ∘L (Y ∘L A)) := opTrace_comp_comm_hs (hY.comp_right A) hX
    _ = opTrace ((X ∘L Y) ∘L A) := by rw [ContinuousLinearMap.comp_assoc]

/-! ### Self-Adjoint & Diagonal (Normal) Spectral-Trace / Lidskii Formulas -/

/-- For a compact symmetric operator `T`, `s_k(T) = |λ_k(T)|` for every `k : ℕ`. -/
theorem singularValue_eq_abs_spectralVal {T : H →L[ℂ] H}
    (hK : IsCompactOperator T) (hS : T.IsSymmetric) (k : ℕ) :
    singularValue T k = |spectralVal T k| := by
  let σ : ℕ → ℝ := fun n => |spectralVal T n|
  let u : ℕ → H := spectralVec T
  let v : ℕ → H := fun n => if 0 ≤ spectralVal T n then spectralVec T n else -spectralVec T n
  have hne_iff : ∀ n, σ n ≠ 0 ↔ spectralVal T n ≠ 0 := fun _ => abs_ne_zero
  let embed : {n : ℕ // σ n ≠ 0} → {m : ℕ // spectralVal T m ≠ 0} :=
    fun n => ⟨n.1, (hne_iff n.1).mp n.2⟩
  have hinj : Function.Injective embed := fun a b h =>
    Subtype.ext (congrArg (Subtype.val : {m : ℕ // spectralVal T m ≠ 0} → ℕ) h)
  have hu : Orthonormal ℂ (fun n : {n : ℕ // σ n ≠ 0} => u n.1) :=
    (orthonormal_spectralVec_support hK hS).comp embed hinj
  have hv : Orthonormal ℂ (fun n : {n : ℕ // σ n ≠ 0} => v n.1) := by
    rw [orthonormal_iff_ite]
    intro i j
    by_cases hij : i = j
    · subst hij
      have h1 := norm_spectralVec_of_ne_zero hK hS ((hne_iff i.1).mp i.2)
      rw [ite_eq_left rfl]
      by_cases hnn : 0 ≤ spectralVal T i.1
      · simp [v, hnn, inner_self_eq_norm_sq_to_K, h1]
      · simp [v, hnn, inner_self_eq_norm_sq_to_K, h1]
    · rw [ite_eq_right hij]
      have hne : i.1 ≠ j.1 := fun h => hij (Subtype.ext h)
      have horth := inner_spectralVec_eq_zero_of_ne hK hS hne
      by_cases hi : 0 ≤ spectralVal T i.1 <;> by_cases hj : 0 ≤ spectralVal T j.1 <;>
        simp [v, hi, hj, horth]
  have hact : ∀ n, T (u n) = (σ n : ℂ) • v n := fun n => by
    dsimp only [u, v, σ]
    rw [apply_spectralVec hK hS n]
    split_ifs with hnn
    · rw [abs_of_nonneg hnn]
    · rw [abs_of_neg (lt_of_not_ge hnn)]; simp
  have herr : ∀ N, ‖T - ∑ i ∈ Finset.range N, (σ i : ℂ) • rankOne ℂ (v i) (u i)‖ ≤ σ N := fun N => by
    have hsum : ∑ i ∈ Finset.range N, (σ i : ℂ) • rankOne ℂ (v i) (u i) = spectralPartialSum T N := by
      unfold spectralPartialSum
      refine Finset.sum_congr rfl fun i _ => ?_
      ext x; dsimp only [σ, u, v]; simp only [smul_apply, rankOne_apply]
      split_ifs with hnn
      · rw [abs_of_nonneg hnn]
      · rw [abs_of_neg (lt_of_not_ge hnn)]; simp
    rw [hsum, norm_sub_spectralPartialSum hK hS N]
  exact singularValue_eq_of_schmidt hK (fun _ => abs_nonneg _) (antitone_abs_spectralVal hK hS)
    hu hv hact herr k

/-- **Spectral-Trace (Lidskii) Formula for Diagonalizable (Compact Normal) Trace-Class Operators:**
If `T ∈ S_1` admits an operator-norm diagonal expansion `T = lim_N ∑_{n < N} μ_n ⟨e_n, ·⟩ e_n`
with `‖e_n‖ = 1` whenever `μ_n ≠ 0` and `Summable ‖μ ·‖`, then `opTrace T = ∑'_n μ_n`. -/
theorem opTrace_eq_tsum_of_diagonal_expansion {T : H →L[ℂ] H} (hT : IsTraceClass T)
    {μ : ℕ → ℂ} {e : ℕ → H} (hμ : Summable (fun n => ‖μ n‖))
    (he_norm : ∀ n, μ n ≠ 0 → ‖e n‖ = 1)
    (hlim : Tendsto (fun N => ∑ n ∈ Finset.range N, μ n • rankOne ℂ (e n) (e n)) atTop (𝓝 T)) :
    opTrace T = ∑' n : ℕ, μ n := by
  obtain ⟨ι, b, _⟩ := exists_hilbertBasis ℂ H
  rw [opTrace_eq_tsum_basis b hT]
  have hprod_norm : Summable (fun p : ℕ × ι => ‖μ p.1 * (⟪e p.1, b p.2⟫_ℂ * ⟪b p.2, e p.1⟫_ℂ)‖) := by
    refine (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr ⟨fun n => ?_, ?_⟩
    · have he := (hilbertBasis_hasSum_norm_sq_inner b (e n)).summable
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => ?_) (he.mul_left ‖μ n‖)
      rw [norm_mul, norm_mul, ← inner_conj_symm (x := b i) (y := e n), RCLike.norm_conj, ← sq]
    · refine Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => norm_nonneg _) (fun n => ?_) hμ
      by_cases h0 : μ n = 0
      · simp [h0]
      · have he := hilbertBasis_hasSum_norm_sq_inner b (e n)
        have hrew : (fun i : ι => ‖μ n * (⟪e n, b i⟫_ℂ * ⟪b i, e n⟫_ℂ)‖) =
            fun i => ‖μ n‖ * ‖⟪b i, e n⟫_ℂ‖ ^ 2 := by
          ext i; rw [norm_mul, norm_mul, ← inner_conj_symm (x := b i) (y := e n), RCLike.norm_conj, ← sq]
        rw [hrew, tsum_mul_left, he.tsum_eq, he_norm n h0, one_pow, mul_one]
  have hprod : Summable (Function.uncurry fun n : ℕ => fun i : ι =>
      μ n * (⟪e n, b i⟫_ℂ * ⟪b i, e n⟫_ℂ)) := Summable.of_norm hprod_norm
  have hrow_i : ∀ i : ι,
      HasSum (fun n : ℕ => μ n * (⟪e n, b i⟫_ℂ * ⟪b i, e n⟫_ℂ)) (⟪b i, T (b i)⟫_ℂ) := fun i => by
    have h1 : Tendsto (fun N => ∑ n ∈ Finset.range N, μ n * (⟪e n, b i⟫_ℂ * ⟪b i, e n⟫_ℂ))
        atTop (𝓝 ⟪b i, T (b i)⟫_ℂ) := by
      have heq : (fun N => ∑ n ∈ Finset.range N, μ n * (⟪e n, b i⟫_ℂ * ⟪b i, e n⟫_ℂ)) =
          fun N => ⟪b i, (∑ n ∈ Finset.range N, μ n • rankOne ℂ (e n) (e n)) (b i)⟫_ℂ := by
        ext N; simp [inner_sum, inner_smul_right, rankOne_apply]
      rw [heq]
      exact ((continuous_const.inner continuous_id).tendsto _).comp <|
        ((ContinuousLinearMap.apply ℂ H (b i)).continuous.tendsto T).comp hlim
    have hsum_n : Summable (fun n : ℕ => μ n * (⟪e n, b i⟫_ℂ * ⟪b i, e n⟫_ℂ)) := by
      refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hμ)
      by_cases h0 : μ n = 0
      · simp [h0]
      · rw [norm_mul, norm_mul]
        have h1 : ‖⟪e n, b i⟫_ℂ‖ ≤ 1 :=
          (norm_inner_le_norm _ _).trans (by rw [he_norm n h0, b.orthonormal.1 i, mul_one])
        have h2 : ‖⟪b i, e n⟫_ℂ‖ ≤ 1 :=
          (norm_inner_le_norm _ _).trans (by rw [he_norm n h0, b.orthonormal.1 i, mul_one])
        have hprod1 : ‖⟪e n, b i⟫_ℂ‖ * ‖⟪b i, e n⟫_ℂ‖ ≤ 1 := by
          nlinarith [norm_nonneg ⟪e n, b i⟫_ℂ, norm_nonneg ⟪b i, e n⟫_ℂ]
        exact (mul_le_mul_of_nonneg_left hprod1 (norm_nonneg _)).trans_eq (mul_one _)
    have hhas := hsum_n.hasSum
    rwa [tendsto_nhds_unique hhas.tendsto_sum_nat h1] at hhas
  have hLHS : ∑' i : ι, ⟪b i, T (b i)⟫_ℂ =
      ∑' i : ι, ∑' n : ℕ, μ n * (⟪e n, b i⟫_ℂ * ⟪b i, e n⟫_ℂ) :=
    tsum_congr fun i => (hrow_i i).tsum_eq.symm
  have hRHS : ∑' n : ℕ, μ n =
      ∑' n : ℕ, ∑' i : ι, μ n * (⟪e n, b i⟫_ℂ * ⟪b i, e n⟫_ℂ) := by
    refine tsum_congr fun n => ?_
    rw [tsum_mul_left, b.tsum_inner_mul_inner]
    by_cases h0 : μ n = 0
    · simp [h0]
    · rw [inner_self_eq_norm_sq_to_K, he_norm n h0]; simp
  rw [hLHS, hRHS]
  exact hprod.tsum_comm'
    (fun n => (b.summable_inner_mul_inner (e n) (e n)).mul_left _)
    (fun i => (hrow_i i).summable)

/-- **Self-Adjoint Spectral-Trace (Lidskii) Theorem:**
For every symmetric trace-class operator `T : H →L[ℂ] H`, `opTrace T = ∑'_n (spectralVal T n : ℂ)`. -/
theorem opTrace_eq_tsum_spectralVal_of_isSymmetric {T : H →L[ℂ] H}
    (hS : T.IsSymmetric) (hT : IsTraceClass T) :
    opTrace T = ∑' n : ℕ, (spectralVal T n : ℂ) := by
  have hμ : Summable (fun n : ℕ => ‖(spectralVal T n : ℂ)‖) := by
    have hfun : (fun n : ℕ => ‖(spectralVal T n : ℂ)‖) = fun n => singularValue T n ^ (1 : ℝ) := by
      ext n
      rw [Complex.norm_real, Real.norm_eq_abs, Real.rpow_one, singularValue_eq_abs_spectralVal hT.1 hS n]
    rw [hfun]; exact hT.2
  exact opTrace_eq_tsum_of_diagonal_expansion hT hμ
    (fun n hn => norm_spectralVec_of_ne_zero hT.1 hS (by simpa using hn))
    (tendsto_spectralPartialSum hT.1 hS)

end TraceFunctionalCore

/-! ### Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: on `ℂ`, `rankOne ℂ 5 1` is trace-class with `opTrace = 5`,
and satisfies trace cyclicity `opTrace (id ∘L rankOne 5 1) = opTrace (rankOne 5 1 ∘L id)`. -/
example :
    IsTraceClass (rankOne ℂ (5 : ℂ) (1 : ℂ)) ∧
      opTrace (rankOne ℂ (5 : ℂ) (1 : ℂ)) = 5 ∧
      opTrace (ContinuousLinearMap.id ℂ ℂ ∘L rankOne ℂ (5 : ℂ) (1 : ℂ)) =
        opTrace (rankOne ℂ (5 : ℂ) (1 : ℂ) ∘L ContinuousLinearMap.id ℂ ℂ) := by
  have hT : IsTraceClass (rankOne ℂ (5 : ℂ) (1 : ℂ)) := (hasRankLe_rankOne _ _).isSchatten zero_lt_one
  refine ⟨hT, ?_, opTrace_comp_comm hT (ContinuousLinearMap.id ℂ ℂ)⟩
  rw [opTrace_rankOne]
  simp

end Foundations.LibOp
