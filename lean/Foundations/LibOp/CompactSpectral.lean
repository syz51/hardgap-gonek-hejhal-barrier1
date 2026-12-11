/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
/-
Foundations of `Lib-Op` (`standalone formalization`, Milestone M1):
Infinite-Dimensional Compact Self-Adjoint Spectral Theorem.

Proves the Hilbert–Schmidt spectral theorem for compact self-adjoint operators
`T : H →L[ℂ] H` on a complex Hilbert space `H` (without requiring separability of `H`):
1. Operator norm attainment by a real eigenvalue `±‖T‖` with unit eigenvector.
2. Finite-dimensionality of nonzero eigenspaces and orthogonality of distinct eigenspaces.
3. Canonical inductive deflation `(spectralVal T, spectralVec T)` yielding an orthonormal
   eigensystem on `{k | spectralVal T k ≠ 0}`, `Antitone (|spectralVal T ·|)`,
   `Tendsto (spectralVal T) atTop (𝓝 0)`, exact operator-norm approximation error
   `‖T - spectralPartialSum T N‖ = |spectralVal T N|`, norm convergence
   `spectralPartialSum T → T`, and `ker T = (closure (span (range (spectralVec T))))ᗮ`.
4. Positivity specialization (`T.IsPositive` implies `0 ≤ spectralVal T k` and
   `spectralVal T 0 = ‖T‖`).
-/
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative

set_option autoImplicit false

namespace Foundations.LibOp

open ContinuousLinearMap InnerProductSpace Filter Topology
open scoped InnerProduct

section CompactRankOne

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]

/-- Every rank-one operator `rankOne ℂ u w : H₁ →L[ℂ] H₂` is compact. -/
theorem isCompactOperator_rankOne (u : H₂) (w : H₁) :
    IsCompactOperator (rankOne ℂ u w : H₁ →L[ℂ] H₂) := by
  have h1 : IsCompactOperator (innerSL ℂ w : H₁ →L[ℂ] ℂ) :=
    isCompactOperator_of_locallyCompactSpace_dom (innerSL ℂ w)
  have h2 : IsCompactOperator ((ContinuousLinearMap.toSpanSingleton ℂ u) ∘ (innerSL ℂ w)) :=
    h1.clm_comp (ContinuousLinearMap.toSpanSingleton ℂ u)
  rw [rankOne_def', ContinuousLinearMap.coe_comp]
  exact h2

/-- A finite sum of compact continuous linear operators is compact. -/
theorem isCompactOperator_finset_sum {ι : Type*} (s : Finset ι)
    (f : ι → H₁ →L[ℂ] H₂) (hf : ∀ i ∈ s, IsCompactOperator (f i)) :
    IsCompactOperator (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (isCompactOperator_zero (M₁ := H₁) (M₂ := H₂))
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have ha' : IsCompactOperator (f a) := hf a (Finset.mem_insert_self a s)
    have hs' : IsCompactOperator (∑ i ∈ s, f i) :=
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    exact ha'.add hs'

end CompactRankOne

section CompactSelfAdjoint

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- If `T : H →L[ℂ] H` is compact, symmetric, and nonzero, then either `+‖T‖` or `-‖T‖` is an
eigenvalue of `T`. -/
theorem hasEigenvalue_norm_or_neg_norm {T : H →L[ℂ] H}
    (hK : IsCompactOperator T) (hS : T.IsSymmetric) (hT0 : T ≠ 0) :
    Module.End.HasEigenvalue (T : Module.End ℂ H) (‖T‖ : ℂ) ∨
      Module.End.HasEigenvalue (T : Module.End ℂ H) (-(‖T‖ : ℂ)) := by
  have hNontriv : Nontrivial H := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    exact hT0 (Subsingleton.elim T 0)
  have hnorm_pos : 0 < ‖T‖ := norm_pos_iff.mpr hT0
  have hspec : (‖T‖ : ℂ) ∈ spectrum ℂ T ∨ -(‖T‖ : ℂ) ∈ spectrum ℂ T := by
    by_contra hnot
    push Not at hnot
    have h1 : algebraMap ℝ ℂ ‖T‖ ∈ resolventSet ℂ T := by
      simpa [spectrum, Set.mem_compl_iff] using hnot.1
    have h2 : -algebraMap ℝ ℂ ‖T‖ ∈ resolventSet ℂ T := by
      simpa [spectrum, Set.mem_compl_iff] using hnot.2
    obtain ⟨ε, hε, hle⟩ := T.abs_rayleighQuotient_le_of_norm_mem_resolventSet h1 h2
    have hsup : ‖T‖ ≤ ‖T‖ - ε := calc
      ‖T‖ = ⨆ x, |T.rayleighQuotient x| := T.norm_eq_iSup_rayleighQuotient hS
      _ ≤ ‖T‖ - ε := ciSup_le hle
    linarith
  have hne : (‖T‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnorm_pos.ne'
  rcases hspec with h | h
  · exact Or.inl ((hK.hasEigenvalue_iff_mem_spectrum hne).mpr h)
  · exact Or.inr ((hK.hasEigenvalue_iff_mem_spectrum (neg_ne_zero.mpr hne)).mpr h)

/-- Norm attainment by a real eigenvalue with unit eigenvector for a nonzero compact self-adjoint
operator `T : H →L[ℂ] H`. -/
theorem exists_unit_eigenvector_norm_eq {T : H →L[ℂ] H}
    (hK : IsCompactOperator T) (hS : T.IsSymmetric) (hT0 : T ≠ 0) :
    ∃ μ : ℝ, |μ| = ‖T‖ ∧ ∃ v : H, ‖v‖ = 1 ∧ T v = (μ : ℂ) • v := by
  rcases hasEigenvalue_norm_or_neg_norm hK hS hT0 with hpos | hneg
  · obtain ⟨v, hv_mem, hv_ne⟩ := hpos.exists_hasEigenvector
    have hv_eq : T v = (‖T‖ : ℂ) • v := (Module.End.mem_eigenspace_iff.mp hv_mem)
    refine ⟨‖T‖, abs_of_nonneg (norm_nonneg T), ((‖v‖⁻¹ : ℝ) : ℂ) • v, ?_, ?_⟩
    · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv_ne)]
    · rw [map_smul, hv_eq, smul_comm]
  · obtain ⟨v, hv_mem, hv_ne⟩ := hneg.exists_hasEigenvector
    have hv_eq : T v = (-(‖T‖ : ℂ)) • v := (Module.End.mem_eigenspace_iff.mp hv_mem)
    refine ⟨-‖T‖, by rw [abs_neg, abs_of_nonneg (norm_nonneg T)], ((‖v‖⁻¹ : ℝ) : ℂ) • v, ?_, ?_⟩
    · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv_ne)]
    · rw [map_smul, hv_eq, smul_comm]
      simp

/-- Every nonzero eigenspace of a compact operator `T : H →L[ℂ] H` is finite-dimensional. -/
theorem finiteDimensional_eigenspace_of_ne_zero {T : H →L[ℂ] H}
    (hK : IsCompactOperator T) {μ : ℂ} (hμ : μ ≠ 0) :
    FiniteDimensional ℂ (Module.End.eigenspace (T : Module.End ℂ H) μ) :=
  ContinuousLinearMap.finite_dimensional_eigenspace hK μ hμ

omit [CompleteSpace H] in
/-- Eigenvectors of a symmetric operator corresponding to distinct eigenvalues are orthogonal. -/
theorem orthogonal_eigenvectors_of_ne {T : H →L[ℂ] H} (hS : T.IsSymmetric)
    {μ₁ μ₂ : ℂ} (hne : μ₁ ≠ μ₂) {x y : H} (hx : T x = μ₁ • x) (hy : T y = μ₂ • y) :
    ⟪x, y⟫_ℂ = 0 := by
  have h1 : Module.End.eigenspace (T : Module.End ℂ H) μ₁ ≤
      (Module.End.eigenspace (T : Module.End ℂ H) μ₂)ᗮ := by
    intro u hu
    rw [Submodule.mem_orthogonal']
    intro v hv
    exact hS.orthogonalFamily_eigenspaces hne ⟨u, hu⟩ ⟨v, hv⟩
  have hx' : x ∈ Module.End.eigenspace (T : Module.End ℂ H) μ₁ :=
    Module.End.mem_eigenspace_iff.mpr hx
  have hy' : y ∈ Module.End.eigenspace (T : Module.End ℂ H) μ₂ :=
    Module.End.mem_eigenspace_iff.mpr hy
  exact (Submodule.mem_orthogonal' _ _).mp (h1 hx') y hy'

omit [CompleteSpace H] in
/-- Every eigenvalue of a symmetric operator on a complex Hilbert space is real. -/
theorem eigenvalue_im_eq_zero {T : H →L[ℂ] H} (hS : T.IsSymmetric)
    {μ : ℂ} {v : H} (hv : v ≠ 0) (heig : T v = μ • v) : μ.im = 0 := by
  have hhas : Module.End.HasEigenvalue (T : Module.End ℂ H) μ :=
    Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr heig, hv⟩
  have hconj := hS.conj_eigenvalue_eq_self hhas
  exact Complex.conj_eq_iff_im.mp hconj

/-! ### Canonical Inductive Deflation -/

open Classical in
/-- Pick a norm-attaining `(μ, v)` for a nonzero compact symmetric operator, and `(0, 0)`
otherwise. -/
noncomputable def topEigPair (A : H →L[ℂ] H) : ℝ × H :=
  if h : IsCompactOperator A ∧ A.IsSymmetric ∧ A ≠ 0 then
    let μ := (exists_unit_eigenvector_norm_eq h.1 h.2.1 h.2.2).choose
    let hv := (exists_unit_eigenvector_norm_eq h.1 h.2.1 h.2.2).choose_spec.2
    (μ, hv.choose)
  else (0, 0)

/-- Top eigenvalue picked by `topEigPair`. -/
noncomputable def topEigVal (A : H →L[ℂ] H) : ℝ := (topEigPair A).1

/-- Top unit eigenvector (or `0` when `A = 0`) picked by `topEigPair`. -/
noncomputable def topEigVec (A : H →L[ℂ] H) : H := (topEigPair A).2

/-- One step of rank-one spectral deflation `A ↦ A - λ ⟨v, ·⟩ v`. -/
noncomputable def deflateOp (A : H →L[ℂ] H) : H →L[ℂ] H :=
  A - (topEigVal A : ℂ) • rankOne ℂ (topEigVec A) (topEigVec A)

/-- The `n`-th spectral remainder `R_n = deflateOp^[n] T`. -/
noncomputable def spectralRemainder (T : H →L[ℂ] H) (n : ℕ) : H →L[ℂ] H :=
  deflateOp^[n] T

/-- The `n`-th eigenvalue `λ_n` extracted by inductive deflation. -/
noncomputable def spectralVal (T : H →L[ℂ] H) (n : ℕ) : ℝ :=
  topEigVal (spectralRemainder T n)

/-- The `n`-th eigenvector `e_n` extracted by inductive deflation (`‖e_n‖ = 1` when `λ_n ≠ 0`,
and `e_n = 0` when `λ_n = 0`). -/
noncomputable def spectralVec (T : H →L[ℂ] H) (n : ℕ) : H :=
  topEigVec (spectralRemainder T n)

/-- The `N`-th finite-rank spectral partial sum `∑_{k < N} λ_k ⟨e_k, ·⟩ e_k`. -/
noncomputable def spectralPartialSum (T : H →L[ℂ] H) (N : ℕ) : H →L[ℂ] H :=
  ∑ k ∈ Finset.range N, (spectralVal T k : ℂ) • rankOne ℂ (spectralVec T k) (spectralVec T k)

private lemma topEigPair_spec_of_ne_zero {A : H →L[ℂ] H}
    (hK : IsCompactOperator A) (hS : A.IsSymmetric) (hA0 : A ≠ 0) :
    |topEigVal A| = ‖A‖ ∧ ‖topEigVec A‖ = 1 ∧ A (topEigVec A) = (topEigVal A : ℂ) • topEigVec A := by
  have h : IsCompactOperator A ∧ A.IsSymmetric ∧ A ≠ 0 := ⟨hK, hS, hA0⟩
  simp only [topEigVal, topEigVec, topEigPair, dite_eq_left h]
  have hspec := (exists_unit_eigenvector_norm_eq h.1 h.2.1 h.2.2).choose_spec
  exact ⟨hspec.1, hspec.2.choose_spec.1, hspec.2.choose_spec.2⟩

private lemma topEigVal_eq_zero_of_eq_zero {A : H →L[ℂ] H} (hA0 : A = 0) :
    topEigVal A = 0 := by
  have h : ¬ (IsCompactOperator A ∧ A.IsSymmetric ∧ A ≠ 0) := fun hc => hc.2.2 hA0
  simp [topEigVal, topEigPair, dite_eq_right h]

private lemma topEigVec_eq_zero_of_eq_zero {A : H →L[ℂ] H} (hA0 : A = 0) :
    topEigVec A = 0 := by
  have h : ¬ (IsCompactOperator A ∧ A.IsSymmetric ∧ A ≠ 0) := fun hc => hc.2.2 hA0
  simp [topEigVec, topEigPair, dite_eq_right h]

private lemma abs_topEigVal_eq_norm {A : H →L[ℂ] H}
    (hK : IsCompactOperator A) (hS : A.IsSymmetric) :
    |topEigVal A| = ‖A‖ := by
  by_cases hA0 : A = 0
  · rw [topEigVal_eq_zero_of_eq_zero hA0, hA0]
    simp
  · exact (topEigPair_spec_of_ne_zero hK hS hA0).1

private lemma apply_topEigVec {A : H →L[ℂ] H}
    (hK : IsCompactOperator A) (hS : A.IsSymmetric) :
    A (topEigVec A) = (topEigVal A : ℂ) • topEigVec A := by
  by_cases hA0 : A = 0
  · rw [topEigVal_eq_zero_of_eq_zero hA0, topEigVec_eq_zero_of_eq_zero hA0, hA0]
    simp
  · exact (topEigPair_spec_of_ne_zero hK hS hA0).2.2

private lemma deflateOp_isCompact {A : H →L[ℂ] H} (hK : IsCompactOperator A) :
    IsCompactOperator (deflateOp A) :=
  hK.sub ((isCompactOperator_rankOne (topEigVec A) (topEigVec A)).smul (topEigVal A : ℂ))

private lemma deflateOp_isSymmetric {A : H →L[ℂ] H} (hS : A.IsSymmetric) :
    (deflateOp A).IsSymmetric := by
  have hr : ((topEigVal A : ℂ) • rankOne ℂ (topEigVec A) (topEigVec A)).IsSymmetric :=
    (isSymmetric_rankOne_self (topEigVec A)).smul (Complex.conj_ofReal (topEigVal A))
  simpa [deflateOp] using hS.sub hr

private lemma deflateOp_apply_topEigVec {A : H →L[ℂ] H}
    (hK : IsCompactOperator A) (hS : A.IsSymmetric) :
    deflateOp A (topEigVec A) = 0 := by
  by_cases hA0 : A = 0
  · rw [deflateOp, topEigVal_eq_zero_of_eq_zero hA0, topEigVec_eq_zero_of_eq_zero hA0, hA0]
    simp
  · obtain ⟨_, hnorm, heig⟩ := topEigPair_spec_of_ne_zero hK hS hA0
    simp only [deflateOp, sub_apply, smul_apply, rankOne_apply, heig]
    have hinner : ⟪topEigVec A, topEigVec A⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, hnorm]
      simp
    rw [hinner, one_smul, sub_self]

private lemma deflateOp_apply_eq_apply_sub_proj {A : H →L[ℂ] H}
    (hK : IsCompactOperator A) (hS : A.IsSymmetric) (x : H) :
    deflateOp A x = A (x - ⟪topEigVec A, x⟫_ℂ • topEigVec A) := by
  rw [map_sub, map_smul, apply_topEigVec hK hS]
  simp only [deflateOp, sub_apply, smul_apply, rankOne_apply]
  rw [smul_comm]

omit [CompleteSpace H] in
private lemma norm_sub_inner_smul_le {v x : H} (hv : ‖v‖ = 1 ∨ v = 0) :
    ‖x - ⟪v, x⟫_ℂ • v‖ ≤ ‖x‖ := by
  rcases hv with h1 | rfl
  · have hsq : ‖x - ⟪v, x⟫_ℂ • v‖ ^ 2 + ‖⟪v, x⟫_ℂ • v‖ ^ 2 = ‖x‖ ^ 2 := by
      have horth : ⟪x - ⟪v, x⟫_ℂ • v, ⟪v, x⟫_ℂ • v⟫_ℂ = 0 := by
        rw [inner_smul_right, inner_sub_left, inner_smul_left,
          inner_self_eq_norm_sq_to_K, h1]
        simp [inner_conj_symm]
      have := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (x - ⟪v, x⟫_ℂ • v)
        (⟪v, x⟫_ℂ • v) horth
      simp only [sub_add_cancel, ← sq] at this
      exact this.symm
    have hle : ‖x - ⟪v, x⟫_ℂ • v‖ ^ 2 ≤ ‖x‖ ^ 2 := by nlinarith [sq_nonneg ‖⟪v, x⟫_ℂ • v‖]
    nlinarith [norm_nonneg (x - ⟪v, x⟫_ℂ • v), norm_nonneg x]
  · simp

private lemma norm_deflateOp_le {A : H →L[ℂ] H}
    (hK : IsCompactOperator A) (hS : A.IsSymmetric) :
    ‖deflateOp A‖ ≤ ‖A‖ := by
  have hv : ‖topEigVec A‖ = 1 ∨ topEigVec A = 0 := by
    by_cases hA0 : A = 0
    · exact Or.inr (topEigVec_eq_zero_of_eq_zero hA0)
    · exact Or.inl (topEigPair_spec_of_ne_zero hK hS hA0).2.1
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun x => ?_
  rw [deflateOp_apply_eq_apply_sub_proj hK hS x]
  exact (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_sub_inner_smul_le hv) (norm_nonneg A))

/-- Exact decomposition `R_N = T - ∑_{k < N} λ_k rankOne e_k e_k`. -/
theorem spectralRemainder_eq_sub_partialSum (T : H →L[ℂ] H) (N : ℕ) :
    spectralRemainder T N = T - spectralPartialSum T N := by
  induction N with
  | zero =>
    simp [spectralRemainder, spectralPartialSum]
  | succ n ih =>
    rw [spectralRemainder, Function.iterate_succ_apply', ← spectralRemainder, deflateOp]
    change spectralRemainder T n -
        (spectralVal T n : ℂ) • rankOne ℂ (spectralVec T n) (spectralVec T n) =
      T - spectralPartialSum T (n + 1)
    rw [ih, sub_sub]
    simp only [spectralPartialSum, Finset.sum_range_succ]

/-- Every spectral remainder `R_n` is compact. -/
theorem spectralRemainder_isCompact {T : H →L[ℂ] H} (hK : IsCompactOperator T) (n : ℕ) :
    IsCompactOperator (spectralRemainder T n) := by
  induction n with
  | zero => exact hK
  | succ n ih =>
    rw [spectralRemainder, Function.iterate_succ_apply', ← spectralRemainder]
    exact deflateOp_isCompact ih

/-- Every spectral remainder `R_n` is symmetric. -/
theorem spectralRemainder_isSymmetric {T : H →L[ℂ] H} (hS : T.IsSymmetric) (n : ℕ) :
    (spectralRemainder T n).IsSymmetric := by
  induction n with
  | zero => exact hS
  | succ n ih =>
    rw [spectralRemainder, Function.iterate_succ_apply', ← spectralRemainder]
    exact deflateOp_isSymmetric ih

/-- `|λ_n| = ‖R_n‖` for every `n`. -/
theorem abs_spectralVal_eq_norm_remainder {T : H →L[ℂ] H}
    (hK : IsCompactOperator T) (hS : T.IsSymmetric) (n : ℕ) :
    |spectralVal T n| = ‖spectralRemainder T n‖ :=
  abs_topEigVal_eq_norm (spectralRemainder_isCompact hK n) (spectralRemainder_isSymmetric hS n)

/-- Exact operator-norm error of the `N`-th spectral partial sum: `‖T - P_N‖ = |λ_N|`. -/
theorem norm_sub_spectralPartialSum {T : H →L[ℂ] H}
    (hK : IsCompactOperator T) (hS : T.IsSymmetric) (N : ℕ) :
    ‖T - spectralPartialSum T N‖ = |spectralVal T N| := by
  rw [← spectralRemainder_eq_sub_partialSum, abs_spectralVal_eq_norm_remainder hK hS N]

/-- `λ_n = 0` iff the `n`-th spectral remainder vanishes. -/
theorem spectralVal_eq_zero_iff_remainder {T : H →L[ℂ] H}
    (hK : IsCompactOperator T) (hS : T.IsSymmetric) (n : ℕ) :
    spectralVal T n = 0 ↔ spectralRemainder T n = 0 := by
  rw [← abs_eq_zero, abs_spectralVal_eq_norm_remainder hK hS n, norm_eq_zero]

/-- If `λ_n ≠ 0`, then `‖e_n‖ = 1`. -/
theorem norm_spectralVec_of_ne_zero {T : H →L[ℂ] H}
    (hK : IsCompactOperator T) (hS : T.IsSymmetric) {n : ℕ} (hn : spectralVal T n ≠ 0) :
    ‖spectralVec T n‖ = 1 := by
  have hR0 : spectralRemainder T n ≠ 0 := mt (spectralVal_eq_zero_iff_remainder hK hS n).mpr hn
  exact (topEigPair_spec_of_ne_zero (spectralRemainder_isCompact hK n)
    (spectralRemainder_isSymmetric hS n) hR0).2.1

/-- `e_n = 0` iff `λ_n = 0`. -/
theorem spectralVec_eq_zero_iff {T : H →L[ℂ] H}
    (hK : IsCompactOperator T) (hS : T.IsSymmetric) (n : ℕ) :
    spectralVec T n = 0 ↔ spectralVal T n = 0 := by
  constructor
  · intro hv
    by_contra hne
    have h1 := norm_spectralVec_of_ne_zero hK hS hne
    simp [hv] at h1
  · intro hlam
    have hR0 := (spectralVal_eq_zero_iff_remainder hK hS n).mp hlam
    exact topEigVec_eq_zero_of_eq_zero hR0

/-- Every spectral vector `e_n` satisfies `‖e_n‖ = 1 ∨ e_n = 0`. -/
theorem norm_spectralVec_eq_one_or_zero {T : H →L[ℂ] H}
    (hK : IsCompactOperator T) (hS : T.IsSymmetric) (n : ℕ) :
    ‖spectralVec T n‖ = 1 ∨ spectralVec T n = 0 := by
  by_cases h : spectralVal T n = 0
  · exact Or.inr ((spectralVec_eq_zero_iff hK hS n).mpr h)
  · exact Or.inl (norm_spectralVec_of_ne_zero hK hS h)

/-- Each remainder `R_n` annihilates all earlier spectral vectors `e_k` (`k < n`), and `e_n` is
orthogonal to all earlier `e_k`. -/
private theorem spectralRemainder_annihilates_and_orth {T : H →L[ℂ] H}
    (hK : IsCompactOperator T) (hS : T.IsSymmetric) :
    ∀ n : ℕ, (∀ k < n, spectralRemainder T n (spectralVec T k) = 0) ∧
      (∀ k < n, ⟪spectralVec T k, spectralVec T n⟫_ℂ = 0) := by
  intro n
  induction n with
  | zero => exact ⟨fun _ hk => absurd hk (Nat.not_lt_zero _), fun _ hk => absurd hk (Nat.not_lt_zero _)⟩
  | succ n ih =>
    have hKn := spectralRemainder_isCompact hK n
    have hSn := spectralRemainder_isSymmetric hS n
    have hRsucc_apply : ∀ k < n + 1, spectralRemainder T (n + 1) (spectralVec T k) = 0 := by
      intro k hk
      rw [spectralRemainder, Function.iterate_succ_apply', ← spectralRemainder]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
      · simp only [deflateOp, sub_apply, smul_apply, rankOne_apply]
        have h1 := ih.1 k hlt
        have h2 : ⟪spectralVec T n, spectralVec T k⟫_ℂ = 0 := by
          rw [← inner_conj_symm, ih.2 k hlt, map_zero]
        rw [h1, show topEigVec (spectralRemainder T n) = spectralVec T n from rfl, h2]
        simp
      · exact deflateOp_apply_topEigVec hKn hSn
    refine ⟨hRsucc_apply, fun k hk => ?_⟩
    by_cases hlam : spectralVal T (n + 1) = 0
    · rw [(spectralVec_eq_zero_iff hK hS (n + 1)).mpr hlam, inner_zero_right]
    · have hKn1 := spectralRemainder_isCompact hK (n + 1)
      have hSn1 := spectralRemainder_isSymmetric hS (n + 1)
      have heig : spectralRemainder T (n + 1) (spectralVec T (n + 1)) =
          (spectralVal T (n + 1) : ℂ) • spectralVec T (n + 1) :=
        apply_topEigVec hKn1 hSn1
      have hzero : (spectralVal T (n + 1) : ℂ) * ⟪spectralVec T k, spectralVec T (n + 1)⟫_ℂ = 0 := by
        calc (spectralVal T (n + 1) : ℂ) * ⟪spectralVec T k, spectralVec T (n + 1)⟫_ℂ
            = ⟪spectralVec T k, (spectralVal T (n + 1) : ℂ) • spectralVec T (n + 1)⟫_ℂ := by
                rw [inner_smul_right]
          _ = ⟪spectralVec T k, spectralRemainder T (n + 1) (spectralVec T (n + 1))⟫_ℂ := by
                rw [heig]
          _ = ⟪spectralRemainder T (n + 1) (spectralVec T k), spectralVec T (n + 1)⟫_ℂ := by
                rw [← hSn1.apply_clm]
          _ = 0 := by rw [hRsucc_apply k hk, inner_zero_left]
      exact (mul_eq_zero.mp hzero).resolve_left (Complex.ofReal_ne_zero.mpr hlam)

/-- Distinct spectral vectors are pairwise orthogonal. -/
theorem inner_spectralVec_eq_zero_of_ne {T : H →L[ℂ] H}
    (hK : IsCompactOperator T) (hS : T.IsSymmetric) {j k : ℕ} (hjk : j ≠ k) :
    ⟪spectralVec T j, spectralVec T k⟫_ℂ = 0 := by
  rcases lt_or_gt_of_ne hjk with hlt | hgt
  · exact (spectralRemainder_annihilates_and_orth hK hS k).2 j hlt
  · rw [← inner_conj_symm, (spectralRemainder_annihilates_and_orth hK hS j).2 k hgt, map_zero]

/-- On the nonzero spectral support `{k // spectralVal T k ≠ 0}`, `spectralVec T` is orthonormal. -/
theorem orthonormal_spectralVec_support {T : H →L[ℂ] H}
    (hK : IsCompactOperator T) (hS : T.IsSymmetric) :
    Orthonormal ℂ (fun k : {k : ℕ // spectralVal T k ≠ 0} => spectralVec T k.1) := by
  rw [orthonormal_iff_ite]
  intro i j
  by_cases hij : i = j
  · subst hij
    simp only [ite_true, inner_self_eq_norm_sq_to_K, norm_spectralVec_of_ne_zero hK hS i.2]
    simp
  · simp only [ite_eq_right hij]
    exact inner_spectralVec_eq_zero_of_ne hK hS (fun h => hij (Subtype.ext h))

/-- Every spectral vector `e_n` is an eigenvector of `T` with eigenvalue `λ_n`. -/
theorem apply_spectralVec {T : H →L[ℂ] H}
    (hK : IsCompactOperator T) (hS : T.IsSymmetric) (n : ℕ) :
    T (spectralVec T n) = (spectralVal T n : ℂ) • spectralVec T n := by
  have hsum : spectralPartialSum T n (spectralVec T n) = 0 := by
    simp only [spectralPartialSum, FunLike.coe_sum, Finset.sum_apply,
      smul_apply, rankOne_apply]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hlt : k < n := Finset.mem_range.mp hk
    rw [inner_spectralVec_eq_zero_of_ne hK hS hlt.ne, zero_smul, smul_zero]
  have hrem := congrArg (fun A : H →L[ℂ] H => A (spectralVec T n))
    (spectralRemainder_eq_sub_partialSum T n)
  simp only [sub_apply, hsum, sub_zero] at hrem
  rw [← hrem]
  exact apply_topEigVec (spectralRemainder_isCompact hK n) (spectralRemainder_isSymmetric hS n)

/-- The spectral remainder norms are non-increasing. -/
theorem antitone_norm_spectralRemainder {T : H →L[ℂ] H}
    (hK : IsCompactOperator T) (hS : T.IsSymmetric) :
    Antitone (fun n => ‖spectralRemainder T n‖) := by
  refine antitone_nat_of_succ_le fun n => ?_
  rw [spectralRemainder, Function.iterate_succ_apply', ← spectralRemainder]
  exact norm_deflateOp_le (spectralRemainder_isCompact hK n) (spectralRemainder_isSymmetric hS n)

/-- The eigenvalue magnitudes `|λ_n|` are non-increasing. -/
theorem antitone_abs_spectralVal {T : H →L[ℂ] H}
    (hK : IsCompactOperator T) (hS : T.IsSymmetric) :
    Antitone (fun n => |spectralVal T n|) := by
  simpa only [abs_spectralVal_eq_norm_remainder hK hS] using antitone_norm_spectralRemainder hK hS

/-- The eigenvalue magnitudes `|λ_n|` converge to `0`. -/
theorem tendsto_abs_spectralVal_zero {T : H →L[ℂ] H}
    (hK : IsCompactOperator T) (hS : T.IsSymmetric) :
    Tendsto (fun n => |spectralVal T n|) atTop (𝓝 0) := by
  have hanti := antitone_abs_spectralVal hK hS
  have hbdd : BddBelow (Set.range (fun n => |spectralVal T n|)) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; exact abs_nonneg _⟩
  set L := ⨅ n, |spectralVal T n|
  have hL_tendsto : Tendsto (fun n => |spectralVal T n|) atTop (𝓝 L) :=
    tendsto_atTop_ciInf hanti hbdd
  have hL_nonneg : 0 ≤ L := le_ciInf fun n => abs_nonneg _
  suffices hL0 : L = 0 by simpa [hL0] using hL_tendsto
  by_contra hne
  have hL_pos : 0 < L := lt_of_le_of_ne hL_nonneg (Ne.symm hne)
  have hge : ∀ n, L ≤ |spectralVal T n| := fun n => ciInf_le hbdd n
  have hne_val : ∀ n, spectralVal T n ≠ 0 := fun n h => by
    have := hge n
    rw [h, abs_zero] at this
    linarith
  have hnorm_vec : ∀ n, ‖spectralVec T n‖ = 1 := fun n =>
    norm_spectralVec_of_ne_zero hK hS (hne_val n)
  have hsep : ∀ j k, j ≠ k → L ≤ ‖T (spectralVec T j) - T (spectralVec T k)‖ := by
    intro j k hjk
    rw [apply_spectralVec hK hS j, apply_spectralVec hK hS k]
    have horth : ⟪(spectralVal T j : ℂ) • spectralVec T j,
        -((spectralVal T k : ℂ) • spectralVec T k)⟫_ℂ = 0 := by
      rw [inner_neg_right, inner_smul_left, inner_smul_right,
        inner_spectralVec_eq_zero_of_ne hK hS hjk]
      simp
    have hsq : ‖(spectralVal T j : ℂ) • spectralVec T j -
        (spectralVal T k : ℂ) • spectralVec T k‖ ^ 2 =
        |spectralVal T j| ^ 2 + |spectralVal T k| ^ 2 := by
      have hpy := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
      simp only [← sq, norm_neg, norm_smul, hnorm_vec j, hnorm_vec k, mul_one,
        Complex.norm_real, Real.norm_eq_abs] at hpy
      simpa [sub_eq_add_neg] using hpy
    have hLsq : L ^ 2 ≤ ‖(spectralVal T j : ℂ) • spectralVec T j -
        (spectralVal T k : ℂ) • spectralVec T k‖ ^ 2 := by
      rw [hsq]
      nlinarith [hge j, hge k, sq_nonneg |spectralVal T k|]
    nlinarith [norm_nonneg ((spectralVal T j : ℂ) • spectralVec T j -
      (spectralVal T k : ℂ) • spectralVec T k)]
  obtain ⟨K, hKc, hKsub⟩ := hK.image_closedBall_subset_compact 1
  have hmem : ∀ n, T (spectralVec T n) ∈ K := fun n =>
    hKsub ⟨spectralVec T n, by simp [Metric.mem_closedBall, hnorm_vec n], rfl⟩
  obtain ⟨y, _, ψ, hψ_mono, hψ_lim⟩ := hKc.tendsto_subseq hmem
  have hcauchy := Metric.cauchySeq_iff'.mp hψ_lim.cauchySeq L hL_pos
  obtain ⟨N, hN⟩ := hcauchy
  have hlt : ‖T (spectralVec T (ψ (N + 1))) - T (spectralVec T (ψ N))‖ < L := by
    simpa [dist_eq_norm_sub] using hN (N + 1) (Nat.le_succ N)
  have hneψ : ψ (N + 1) ≠ ψ N := (hψ_mono (Nat.lt_succ_self N)).ne'
  linarith [hsep (ψ (N + 1)) (ψ N) hneψ]

/-- The eigenvalues `λ_n` converge to `0`. -/
theorem tendsto_spectralVal_zero {T : H →L[ℂ] H}
    (hK : IsCompactOperator T) (hS : T.IsSymmetric) :
    Tendsto (spectralVal T) atTop (𝓝 0) :=
  tendsto_zero_iff_norm_tendsto_zero.mpr <| by
    simpa only [Real.norm_eq_abs] using tendsto_abs_spectralVal_zero hK hS

/-- **Operator-norm convergence of the spectral expansion:**
`∑_{k < N} λ_k ⟨e_k, ·⟩ e_k → T` in operator norm as `N → ∞`. -/
theorem tendsto_spectralPartialSum {T : H →L[ℂ] H}
    (hK : IsCompactOperator T) (hS : T.IsSymmetric) :
    Tendsto (spectralPartialSum T) atTop (𝓝 T) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hnorm : (fun N => ‖spectralPartialSum T N - T‖) = fun N => |spectralVal T N| := by
    ext N
    rw [norm_sub_rev, norm_sub_spectralPartialSum hK hS N]
  rw [hnorm]
  exact tendsto_abs_spectralVal_zero hK hS

/-- Kernel characterization: `ker T = (span {e_k})ᗮ`. -/
theorem ker_eq_orthogonal_span_spectralVec {T : H →L[ℂ] H}
    (hK : IsCompactOperator T) (hS : T.IsSymmetric) :
    LinearMap.ker T.toLinearMap = (Submodule.span ℂ (Set.range (spectralVec T)))ᗮ := by
  ext x
  simp only [LinearMap.mem_ker, coe_coe, Submodule.mem_orthogonal]
  constructor
  · intro hTx u hu
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨k, rfl⟩
      by_cases hlam : spectralVal T k = 0
      · rw [(spectralVec_eq_zero_iff hK hS k).mpr hlam, inner_zero_left]
      · have h0 : (spectralVal T k : ℂ) * ⟪spectralVec T k, x⟫_ℂ = 0 := by
          calc (spectralVal T k : ℂ) * ⟪spectralVec T k, x⟫_ℂ
              = (starRingEnd ℂ (spectralVal T k : ℂ)) * ⟪spectralVec T k, x⟫_ℂ := by simp
            _ = ⟪(spectralVal T k : ℂ) • spectralVec T k, x⟫_ℂ := by rw [inner_smul_left]
            _ = ⟪T (spectralVec T k), x⟫_ℂ := by rw [apply_spectralVec hK hS k]
            _ = ⟪spectralVec T k, T x⟫_ℂ := hS.apply_clm _ _
            _ = 0 := by rw [hTx, inner_zero_right]
        exact (mul_eq_zero.mp h0).resolve_left (Complex.ofReal_ne_zero.mpr hlam)
    · simp
    · intro a b _ _ ha hb
      rw [inner_add_left, ha, hb, add_zero]
    · intro c a _ ha
      rw [inner_smul_left, ha, mul_zero]
  · intro horth
    have hP : ∀ N, spectralPartialSum T N x = 0 := fun N => by
      simp only [spectralPartialSum, FunLike.coe_sum, Finset.sum_apply,
        smul_apply, rankOne_apply]
      refine Finset.sum_eq_zero fun k _ => ?_
      have hk : ⟪spectralVec T k, x⟫_ℂ = 0 :=
        horth (spectralVec T k) (Submodule.subset_span ⟨k, rfl⟩)
      rw [hk, zero_smul, smul_zero]
    have hlim : Tendsto (fun N => spectralPartialSum T N x) atTop (𝓝 (T x)) :=
      (ContinuousLinearMap.apply ℂ H x).continuous.tendsto T |>.comp (tendsto_spectralPartialSum hK hS)
    simp only [hP] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds

/-- Closed-span kernel characterization: `ker T = (closure (span {e_k}))ᗮ`. -/
theorem ker_eq_orthogonal_topologicalClosure_span_spectralVec {T : H →L[ℂ] H}
    (hK : IsCompactOperator T) (hS : T.IsSymmetric) :
    LinearMap.ker T.toLinearMap =
      (Submodule.span ℂ (Set.range (spectralVec T))).topologicalClosureᗮ := by
  have hcl : (Submodule.span ℂ (Set.range (spectralVec T))).topologicalClosureᗮ =
      (Submodule.span ℂ (Set.range (spectralVec T)))ᗮ := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure]
    exact Submodule.orthogonal_orthogonal (Submodule.span ℂ (Set.range (spectralVec T)))ᗮ
  rw [hcl, ker_eq_orthogonal_span_spectralVec hK hS]

/-! ### Positivity Specialization -/

/-- For a positive compact operator `T`, every extracted eigenvalue `λ_n` is nonnegative. -/
theorem spectralVal_nonneg_of_isPositive {T : H →L[ℂ] H}
    (hK : IsCompactOperator T) (hP : T.IsPositive) (n : ℕ) :
    0 ≤ spectralVal T n := by
  by_cases hlam : spectralVal T n = 0
  · simp [hlam]
  · have h1 := norm_spectralVec_of_ne_zero hK hP.isSymmetric hlam
    have hnn := hP.re_inner_nonneg_left (spectralVec T n)
    rw [apply_spectralVec hK hP.isSymmetric n, inner_smul_left, Complex.conj_ofReal,
      inner_self_eq_norm_sq_to_K, h1] at hnn
    simpa using hnn

/-- For a positive compact operator `T`, `λ_n = ‖R_n‖`. -/
theorem spectralVal_eq_norm_remainder_of_isPositive {T : H →L[ℂ] H}
    (hK : IsCompactOperator T) (hP : T.IsPositive) (n : ℕ) :
    spectralVal T n = ‖spectralRemainder T n‖ := by
  rw [← abs_of_nonneg (spectralVal_nonneg_of_isPositive hK hP n)]
  exact abs_spectralVal_eq_norm_remainder hK hP.isSymmetric n

/-- For a positive compact operator `T`, `λ_0 = ‖T‖`. -/
theorem spectralVal_zero_eq_norm_of_isPositive {T : H →L[ℂ] H}
    (hK : IsCompactOperator T) (hP : T.IsPositive) :
    spectralVal T 0 = ‖T‖ := by
  simpa [spectralRemainder] using spectralVal_eq_norm_remainder_of_isPositive hK hP 0

/-- For a positive compact operator `T`, the eigenvalue sequence `λ_n` is antitone. -/
theorem antitone_spectralVal_of_isPositive {T : H →L[ℂ] H}
    (hK : IsCompactOperator T) (hP : T.IsPositive) :
    Antitone (spectralVal T) := by
  intro i j hij
  have h := antitone_abs_spectralVal hK hP.isSymmetric hij
  dsimp only at h
  rwa [abs_of_nonneg (spectralVal_nonneg_of_isPositive hK hP i),
    abs_of_nonneg (spectralVal_nonneg_of_isPositive hK hP j)] at h

/-! ### Bundled Hilbert–Schmidt Spectral Theorem -/

/-- **Hilbert–Schmidt Spectral Theorem for Compact Self-Adjoint Operators:**
For every compact self-adjoint operator `T : H →L[ℂ] H` on a complex Hilbert space `H`, there exist
eigenvalues `λ : ℕ → ℝ` and vectors `e : ℕ → H` such that:
- `‖e k‖ = 1 ∨ e k = 0` and `e k = 0 ↔ λ k = 0`;
- `{e_k}` are pairwise orthogonal (and orthonormal on `{k // λ k ≠ 0}`);
- `T (e k) = (λ k : ℂ) • e k`;
- `|λ_0| ≥ |λ_1| ≥ ⋯ → 0`;
- `‖T - ∑ k ∈ Finset.range N, (λ k : ℂ) • rankOne ℂ (e k) (e k)‖ = |λ N|`;
- `∑ k ∈ Finset.range N, (λ k : ℂ) • rankOne ℂ (e k) (e k) → T` in operator norm;
- `ker T = (closure (span (range e)))ᗮ`. -/
theorem compact_selfAdjoint_spectral_theorem {T : H →L[ℂ] H}
    (hK : IsCompactOperator T) (hS : T.IsSymmetric) :
    ∃ (lam : ℕ → ℝ) (e : ℕ → H),
      (∀ k, ‖e k‖ = 1 ∨ e k = 0) ∧
      (∀ k, e k = 0 ↔ lam k = 0) ∧
      (∀ j k, j ≠ k → ⟪e j, e k⟫_ℂ = 0) ∧
      Orthonormal ℂ (fun k : {k : ℕ // lam k ≠ 0} => e k.1) ∧
      (∀ k, T (e k) = (lam k : ℂ) • e k) ∧
      Antitone (fun k => |lam k|) ∧
      Tendsto lam atTop (𝓝 0) ∧
      (∀ N, ‖T - ∑ k ∈ Finset.range N, (lam k : ℂ) • rankOne ℂ (e k) (e k)‖ = |lam N|) ∧
      Tendsto (fun N => ∑ k ∈ Finset.range N, (lam k : ℂ) • rankOne ℂ (e k) (e k)) atTop (𝓝 T) ∧
      LinearMap.ker T.toLinearMap = (Submodule.span ℂ (Set.range e)).topologicalClosureᗮ :=
  ⟨spectralVal T, spectralVec T,
    norm_spectralVec_eq_one_or_zero hK hS,
    spectralVec_eq_zero_iff hK hS,
    fun _ _ h => inner_spectralVec_eq_zero_of_ne hK hS h,
    orthonormal_spectralVec_support hK hS,
    apply_spectralVec hK hS,
    antitone_abs_spectralVal hK hS,
    tendsto_spectralVal_zero hK hS,
    norm_sub_spectralPartialSum hK hS,
    tendsto_spectralPartialSum hK hS,
    ker_eq_orthogonal_topologicalClosure_span_spectralVec hK hS⟩

end CompactSelfAdjoint

/-! ### Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: on `ℂ`, the identity operator `id ℂ ℂ` is compact and positive, has
`spectralVal (id ℂ ℂ) 0 = 1`, and satisfies the bundled Hilbert–Schmidt spectral theorem. -/
example :
    IsCompactOperator (ContinuousLinearMap.id ℂ ℂ) ∧
      (ContinuousLinearMap.id ℂ ℂ).IsPositive ∧
      spectralVal (ContinuousLinearMap.id ℂ ℂ) 0 = 1 :=
  ⟨isCompactOperator_of_locallyCompactSpace_dom (ContinuousLinearMap.id ℂ ℂ),
    ContinuousLinearMap.isPositive_id,
    by
      rw [spectralVal_zero_eq_norm_of_isPositive
        (isCompactOperator_of_locallyCompactSpace_dom _) ContinuousLinearMap.isPositive_id]
      simp⟩

end Foundations.LibOp
