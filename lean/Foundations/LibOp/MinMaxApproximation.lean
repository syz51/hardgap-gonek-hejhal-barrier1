/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
/-
Foundations of `Lib-Op` (`standalone formalization`, Milestone M1):
Courant–Fischer / Allakhverdiev Min-Max Theorem, Finite-Rank Norm Density &
Ky Fan / Weyl Singular-Value Inequalities.

For compact operators between complex Hilbert spaces:
1. Defines `approximationNumber T k := sInf {‖T - F‖ | HasRankLe F k}` and
   `courantFischerMinMax T k := sInf {sSup {‖T x‖ | x ∈ V, ‖x‖ = 1} | dim Vᗮ ≤ k}`.
2. Proves the **Courant–Fischer / Allakhverdiev Min-Max Theorem**:
   `singularValue T k = approximationNumber T k = courantFischerMinMax T k`.
3. Proves **finite-rank norm density**: an operator `T : H₁ →L[ℂ] H₂` is compact iff it lies in
   the operator-norm closure of finite-rank operators (with exact optimal rank-`k` error `s_k(T)`).
4. Proves **Ky Fan & Weyl singular-value inequalities**:
   - `singularValue (A + B) (j + k) ≤ singularValue A j + singularValue B k`
   - `singularValue (A ∘L B) (j + k) ≤ singularValue A j * singularValue B k`
   - `|singularValue A k - singularValue B k| ≤ ‖A - B‖`
   - `singularValue (c • T) k = ‖c‖ * singularValue T k`.
-/
import Foundations.LibOp.SingularValues

set_option autoImplicit false

namespace Foundations.LibOp

open ContinuousLinearMap InnerProductSpace Filter Topology
open scoped InnerProduct

section MinMaxAndApproximation

variable {H₁ H₂ H₃ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
  [NormedAddCommGroup H₃] [InnerProductSpace ℂ H₃] [CompleteSpace H₃]

/-- The `k`-th approximation number `a_k(T) = inf {‖T - F‖ : rank(F) ≤ k}`. -/
noncomputable def approximationNumber (T : H₁ →L[ℂ] H₂) (k : ℕ) : ℝ :=
  sInf {r : ℝ | ∃ F : H₁ →L[ℂ] H₂, HasRankLe F k ∧ r = ‖T - F‖}

/-- `HasCodimLe V k` means `Vᗮ` is finite-dimensional with `finrank ℂ Vᗮ ≤ k`. -/
def HasCodimLe (V : Submodule ℂ H₁) (k : ℕ) : Prop :=
  FiniteDimensional ℂ (Vᗮ : Submodule ℂ H₁) ∧ Module.finrank ℂ (Vᗮ : Submodule ℂ H₁) ≤ k

/-- The restricted unit-sphere operator norm `sup {‖T x‖ : x ∈ V, ‖x‖ = 1}`. -/
noncomputable def restrictedSupNorm (T : H₁ →L[ℂ] H₂) (V : Submodule ℂ H₁) : ℝ :=
  sSup {r : ℝ | ∃ x : H₁, x ∈ V ∧ ‖x‖ = 1 ∧ r = ‖T x‖}

/-- The Courant–Fischer min-max number `inf_{dim Vᗮ ≤ k} sup_{x ∈ V, ‖x‖ = 1} ‖T x‖`. -/
noncomputable def courantFischerMinMax (T : H₁ →L[ℂ] H₂) (k : ℕ) : ℝ :=
  sInf {r : ℝ | ∃ V : Submodule ℂ H₁, HasCodimLe V k ∧ r = restrictedSupNorm T V}

omit [CompleteSpace H₁] [CompleteSpace H₂] in
theorem restrictedSupNorm_nonneg (T : H₁ →L[ℂ] H₂) (V : Submodule ℂ H₁) :
    0 ≤ restrictedSupNorm T V := by
  set S : Set ℝ := {r : ℝ | ∃ x : H₁, x ∈ V ∧ ‖x‖ = 1 ∧ r = ‖T x‖}
  by_cases hne : S.Nonempty
  · obtain ⟨r, x, _, _, rfl⟩ := hne
    have hbdd : BddAbove S := ⟨‖T‖, by
      rintro _ ⟨y, _, hy1, rfl⟩
      simpa [hy1] using T.le_opNorm y⟩
    exact (norm_nonneg (T x)).trans (le_csSup hbdd ⟨x, ‹_›, ‹_›, rfl⟩)
  · change 0 ≤ sSup S
    rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]

omit [CompleteSpace H₁] [CompleteSpace H₂] in
theorem norm_apply_le_restrictedSupNorm_mul (T : H₁ →L[ℂ] H₂) (V : Submodule ℂ H₁)
    {x : H₁} (hx : x ∈ V) :
    ‖T x‖ ≤ restrictedSupNorm T V * ‖x‖ := by
  by_cases hx0 : x = 0
  · simp [hx0]
  · have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    let y : H₁ := ((‖x‖⁻¹ : ℝ) : ℂ) • x
    have hyV : y ∈ V := V.smul_mem _ hx
    have hy1 : ‖y‖ = 1 := by
      simp only [y, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
      exact inv_mul_cancel₀ hpos.ne'
    have hbdd : BddAbove {r : ℝ | ∃ z : H₁, z ∈ V ∧ ‖z‖ = 1 ∧ r = ‖T z‖} :=
      ⟨‖T‖, by rintro _ ⟨z, _, hz1, rfl⟩; simpa [hz1] using T.le_opNorm z⟩
    have hTy_le : ‖T y‖ ≤ restrictedSupNorm T V := le_csSup hbdd ⟨y, hyV, hy1, rfl⟩
    have hTy_eq : ‖T y‖ = ‖x‖⁻¹ * ‖T x‖ := by
      simp [y, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
    rw [hTy_eq] at hTy_le
    calc ‖T x‖ = (‖x‖⁻¹ * ‖T x‖) * ‖x‖ := by field_simp [hpos.ne']
      _ ≤ restrictedSupNorm T V * ‖x‖ := mul_le_mul_of_nonneg_right hTy_le hpos.le

omit [CompleteSpace H₁] [CompleteSpace H₂] in
theorem norm_apply_le_restrictedSupNorm_mul_closure (T : H₁ →L[ℂ] H₂) (V : Submodule ℂ H₁)
    {x : H₁} (hx : x ∈ V.topologicalClosure) :
    ‖T x‖ ≤ restrictedSupNorm T V * ‖x‖ := by
  have hclosed : IsClosed {z : H₁ | ‖T z‖ ≤ restrictedSupNorm T V * ‖z‖} :=
    isClosed_le (continuous_norm.comp T.continuous)
      (continuous_const.mul continuous_norm)
  have hsub : (V : Set H₁) ⊆ {z : H₁ | ‖T z‖ ≤ restrictedSupNorm T V * ‖z‖} :=
    fun z hz => norm_apply_le_restrictedSupNorm_mul T V hz
  exact closure_minimal hsub hclosed hx

/-- If `HasRankLe F k`, then `ker F` has codimension `≤ k` (i.e., `finrank (ker F)ᗮ ≤ k`). -/
theorem hasCodimLe_ker_of_hasRankLe {F : H₁ →L[ℂ] H₂} {k : ℕ} (hF : HasRankLe F k) :
    HasCodimLe (LinearMap.ker F.toLinearMap) k := by
  have hadj := hF.adjoint
  have := hadj.1
  have hcl : (LinearMap.range (F†).toLinearMap).topologicalClosure =
      LinearMap.range (F†).toLinearMap :=
    (Submodule.isClosed_of_finiteDimensional _).submodule_topologicalClosure_eq
  have horth : (LinearMap.ker F.toLinearMap)ᗮ = LinearMap.range (F†).toLinearMap := by
    rw [F.orthogonal_ker, hcl]
  rw [HasCodimLe, horth]
  exact hadj

/-- **Allakhverdiev's Theorem:** for compact `T : H₁ →L[ℂ] H₂`,
`s_k(T) = inf {‖T - F‖ : rank(F) ≤ k}`. -/
theorem singularValue_eq_approximationNumber {T : H₁ →L[ℂ] H₂}
    (hK : IsCompactOperator T) (k : ℕ) :
    singularValue T k = approximationNumber T k := by
  set S : Set ℝ := {r : ℝ | ∃ F : H₁ →L[ℂ] H₂, HasRankLe F k ∧ r = ‖T - F‖}
  have hne : S.Nonempty :=
    ⟨‖T - schmidtPartialSum T k‖, schmidtPartialSum T k, hasRankLe_schmidtPartialSum T k, rfl⟩
  have hbdd : BddBelow S := ⟨0, by rintro _ ⟨F, _, rfl⟩; exact norm_nonneg _⟩
  apply le_antisymm
  · refine le_csInf hne ?_
    rintro _ ⟨F, hF, rfl⟩
    exact singularValue_le_norm_sub_of_hasRankLe hK hF
  · exact (csInf_le hbdd ⟨schmidtPartialSum T k, hasRankLe_schmidtPartialSum T k, rfl⟩).trans_eq
      (norm_sub_schmidtPartialSum hK k)

/-- Lower bound for Courant–Fischer: `s_k(T) ≤ sup_{x ∈ V, ‖x‖ = 1} ‖T x‖` for every `V` with
`dim Vᗮ ≤ k`. -/
theorem singularValue_le_restrictedSupNorm {T : H₁ →L[ℂ] H₂}
    (hK : IsCompactOperator T) {V : Submodule ℂ H₁} {k : ℕ} (hV : HasCodimLe V k) :
    singularValue T k ≤ restrictedSupNorm T V := by
  have := hV.1
  have : CompleteSpace (Vᗮ : Submodule ℂ H₁) := FiniteDimensional.completeSpace ℂ _
  let P : H₁ →L[ℂ] H₁ := Vᗮ.starProjection
  have hP_le : LinearMap.range P.toLinearMap ≤ Vᗮ := by
    rintro _ ⟨x, rfl⟩
    exact Submodule.starProjection_apply_mem Vᗮ x
  have hP_rank : HasRankLe P k :=
    ⟨Submodule.finiteDimensional_of_le hP_le, (Submodule.finrank_mono hP_le).trans hV.2⟩
  have hnorm_le : ‖T - T ∘L P‖ ≤ restrictedSupNorm T V := by
    refine ContinuousLinearMap.opNorm_le_bound _ (restrictedSupNorm_nonneg T V) fun x => ?_
    have hsub : (T - T ∘L P) x = T (x - P x) := by simp [map_sub]
    have hmem_cl : x - P x ∈ V.topologicalClosure := by
      have hmem : x - P x ∈ (Vᗮ)ᗮ := Submodule.sub_starProjection_mem_orthogonal x
      rwa [Submodule.orthogonal_orthogonal_eq_closure] at hmem
    have hnorm_proj : ‖x - P x‖ ≤ ‖x‖ := by
      have hsub_eq : x - P x = (Vᗮ)ᗮ.starProjection x :=
        (Submodule.starProjection_orthogonal_val (K := Vᗮ) x).symm
      rw [hsub_eq]
      exact Submodule.norm_starProjection_apply_le (Vᗮ)ᗮ x
    rw [hsub]
    exact (norm_apply_le_restrictedSupNorm_mul_closure T V hmem_cl).trans
      (mul_le_mul_of_nonneg_left hnorm_proj (restrictedSupNorm_nonneg T V))
  exact (singularValue_le_norm_sub_of_hasRankLe hK (hP_rank.comp_left T)).trans hnorm_le

/-- **Courant–Fischer Min-Max Theorem:** for compact `T : H₁ →L[ℂ] H₂`,
`s_k(T) = inf_{dim Vᗮ ≤ k} sup_{x ∈ V, ‖x‖ = 1} ‖T x‖`. -/
theorem singularValue_eq_courantFischerMinMax {T : H₁ →L[ℂ] H₂}
    (hK : IsCompactOperator T) (k : ℕ) :
    singularValue T k = courantFischerMinMax T k := by
  set M : Set ℝ := {r : ℝ | ∃ V : Submodule ℂ H₁, HasCodimLe V k ∧ r = restrictedSupNorm T V}
  have hcodim : HasCodimLe (LinearMap.ker (schmidtPartialSum T k).toLinearMap) k :=
    hasCodimLe_ker_of_hasRankLe (hasRankLe_schmidtPartialSum T k)
  have hne : M.Nonempty := ⟨restrictedSupNorm T _, _, hcodim, rfl⟩
  have hbdd : BddBelow M := ⟨0, by rintro _ ⟨V, _, rfl⟩; exact restrictedSupNorm_nonneg T V⟩
  apply le_antisymm
  · refine le_csInf hne ?_
    rintro _ ⟨V, hV, rfl⟩
    exact singularValue_le_restrictedSupNorm hK hV
  · have hsup_le : restrictedSupNorm T (LinearMap.ker (schmidtPartialSum T k).toLinearMap) ≤
        ‖T - schmidtPartialSum T k‖ := by
      set S : Set ℝ :=
        {r : ℝ | ∃ x : H₁, x ∈ LinearMap.ker (schmidtPartialSum T k).toLinearMap ∧ ‖x‖ = 1 ∧
          r = ‖T x‖}
      by_cases hSne : S.Nonempty
      · refine csSup_le hSne ?_
        rintro _ ⟨x, hxker, hx1, rfl⟩
        have hFx : schmidtPartialSum T k x = 0 := LinearMap.mem_ker.mp hxker
        have h1 := (T - schmidtPartialSum T k).le_opNorm x
        simpa [sub_apply, hFx, hx1] using h1
      · change sSup S ≤ ‖T - schmidtPartialSum T k‖
        rw [Set.not_nonempty_iff_eq_empty.mp hSne, Real.sSup_empty]
        exact norm_nonneg _
    exact (csInf_le hbdd ⟨_, hcodim, rfl⟩).trans
      (hsup_le.trans_eq (norm_sub_schmidtPartialSum hK k))

/-- **Combined Courant–Fischer / Allakhverdiev Min-Max Theorem:**
`s_k(T) = inf {‖T - F‖ : rank(F) ≤ k} = inf_{dim Vᗮ ≤ k} sup_{x ∈ V, ‖x‖ = 1} ‖T x‖`. -/
theorem courantFischer_allakhverdiev {T : H₁ →L[ℂ] H₂} (hK : IsCompactOperator T) (k : ℕ) :
    singularValue T k = approximationNumber T k ∧
      singularValue T k = courantFischerMinMax T k :=
  ⟨singularValue_eq_approximationNumber hK k, singularValue_eq_courantFischerMinMax hK k⟩

/-! ### Finite-Rank Norm Density -/

/-- Exact optimal finite-rank approximation witness: for every `k`, there exists `F` of rank `≤ k`
with `‖T - F‖ = s_k(T)`. -/
theorem exists_hasRankLe_norm_sub_eq_singularValue {T : H₁ →L[ℂ] H₂}
    (hK : IsCompactOperator T) (k : ℕ) :
    ∃ F : H₁ →L[ℂ] H₂, HasRankLe F k ∧ ‖T - F‖ = singularValue T k :=
  ⟨schmidtPartialSum T k, hasRankLe_schmidtPartialSum T k, norm_sub_schmidtPartialSum hK k⟩

/-- **Finite-rank norm approximation of compact operators:** every compact operator between complex
Hilbert spaces can be approximated arbitrarily closely in operator norm by finite-rank operators. -/
theorem exists_finiteRank_norm_sub_lt {T : H₁ →L[ℂ] H₂} (hK : IsCompactOperator T)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ F : H₁ →L[ℂ] H₂, (∃ k : ℕ, HasRankLe F k) ∧ ‖T - F‖ < ε := by
  have hlim := tendsto_singularValue_zero hK
  rw [Metric.tendsto_atTop] at hlim
  obtain ⟨N, hN⟩ := hlim ε hε
  refine ⟨schmidtPartialSum T N, ⟨N, hasRankLe_schmidtPartialSum T N⟩, ?_⟩
  rw [norm_sub_schmidtPartialSum hK N]
  have h1 := hN N le_rfl
  rwa [Real.dist_eq, sub_zero, abs_of_nonneg (singularValue_nonneg T N)] at h1

/-- **Compact = Norm-Closure of Finite-Rank Operators** on complex Hilbert spaces. -/
theorem isCompactOperator_iff_mem_closure_finiteRank (T : H₁ →L[ℂ] H₂) :
    IsCompactOperator T ↔ T ∈ closure {F : H₁ →L[ℂ] H₂ | ∃ k : ℕ, HasRankLe F k} := by
  constructor
  · intro hK
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨F, hF, hlt⟩ := exists_finiteRank_norm_sub_lt hK hε
    exact ⟨F, hF, by rwa [dist_eq_norm]⟩
  · intro hmem
    have hsub : {F : H₁ →L[ℂ] H₂ | ∃ k : ℕ, HasRankLe F k} ⊆
        {F : H₁ →L[ℂ] H₂ | IsCompactOperator F} := by
      rintro F ⟨k, hF⟩
      exact hF.isCompactOperator
    exact closure_minimal hsub isClosed_setOfPred_isCompactOperator hmem

/-! ### Ky Fan & Weyl Singular-Value Inequalities -/

/-- **Ky Fan Additive Inequality:** `s_{j+k}(A + B) ≤ s_j(A) + s_k(B)`. -/
theorem singularValue_add_le {A B : H₁ →L[ℂ] H₂}
    (hA : IsCompactOperator A) (hB : IsCompactOperator B) (j k : ℕ) :
    singularValue (A + B) (j + k) ≤ singularValue A j + singularValue B k := by
  have hAB : IsCompactOperator (A + B) := hA.add hB
  have hrank : HasRankLe (schmidtPartialSum A j + schmidtPartialSum B k) (j + k) :=
    (hasRankLe_schmidtPartialSum A j).add (hasRankLe_schmidtPartialSum B k)
  have hsub : (A + B) - (schmidtPartialSum A j + schmidtPartialSum B k) =
      (A - schmidtPartialSum A j) + (B - schmidtPartialSum B k) := by abel
  calc singularValue (A + B) (j + k)
      ≤ ‖(A + B) - (schmidtPartialSum A j + schmidtPartialSum B k)‖ :=
        singularValue_le_norm_sub_of_hasRankLe hAB hrank
    _ = ‖(A - schmidtPartialSum A j) + (B - schmidtPartialSum B k)‖ := by rw [hsub]
    _ ≤ ‖A - schmidtPartialSum A j‖ + ‖B - schmidtPartialSum B k‖ := norm_add_le _ _
    _ = singularValue A j + singularValue B k := by
        rw [norm_sub_schmidtPartialSum hA j, norm_sub_schmidtPartialSum hB k]

/-- **Ky Fan / Horn Multiplicative Inequality:** `s_{j+k}(A ∘L B) ≤ s_j(A) * s_k(B)`. -/
theorem singularValue_comp_mul_le {A : H₂ →L[ℂ] H₃} {B : H₁ →L[ℂ] H₂}
    (hA : IsCompactOperator A) (hB : IsCompactOperator B) (j k : ℕ) :
    singularValue (A ∘L B) (j + k) ≤ singularValue A j * singularValue B k := by
  have hAB : IsCompactOperator (A ∘L B) := by
    rw [ContinuousLinearMap.coe_comp]
    exact hB.clm_comp A
  let F : H₁ →L[ℂ] H₃ :=
    schmidtPartialSum A j ∘L B + (A - schmidtPartialSum A j) ∘L schmidtPartialSum B k
  have hrank : HasRankLe F (j + k) :=
    ((hasRankLe_schmidtPartialSum A j).comp_right B).add
      ((hasRankLe_schmidtPartialSum B k).comp_left (A - schmidtPartialSum A j))
  have hsub : A ∘L B - F = (A - schmidtPartialSum A j) ∘L (B - schmidtPartialSum B k) := by
    ext x
    simp [F]
    abel
  calc singularValue (A ∘L B) (j + k)
      ≤ ‖A ∘L B - F‖ := singularValue_le_norm_sub_of_hasRankLe hAB hrank
    _ = ‖(A - schmidtPartialSum A j) ∘L (B - schmidtPartialSum B k)‖ := by rw [hsub]
    _ ≤ ‖A - schmidtPartialSum A j‖ * ‖B - schmidtPartialSum B k‖ := opNorm_comp_le _ _
    _ = singularValue A j * singularValue B k := by
        rw [norm_sub_schmidtPartialSum hA j, norm_sub_schmidtPartialSum hB k]

/-- **Weyl Perturbation Stability:** `|s_k(A) - s_k(B)| ≤ ‖A - B‖`. -/
theorem abs_singularValue_sub_le_norm_sub {A B : H₁ →L[ℂ] H₂}
    (hA : IsCompactOperator A) (hB : IsCompactOperator B) (k : ℕ) :
    |singularValue A k - singularValue B k| ≤ ‖A - B‖ := by
  have hAB : IsCompactOperator (A - B) := hA.sub hB
  have hBA : IsCompactOperator (B - A) := hB.sub hA
  have h1 : singularValue A k ≤ ‖A - B‖ + singularValue B k := by
    have h := singularValue_add_le hAB hB 0 k
    rw [zero_add, sub_add_cancel, singularValue_zero_eq_norm hAB] at h
    exact h
  have h2 : singularValue B k ≤ ‖A - B‖ + singularValue A k := by
    have h := singularValue_add_le hBA hA 0 k
    rw [zero_add, sub_add_cancel, singularValue_zero_eq_norm hBA, norm_sub_rev] at h
    exact h
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- Scalar homogeneity of singular values: `s_k(c • T) = ‖c‖ * s_k(T)`. -/
theorem singularValue_smul {T : H₁ →L[ℂ] H₂} (hK : IsCompactOperator T) (c : ℂ) (k : ℕ) :
    singularValue (c • T) k = ‖c‖ * singularValue T k := by
  by_cases hc : c = 0
  · subst hc
    have h0 : singularValue (0 : H₁ →L[ℂ] H₂) k = 0 := by
      have hle : singularValue (0 : H₁ →L[ℂ] H₂) k ≤ ‖(0 : H₁ →L[ℂ] H₂) - 0‖ :=
        singularValue_le_norm_sub_of_hasRankLe isCompactOperator_zero (hasRankLe_zero k)
      simp only [sub_zero, norm_zero] at hle
      exact le_antisymm hle (singularValue_nonneg _ k)
    simpa using h0
  · apply le_antisymm
    · have h1 := singularValue_comp_le hK (c • ContinuousLinearMap.id ℂ H₂)
        (ContinuousLinearMap.id ℂ H₁) k
      have hcomp : (c • ContinuousLinearMap.id ℂ H₂) ∘L T ∘L ContinuousLinearMap.id ℂ H₁ = c • T := by
        ext x; simp
      rw [hcomp] at h1
      have hnorm : ‖c • ContinuousLinearMap.id ℂ H₂‖ * ‖ContinuousLinearMap.id ℂ H₁‖ ≤ ‖c‖ := by
        calc ‖c • ContinuousLinearMap.id ℂ H₂‖ * ‖ContinuousLinearMap.id ℂ H₁‖
            = ‖c‖ * ‖ContinuousLinearMap.id ℂ H₂‖ * ‖ContinuousLinearMap.id ℂ H₁‖ := by
                rw [norm_smul]
          _ ≤ ‖c‖ * 1 * 1 := by
                have hI1 : ‖ContinuousLinearMap.id ℂ H₁‖ ≤ 1 := norm_id_le
                have hI2 : ‖ContinuousLinearMap.id ℂ H₂‖ ≤ 1 := norm_id_le
                gcongr
          _ = ‖c‖ := by ring
      exact h1.trans (mul_le_mul_of_nonneg_right hnorm (singularValue_nonneg T k))
    · have hcK : IsCompactOperator (c • T : H₁ →L[ℂ] H₂) := by
        simpa using hK.smul c
      have h1 := singularValue_comp_le hcK (c⁻¹ • ContinuousLinearMap.id ℂ H₂)
        (ContinuousLinearMap.id ℂ H₁) k
      have hcomp : (c⁻¹ • ContinuousLinearMap.id ℂ H₂) ∘L (c • T) ∘L ContinuousLinearMap.id ℂ H₁ = T := by
        ext x; simp [smul_smul, mul_inv_cancel₀ hc]
      rw [hcomp] at h1
      have hnorm : ‖c⁻¹ • ContinuousLinearMap.id ℂ H₂‖ * ‖ContinuousLinearMap.id ℂ H₁‖ ≤ ‖c‖⁻¹ := by
        calc ‖c⁻¹ • ContinuousLinearMap.id ℂ H₂‖ * ‖ContinuousLinearMap.id ℂ H₁‖
            = ‖c‖⁻¹ * ‖ContinuousLinearMap.id ℂ H₂‖ * ‖ContinuousLinearMap.id ℂ H₁‖ := by
                rw [norm_smul, norm_inv]
          _ ≤ ‖c‖⁻¹ * 1 * 1 := by
                have hI1 : ‖ContinuousLinearMap.id ℂ H₁‖ ≤ 1 := norm_id_le
                have hI2 : ‖ContinuousLinearMap.id ℂ H₂‖ ≤ 1 := norm_id_le
                gcongr
          _ = ‖c‖⁻¹ := by ring
      have h2 := h1.trans (mul_le_mul_of_nonneg_right hnorm (singularValue_nonneg (c • T) k))
      have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
      calc ‖c‖ * singularValue T k
          ≤ ‖c‖ * (‖c‖⁻¹ * singularValue (c • T) k) := mul_le_mul_of_nonneg_left h2 hcpos.le
        _ = singularValue (c • T) k := by rw [← mul_assoc, mul_inv_cancel₀ hcpos.ne', one_mul]

end MinMaxAndApproximation

/-! ### Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: on `ℂ`, `id` satisfies the Courant–Fischer / Allakhverdiev identities
`approximationNumber id 0 = 1`, `courantFischerMinMax id 0 = 1`, and Weyl stability
`|s_0(2 • id) - s_0(id)| ≤ ‖2 • id - id‖ = 1`. -/
example :
    approximationNumber (ContinuousLinearMap.id ℂ ℂ) 0 = 1 ∧
      courantFischerMinMax (ContinuousLinearMap.id ℂ ℂ) 0 = 1 ∧
      |singularValue ((2 : ℂ) • ContinuousLinearMap.id ℂ ℂ) 0 -
        singularValue (ContinuousLinearMap.id ℂ ℂ) 0| ≤
          ‖(2 : ℂ) • ContinuousLinearMap.id ℂ ℂ - ContinuousLinearMap.id ℂ ℂ‖ := by
  have hK : IsCompactOperator (ContinuousLinearMap.id ℂ ℂ) :=
    isCompactOperator_of_locallyCompactSpace_dom _
  have h1 : singularValue (ContinuousLinearMap.id ℂ ℂ) 0 = 1 := by
    rw [singularValue_zero_eq_norm hK]; simp
  have hK2 : IsCompactOperator ((2 : ℂ) • ContinuousLinearMap.id ℂ ℂ) := by
    simpa using hK.smul (2 : ℂ)
  obtain ⟨hA, hC⟩ := courantFischer_allakhverdiev hK 0
  exact ⟨hA.symm.trans h1, hC.symm.trans h1,
    abs_singularValue_sub_le_norm_sub hK2 hK 0⟩

end Foundations.LibOp
