/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
/-
Foundations of `Lib-Op` (`standalone formalization`, Milestone M1):
Finite-Rank Continuous Linear Operators (`HasRankLe`) & Dimension-Counting Singular Lower Bound.

Provides the reusable finite-rank predicate `HasRankLe F k` (`FiniteDimensional ℂ (range F)` and
`finrank ℂ (range F) ≤ k`), closure under scalar multiplication, sums, compositions, and adjoints,
compactness of finite-rank operators, and the core dimension-counting lower bound
`lower_bound_of_orthonormal_singular`.
-/
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension

set_option autoImplicit false

namespace Foundations.LibOp

open ContinuousLinearMap InnerProductSpace
open scoped InnerProduct

section FiniteRankBasic

variable {H₀ H₁ H₂ H₃ : Type*}
  [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
  [NormedAddCommGroup H₃] [InnerProductSpace ℂ H₃]

/-- `HasRankLe F k` means `range F` is finite-dimensional with `finrank ℂ (range F) ≤ k`. -/
def HasRankLe (F : H₁ →L[ℂ] H₂) (k : ℕ) : Prop :=
  FiniteDimensional ℂ (LinearMap.range F.toLinearMap) ∧
    Module.finrank ℂ (LinearMap.range F.toLinearMap) ≤ k

theorem HasRankLe.mono {F : H₁ →L[ℂ] H₂} {j k : ℕ} (hF : HasRankLe F j) (hjk : j ≤ k) :
    HasRankLe F k :=
  ⟨hF.1, hF.2.trans hjk⟩

theorem hasRankLe_zero (k : ℕ) : HasRankLe (0 : H₁ →L[ℂ] H₂) k := by
  have hbot : LinearMap.range (0 : H₁ →L[ℂ] H₂).toLinearMap = ⊥ := LinearMap.range_zero
  rw [HasRankLe, hbot]
  exact ⟨inferInstance, by simp⟩

theorem hasRankLe_rankOne (y : H₂) (x : H₁) : HasRankLe (rankOne ℂ y x : H₁ →L[ℂ] H₂) 1 := by
  have hle : LinearMap.range (rankOne ℂ y x : H₁ →L[ℂ] H₂).toLinearMap ≤ Submodule.span ℂ {y} := by
    rintro _ ⟨z, rfl⟩
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton y))
  have : FiniteDimensional ℂ (Submodule.span ℂ ({y} : Set H₂)) :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_singleton y)
  have : FiniteDimensional ℂ (LinearMap.range (rankOne ℂ y x : H₁ →L[ℂ] H₂).toLinearMap) :=
    Submodule.finiteDimensional_of_le hle
  refine ⟨inferInstance, (Submodule.finrank_mono hle).trans ?_⟩
  simpa using (finrank_span_le_card ({y} : Set H₂))

theorem HasRankLe.smul {F : H₁ →L[ℂ] H₂} {k : ℕ} (hF : HasRankLe F k) (c : ℂ) :
    HasRankLe (c • F) k := by
  have hle : LinearMap.range (c • F).toLinearMap ≤ LinearMap.range F.toLinearMap := by
    rintro _ ⟨x, rfl⟩
    exact ⟨c • x, by simp [map_smul]⟩
  have := hF.1
  exact ⟨Submodule.finiteDimensional_of_le hle, (Submodule.finrank_mono hle).trans hF.2⟩

theorem HasRankLe.add {F G : H₁ →L[ℂ] H₂} {j k : ℕ} (hF : HasRankLe F j) (hG : HasRankLe G k) :
    HasRankLe (F + G) (j + k) := by
  set U : Submodule ℂ H₂ := LinearMap.range F.toLinearMap ⊔ LinearMap.range G.toLinearMap
  have hle : LinearMap.range (F + G).toLinearMap ≤ U := by
    rintro _ ⟨x, rfl⟩
    exact Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩
  have := hF.1
  have := hG.1
  have : FiniteDimensional ℂ U := inferInstance
  refine ⟨Submodule.finiteDimensional_of_le hle, ?_⟩
  calc Module.finrank ℂ (LinearMap.range (F + G).toLinearMap)
      ≤ Module.finrank ℂ U := Submodule.finrank_mono hle
    _ ≤ Module.finrank ℂ (LinearMap.range F.toLinearMap) +
          Module.finrank ℂ (LinearMap.range G.toLinearMap) := by
        linarith [Submodule.finrank_sup_add_finrank_inf_eq
          (LinearMap.range F.toLinearMap) (LinearMap.range G.toLinearMap)]
    _ ≤ j + k := Nat.add_le_add hF.2 hG.2

theorem hasRankLe_finset_sum_rankOne {ι : Type*} (s : Finset ι)
    (c : ι → ℂ) (v : ι → H₂) (u : ι → H₁) :
    HasRankLe (∑ i ∈ s, c i • rankOne ℂ (v i) (u i) : H₁ →L[ℂ] H₂) s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasRankLe_zero (H₁ := H₁) (H₂ := H₂) 0
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, add_comm]
    exact ih.add ((hasRankLe_rankOne (v a) (u a)).smul (c a))

theorem HasRankLe.comp_left {F : H₁ →L[ℂ] H₂} {k : ℕ} (hF : HasRankLe F k) (A : H₂ →L[ℂ] H₃) :
    HasRankLe (A ∘L F) k := by
  have hr : LinearMap.range (A ∘L F).toLinearMap =
      (LinearMap.range F.toLinearMap).map A.toLinearMap :=
    LinearMap.range_comp F.toLinearMap A.toLinearMap
  have := hF.1
  rw [HasRankLe, hr]
  exact ⟨inferInstance, (Submodule.finrank_map_le A.toLinearMap _).trans hF.2⟩

theorem HasRankLe.comp_right {F : H₁ →L[ℂ] H₂} {k : ℕ} (hF : HasRankLe F k) (B : H₀ →L[ℂ] H₁) :
    HasRankLe (F ∘L B) k := by
  have hle : LinearMap.range (F ∘L B).toLinearMap ≤ LinearMap.range F.toLinearMap := by
    rintro _ ⟨x, rfl⟩
    exact ⟨B x, rfl⟩
  have := hF.1
  exact ⟨Submodule.finiteDimensional_of_le hle, (Submodule.finrank_mono hle).trans hF.2⟩

/-- Every finite-rank continuous linear operator is compact. -/
theorem HasRankLe.isCompactOperator {F : H₁ →L[ℂ] H₂} {k : ℕ} (hF : HasRankLe F k) :
    IsCompactOperator F := by
  have := hF.1
  have : ProperSpace (LinearMap.range F.toLinearMap) := FiniteDimensional.proper_rclike ℂ _
  let G : H₁ →L[ℂ] LinearMap.range F.toLinearMap :=
    F.codRestrict (LinearMap.range F.toLinearMap) fun x => ⟨x, rfl⟩
  have hG : IsCompactOperator G := isCompactOperator_of_locallyCompactSpace_dom G
  have hcomp : (F : H₁ → H₂) = (LinearMap.range F.toLinearMap).subtypeL ∘ G := by
    ext x; rfl
  rw [hcomp]
  exact hG.clm_comp (LinearMap.range F.toLinearMap).subtypeL

/-- Parseval identity for a finite linear combination of orthonormal vectors. -/
theorem norm_sq_sum_smul_orthonormal {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {ι : Type*} [Fintype ι] {e : ι → E} (he : Orthonormal ℂ e) (c : ι → ℂ) :
    ‖∑ i : ι, c i • e i‖ ^ 2 = ∑ i : ι, ‖c i‖ ^ 2 := by
  classical
  have hinner : ⟪∑ i : ι, c i • e i, ∑ j : ι, c j • e j⟫_ℂ =
      ∑ i : ι, ((‖c i‖ ^ 2 : ℝ) : ℂ) := by
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum, Finset.sum_eq_single i]
    · rw [inner_smul_left, inner_smul_right, (orthonormal_iff_ite.mp he) i i]
      simp [RCLike.conj_mul]
    · intro j _ hji
      rw [inner_smul_left, inner_smul_right, (orthonormal_iff_ite.mp he) i j,
        ite_eq_right hji.symm, mul_zero, mul_zero]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hre := congrArg RCLike.re hinner
  have hself : RCLike.re ⟪∑ i : ι, c i • e i, ∑ j : ι, c j • e j⟫_ℂ =
      ‖∑ i : ι, c i • e i‖ ^ 2 := by
    simpa using (inner_self_eq_norm_sq (𝕜 := ℂ) (∑ i : ι, c i • e i))
  rw [hself] at hre
  simpa [map_sum, ← Complex.ofReal_pow, Complex.ofReal_re] using hre

/-- Key dimension-counting lower bound: if `{u_0, ..., u_k}` and `{v_0, ..., v_k}` are orthonormal
families with `T (u_i) = σ_i v_i` and `0 ≤ σ_k ≤ σ_i` for all `i ≤ k`, then `σ_k ≤ ‖T - F‖` for
every operator `F` of rank `≤ k`. -/
theorem lower_bound_of_orthonormal_singular {T F : H₁ →L[ℂ] H₂} {k : ℕ}
    (hF : HasRankLe F k) {σ : Fin (k + 1) → ℝ} {u : Fin (k + 1) → H₁} {v : Fin (k + 1) → H₂}
    (hu : Orthonormal ℂ u) (hv : Orthonormal ℂ v)
    (hT : ∀ i, T (u i) = (σ i : ℂ) • v i)
    (hσ : ∀ i, σ (Fin.last k) ≤ σ i) (hσ0 : 0 ≤ σ (Fin.last k)) :
    σ (Fin.last k) ≤ ‖T - F‖ := by
  let W : Submodule ℂ H₁ := Submodule.span ℂ (Set.range u)
  have hli : LinearIndependent ℂ u := hu.linearIndependent
  have : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ (Set.finite_range u)
  have hdimW : Module.finrank ℂ W = k + 1 := by
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  have := hF.1
  let φ : W →ₗ[ℂ] LinearMap.range F.toLinearMap :=
    (F.toLinearMap.comp W.subtype).codRestrict (LinearMap.range F.toLinearMap)
      fun w => ⟨w.1, rfl⟩
  have hker_pos : 0 < Module.finrank ℂ (LinearMap.ker φ) := by
    have hsum := LinearMap.finrank_range_add_finrank_ker φ
    have hrg : Module.finrank ℂ (LinearMap.range φ) ≤ Module.finrank ℂ (LinearMap.range F.toLinearMap) :=
      Submodule.finrank_le _
    have hFk : Module.finrank ℂ (LinearMap.range F.toLinearMap) ≤ k := hF.2
    omega
  have hker_ne_bot : LinearMap.ker φ ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hker_pos
    exact Nat.lt_irrefl 0 hker_pos
  obtain ⟨w, hwker, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne_bot
  have hFw : F w.1 = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hwker)
  have hw_ne : w.1 ≠ 0 := fun h => hw0 (Subtype.ext h)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp w.2
  have hnorm_w_sq : ‖w.1‖ ^ 2 = ∑ i : Fin (k + 1), ‖c i‖ ^ 2 := by
    rw [← hc, norm_sq_sum_smul_orthonormal hu c]
  have hTw : T w.1 = ∑ i : Fin (k + 1), (c i * (σ i : ℂ)) • v i := by
    rw [← hc, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, hT i, smul_smul]
  have hnorm_Tw_sq : ‖T w.1‖ ^ 2 = ∑ i : Fin (k + 1), σ i ^ 2 * ‖c i‖ ^ 2 := by
    rw [hTw, norm_sq_sum_smul_orthonormal hv (fun i => c i * (σ i : ℂ))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, mul_comm]
  have hsq_le : (σ (Fin.last k) * ‖w.1‖) ^ 2 ≤ ‖T w.1‖ ^ 2 := by
    rw [mul_pow, hnorm_w_sq, hnorm_Tw_sq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hsi : σ (Fin.last k) ^ 2 ≤ σ i ^ 2 := by nlinarith [hσ i, hσ0]
    exact mul_le_mul_of_nonneg_right hsi (sq_nonneg _)
  have hTw_ge : σ (Fin.last k) * ‖w.1‖ ≤ ‖T w.1‖ := by
    nlinarith [norm_nonneg (T w.1), mul_nonneg hσ0 (norm_nonneg w.1)]
  have hTw_le : ‖T w.1‖ ≤ ‖T - F‖ * ‖w.1‖ := by
    have h1 := (T - F).le_opNorm w.1
    simpa [sub_apply, hFw] using h1
  exact le_of_mul_le_mul_right (hTw_ge.trans hTw_le) (norm_pos_iff.mpr hw_ne)

end FiniteRankBasic

section FiniteRankAdjoint

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]

/-- The adjoint of a rank-`≤ k` operator also has rank `≤ k`. -/
theorem HasRankLe.adjoint {F : H₁ →L[ℂ] H₂} {k : ℕ} (hF : HasRankLe F k) :
    HasRankLe (F†) k := by
  have := hF.1
  let R := LinearMap.range F.toLinearMap
  let b := stdOrthonormalBasis ℂ R
  have hF_eq : F = ∑ i, rankOne ℂ (b i : H₂) ((F†) (b i : H₂)) := by
    ext x
    have hmem : F x ∈ R := ⟨x, rfl⟩
    have hrepr : (⟨F x, hmem⟩ : R) = ∑ i, ⟪b i, ⟨F x, hmem⟩⟫_ℂ • b i :=
      (b.sum_repr' ⟨F x, hmem⟩).symm
    have hval := congrArg Subtype.val hrepr
    simp only [Submodule.coe_sum, SetLike.val_smul, FunLike.coe_sum,
      Finset.sum_apply, rankOne_apply] at hval ⊢
    refine hval.trans (Finset.sum_congr rfl fun i _ => ?_)
    congr 1
    exact (adjoint_inner_left F x (b i : H₂)).symm
  have hFadj : F† = ∑ i, (1 : ℂ) • rankOne ℂ ((F†) (b i : H₂)) (b i : H₂) := by
    conv_lhs => rw [hF_eq]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [one_smul, InnerProductSpace.adjoint_rankOne]
  rw [hFadj]
  have hcard : (Finset.univ : Finset (Fin (Module.finrank ℂ R))).card = Module.finrank ℂ R := by
    simp
  have h := hasRankLe_finset_sum_rankOne (Finset.univ : Finset (Fin (Module.finrank ℂ R)))
    (fun _ => (1 : ℂ)) (fun i => (F†) (b i : H₂)) (fun i => (b i : H₂))
  rw [hcard] at h
  exact h.mono hF.2

end FiniteRankAdjoint

/-! ### Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: on `ℂ`, `rankOne ℂ 1 1` has rank `≤ 1`, is compact, and its adjoint has
rank `≤ 1`. -/
example :
    HasRankLe (rankOne ℂ (1 : ℂ) (1 : ℂ)) 1 ∧
      IsCompactOperator (rankOne ℂ (1 : ℂ) (1 : ℂ)) ∧
      HasRankLe ((rankOne ℂ (1 : ℂ) (1 : ℂ))†) 1 :=
  ⟨hasRankLe_rankOne 1 1, (hasRankLe_rankOne 1 1).isCompactOperator,
    (hasRankLe_rankOne 1 1).adjoint⟩

end Foundations.LibOp
