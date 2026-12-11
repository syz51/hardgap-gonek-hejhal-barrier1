/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
/-
Foundations of `Lib-Op` (`standalone formalization`, Milestone M2):
Ky Fan Maximum Principle, Ky Fan Additive Majorization & Karamata / Hardy–Littlewood–Pólya
Convex Majorization for Singular Values.

Provides the reusable singular-value majorization toolkit shared by `SchattenBasic`,
`NoncommutativeHolder`, and `Rotfeld`:
1. `singularValue_zero_op`, `singularValue_eq_zero_of_hasRankLe`, and exact Schmidt-remainder
   singular values `singularValue_sub_schmidtPartialSum`:
   `s_k(T - schmidtPartialSum T N) = s_{N + k}(T)`.
2. **Ky Fan Maximum Principle (`sum_norm_inner_le_kyFanNorm`):**
   for any compact `T : H₁ →L[ℂ] H₂` and orthonormal `x : Fin m → H₁`, `y : Fin m → H₂`,
   `∑_{i < m} ‖⟪y_i, T x_i⟫‖ ≤ ∑_{k < m} s_k(T)`.
3. **Ky Fan Additive Majorization (`kyFanNorm_add_le`):**
   `∑_{k < N} s_k(A + B) ≤ ∑_{k < N} s_k(A) + ∑_{k < N} s_k(B)`.
4. **Karamata / Hardy–Littlewood–Pólya Majorization (`sum_rpow_le_of_submajorizes`):**
   weak submajorization `∑_{k < m} a_k ≤ ∑_{k < m} b_k` implies `∑_{k < N} a_k^p ≤ ∑_{k < N} b_k^p`
   for all `1 ≤ p`.
-/
import Foundations.LibOp.MinMaxApproximation
import Mathlib.Analysis.MeanInequalities

set_option autoImplicit false

namespace Foundations.LibOp

open ContinuousLinearMap InnerProductSpace Filter Topology
open scoped InnerProduct

section KyFanCore

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]

/-- The Ky Fan `N`-norm `‖T‖_{(N)} := ∑_{k < N} s_k(T)`. -/
noncomputable def kyFanNorm (T : H₁ →L[ℂ] H₂) (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.range N, singularValue T k

/-- Singular values of the zero operator vanish identically. -/
@[simp]
theorem singularValue_zero_op (k : ℕ) :
    singularValue (0 : H₁ →L[ℂ] H₂) k = 0 := by
  have hle : singularValue (0 : H₁ →L[ℂ] H₂) k ≤ ‖(0 : H₁ →L[ℂ] H₂) - 0‖ :=
    singularValue_le_norm_sub_of_hasRankLe isCompactOperator_zero (hasRankLe_zero k)
  simp only [sub_zero, norm_zero] at hle
  exact le_antisymm hle (singularValue_nonneg _ k)

/-- For an operator of rank `≤ r`, all singular values with index `k ≥ r` vanish. -/
theorem singularValue_eq_zero_of_hasRankLe {F : H₁ →L[ℂ] H₂} {r k : ℕ}
    (hF : HasRankLe F r) (hrk : r ≤ k) :
    singularValue F k = 0 := by
  have hle : singularValue F k ≤ ‖F - F‖ :=
    singularValue_le_norm_sub_of_hasRankLe hF.isCompactOperator (hF.mono hrk)
  simp only [sub_self, norm_zero] at hle
  exact le_antisymm hle (singularValue_nonneg F k)

/-- **Exact singular values of the Schmidt remainder:**
`s_k(T - schmidtPartialSum T N) = s_{N + k}(T)` for every `N, k : ℕ`. -/
theorem singularValue_sub_schmidtPartialSum {T : H₁ →L[ℂ] H₂}
    (hK : IsCompactOperator T) (N k : ℕ) :
    singularValue (T - schmidtPartialSum T N) k = singularValue T (N + k) := by
  have hKrem : IsCompactOperator (T - schmidtPartialSum T N) :=
    hK.sub (hasRankLe_schmidtPartialSum T N).isCompactOperator
  let σ : ℕ → ℝ := fun j => singularValue T (N + j)
  let u : ℕ → H₁ := fun j => schmidtRightVec T (N + j)
  let v : ℕ → H₂ := fun j => schmidtLeftVec T (N + j)
  have hσ_nn : ∀ j, 0 ≤ σ j := fun j => singularValue_nonneg T (N + j)
  have hσ_anti : Antitone σ := fun a b hab =>
    antitone_singularValue hK (Nat.add_le_add_left hab N)
  have hu : Orthonormal ℂ (fun j : {j : ℕ // σ j ≠ 0} => u j.1) := by
    have hinj : Function.Injective (fun j : {j : ℕ // σ j ≠ 0} =>
        (⟨N + j.1, j.2⟩ : {n : ℕ // singularValue T n ≠ 0})) :=
      fun a b h => Subtype.ext (Nat.add_left_cancel (congrArg Subtype.val h))
    exact (orthonormal_schmidtRightVec_support hK).comp _ hinj
  have hv : Orthonormal ℂ (fun j : {j : ℕ // σ j ≠ 0} => v j.1) := by
    have hinj : Function.Injective (fun j : {j : ℕ // σ j ≠ 0} =>
        (⟨N + j.1, j.2⟩ : {n : ℕ // singularValue T n ≠ 0})) :=
      fun a b h => Subtype.ext (Nat.add_left_cancel (congrArg Subtype.val h))
    exact (orthonormal_schmidtLeftVec_support hK).comp _ hinj
  have hact : ∀ j, (T - schmidtPartialSum T N) (u j) = (σ j : ℂ) • v j := fun j => by
    have hP0 : schmidtPartialSum T N (u j) = 0 := by
      simp only [schmidtPartialSum, FunLike.coe_sum, Finset.sum_apply, smul_apply, rankOne_apply]
      refine Finset.sum_eq_zero fun i hi => ?_
      have hne : i ≠ N + j := by have := Finset.mem_range.mp hi; omega
      rw [inner_schmidtRightVec_eq_zero_of_ne hK hne, zero_smul, smul_zero]
    rw [sub_apply, hP0, sub_zero]
    exact apply_schmidtRightVec hK (N + j)
  have herr : ∀ j, ‖(T - schmidtPartialSum T N) -
      ∑ i ∈ Finset.range j, (σ i : ℂ) • rankOne ℂ (v i) (u i)‖ ≤ σ j := fun j => by
    have hsum : schmidtPartialSum T N +
        ∑ i ∈ Finset.range j, (σ i : ℂ) • rankOne ℂ (v i) (u i) =
        schmidtPartialSum T (N + j) := by
      simp only [schmidtPartialSum, σ, u, v]
      rw [Finset.sum_range_add]
    have hsub : (T - schmidtPartialSum T N) -
        ∑ i ∈ Finset.range j, (σ i : ℂ) • rankOne ℂ (v i) (u i) =
        T - schmidtPartialSum T (N + j) := by
      rw [sub_sub, hsum]
    rw [hsub, norm_sub_schmidtPartialSum hK (N + j)]
  exact singularValue_eq_of_schmidt hKrem hσ_nn hσ_anti hu hv hact herr k

/-- Helper: limit of a finite sum of convergent real sequences. -/
theorem tendsto_finset_sum_real {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {l : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (l i))) :
    Tendsto (fun n => ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Greedy bound: if `s : ℕ → ℝ` is antitone and nonnegative, `0 ≤ w n ≤ 1`, and
`∑_{n < M} w n ≤ m` with `m ≤ M`, then `∑_{n < M} s n * w n ≤ ∑_{n < m} s n`. -/
private lemma sum_mul_le_sum_of_antitone_weights {s w : ℕ → ℝ} {m M : ℕ}
    (hs_nn : ∀ n, 0 ≤ s n) (hs_anti : Antitone s)
    (hw_nn : ∀ n, 0 ≤ w n) (hw_le : ∀ n, w n ≤ 1)
    (hw_sum : ∑ n ∈ Finset.range M, w n ≤ m) (hmM : m ≤ M) :
    ∑ n ∈ Finset.range M, s n * w n ≤ ∑ n ∈ Finset.range m, s n := by
  have hsplit_s : ∑ n ∈ Finset.range M, s n * w n =
      (∑ n ∈ Finset.range m, s n * w n) + ∑ n ∈ Finset.Ico m M, s n * w n :=
    (Finset.sum_range_add_sum_Ico (fun n => s n * w n) hmM).symm
  have hsplit_w : ∑ n ∈ Finset.range M, w n =
      (∑ n ∈ Finset.range m, w n) + ∑ n ∈ Finset.Ico m M, w n :=
    (Finset.sum_range_add_sum_Ico w hmM).symm
  have h1 : s m * ∑ n ∈ Finset.range m, (1 - w n) ≤
      ∑ n ∈ Finset.range m, s n * (1 - w n) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn => ?_
    have hnm : n ≤ m := (Finset.mem_range.mp hn).le
    exact mul_le_mul_of_nonneg_right (hs_anti hnm) (sub_nonneg.mpr (hw_le n))
  have h2 : ∑ n ∈ Finset.Ico m M, s n * w n ≤ s m * ∑ n ∈ Finset.Ico m M, w n := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn => ?_
    have hmn : m ≤ n := (Finset.mem_Ico.mp hn).1
    exact mul_le_mul_of_nonneg_right (hs_anti hmn) (hw_nn n)
  have hsub : ∑ n ∈ Finset.range m, s n - ∑ n ∈ Finset.range m, s n * w n =
      ∑ n ∈ Finset.range m, s n * (1 - w n) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => by ring
  have hcard : ∑ n ∈ Finset.range m, (1 - w n) = (m : ℝ) - ∑ n ∈ Finset.range m, w n := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  have hdiff_nn : 0 ≤ s m * ((m : ℝ) - ∑ n ∈ Finset.range M, w n) :=
    mul_nonneg (hs_nn m) (sub_nonneg.mpr hw_sum)
  rw [hcard] at h1
  rw [hsplit_w] at hdiff_nn
  linarith [show s m * ((m : ℝ) - (∑ n ∈ Finset.range m, w n + ∑ n ∈ Finset.Ico m M, w n)) =
      s m * ((m : ℝ) - ∑ n ∈ Finset.range m, w n) - s m * ∑ n ∈ Finset.Ico m M, w n by ring]

/-- Finite Bessel bound for the right singular vectors `{u_n}` of a compact operator. -/
theorem sum_norm_inner_schmidtRightVec_le {T : H₁ →L[ℂ] H₂} (hK : IsCompactOperator T)
    (M : ℕ) (x : H₁) :
    ∑ n ∈ Finset.range M, ‖⟪schmidtRightVec T n, x⟫_ℂ‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  classical
  have hfilter : ∑ n ∈ Finset.range M, ‖⟪schmidtRightVec T n, x⟫_ℂ‖ ^ 2 =
      ∑ n ∈ (Finset.range M).filter (fun n => singularValue T n ≠ 0),
        ‖⟪schmidtRightVec T n, x⟫_ℂ‖ ^ 2 := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range M) (fun n => singularValue T n ≠ 0)]
    have h0 : ∑ n ∈ (Finset.range M).filter (fun n => ¬ singularValue T n ≠ 0),
        ‖⟪schmidtRightVec T n, x⟫_ℂ‖ ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun n hn => ?_
      have hs : singularValue T n = 0 := by simpa using (Finset.mem_filter.mp hn).2
      rw [(schmidtRightVec_eq_zero_iff hK n).mpr hs, inner_zero_left, norm_zero, zero_pow two_ne_zero]
    rw [h0, add_zero]
  have hsub_eq : ∑ n ∈ (Finset.range M).filter (fun n => singularValue T n ≠ 0),
        ‖⟪schmidtRightVec T n, x⟫_ℂ‖ ^ 2 =
      ∑ n ∈ (Finset.range M).subtype (fun n => singularValue T n ≠ 0),
        ‖⟪schmidtRightVec T n.1, x⟫_ℂ‖ ^ 2 := by
    refine Finset.sum_bij (fun n hn => ⟨n, (Finset.mem_filter.mp hn).2⟩)
      (fun n hn => Finset.mem_subtype.mpr (Finset.mem_filter.mp hn).1)
      (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun b hb => ⟨b.1, Finset.mem_filter.mpr ⟨Finset.mem_subtype.mp hb, b.2⟩, rfl⟩)
      (fun _ _ => rfl)
  rw [hfilter, hsub_eq]
  exact (orthonormal_schmidtRightVec_support hK).sum_inner_products_le x

/-- Finite Bessel bound for the left singular vectors `{v_n}` of a compact operator. -/
theorem sum_norm_inner_schmidtLeftVec_le {T : H₁ →L[ℂ] H₂} (hK : IsCompactOperator T)
    (M : ℕ) (y : H₂) :
    ∑ n ∈ Finset.range M, ‖⟪y, schmidtLeftVec T n⟫_ℂ‖ ^ 2 ≤ ‖y‖ ^ 2 := by
  classical
  have hconj : ∑ n ∈ Finset.range M, ‖⟪y, schmidtLeftVec T n⟫_ℂ‖ ^ 2 =
      ∑ n ∈ Finset.range M, ‖⟪schmidtLeftVec T n, y⟫_ℂ‖ ^ 2 := by
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [← inner_conj_symm, RCLike.norm_conj]
  rw [hconj]
  have hfilter : ∑ n ∈ Finset.range M, ‖⟪schmidtLeftVec T n, y⟫_ℂ‖ ^ 2 =
      ∑ n ∈ (Finset.range M).filter (fun n => singularValue T n ≠ 0),
        ‖⟪schmidtLeftVec T n, y⟫_ℂ‖ ^ 2 := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range M) (fun n => singularValue T n ≠ 0)]
    have h0 : ∑ n ∈ (Finset.range M).filter (fun n => ¬ singularValue T n ≠ 0),
        ‖⟪schmidtLeftVec T n, y⟫_ℂ‖ ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun n hn => ?_
      have hs : singularValue T n = 0 := by simpa using (Finset.mem_filter.mp hn).2
      rw [(schmidtLeftVec_eq_zero_iff hK n).mpr hs, inner_zero_left, norm_zero, zero_pow two_ne_zero]
    rw [h0, add_zero]
  have hsub_eq : ∑ n ∈ (Finset.range M).filter (fun n => singularValue T n ≠ 0),
        ‖⟪schmidtLeftVec T n, y⟫_ℂ‖ ^ 2 =
      ∑ n ∈ (Finset.range M).subtype (fun n => singularValue T n ≠ 0),
        ‖⟪schmidtLeftVec T n.1, y⟫_ℂ‖ ^ 2 := by
    refine Finset.sum_bij (fun n hn => ⟨n, (Finset.mem_filter.mp hn).2⟩)
      (fun n hn => Finset.mem_subtype.mpr (Finset.mem_filter.mp hn).1)
      (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun b hb => ⟨b.1, Finset.mem_filter.mpr ⟨Finset.mem_subtype.mp hb, b.2⟩, rfl⟩)
      (fun _ _ => rfl)
  rw [hfilter, hsub_eq]
  exact (orthonormal_schmidtLeftVec_support hK).sum_inner_products_le y

/-- **Ky Fan Maximum Principle:** for any compact `T : H₁ →L[ℂ] H₂` and any orthonormal families
`x : Fin m → H₁`, `y : Fin m → H₂`, `∑_{i < m} ‖⟪y_i, T x_i⟫‖ ≤ ∑_{k < m} s_k(T)`. -/
theorem sum_norm_inner_le_kyFanNorm {T : H₁ →L[ℂ] H₂} (hK : IsCompactOperator T)
    {m : ℕ} {x : Fin m → H₁} {y : Fin m → H₂}
    (hx : Orthonormal ℂ x) (hy : Orthonormal ℂ y) :
    ∑ i : Fin m, ‖⟪y i, T (x i)⟫_ℂ‖ ≤ kyFanNorm T m := by
  have hM_bound : ∀ M : ℕ, m ≤ M →
      ∑ i : Fin m, ‖⟪y i, schmidtPartialSum T M (x i)⟫_ℂ‖ ≤ kyFanNorm T m := by
    intro M hmM
    let w : ℕ → ℝ := fun n =>
      (1 / 2 : ℝ) * ∑ i : Fin m,
        (‖⟪schmidtRightVec T n, x i⟫_ℂ‖ ^ 2 + ‖⟪y i, schmidtLeftVec T n⟫_ℂ‖ ^ 2)
    have hstep1 : ∑ i : Fin m, ‖⟪y i, schmidtPartialSum T M (x i)⟫_ℂ‖ ≤
        ∑ n ∈ Finset.range M, singularValue T n * w n := by
      have hterm : ∀ i : Fin m, ‖⟪y i, schmidtPartialSum T M (x i)⟫_ℂ‖ ≤
          ∑ n ∈ Finset.range M, singularValue T n *
            ((1 / 2 : ℝ) * (‖⟪schmidtRightVec T n, x i⟫_ℂ‖ ^ 2 +
              ‖⟪y i, schmidtLeftVec T n⟫_ℂ‖ ^ 2)) := fun i => by
        simp only [schmidtPartialSum, FunLike.coe_sum, Finset.sum_apply, smul_apply,
          rankOne_apply, inner_sum, inner_smul_right]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
        rw [norm_mul, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (singularValue_nonneg T n)]
        refine mul_le_mul_of_nonneg_left ?_ (singularValue_nonneg T n)
        have hsq : 0 ≤ (‖⟪schmidtRightVec T n, x i⟫_ℂ‖ - ‖⟪y i, schmidtLeftVec T n⟫_ℂ‖) ^ 2 :=
          sq_nonneg _
        nlinarith
      calc ∑ i : Fin m, ‖⟪y i, schmidtPartialSum T M (x i)⟫_ℂ‖
          ≤ ∑ i : Fin m, ∑ n ∈ Finset.range M, singularValue T n *
              ((1 / 2 : ℝ) * (‖⟪schmidtRightVec T n, x i⟫_ℂ‖ ^ 2 +
                ‖⟪y i, schmidtLeftVec T n⟫_ℂ‖ ^ 2)) :=
            Finset.sum_le_sum fun i _ => hterm i
        _ = ∑ n ∈ Finset.range M, ∑ i : Fin m, singularValue T n *
              ((1 / 2 : ℝ) * (‖⟪schmidtRightVec T n, x i⟫_ℂ‖ ^ 2 +
                ‖⟪y i, schmidtLeftVec T n⟫_ℂ‖ ^ 2)) := Finset.sum_comm
        _ = ∑ n ∈ Finset.range M, singularValue T n * w n := by
            refine Finset.sum_congr rfl fun n _ => ?_
            simp only [w, ← Finset.mul_sum]
    have hw_nn : ∀ n, 0 ≤ w n := fun n =>
      mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => by positivity)
    have hw_le : ∀ n, w n ≤ 1 := fun n => by
      have hu_norm : ‖schmidtRightVec T n‖ ≤ 1 := by
        by_cases hs : singularValue T n = 0
        · rw [(schmidtRightVec_eq_zero_iff hK n).mpr hs, norm_zero]; norm_num
        · rw [norm_schmidtRightVec_of_ne_zero hK hs]
      have hv_norm : ‖schmidtLeftVec T n‖ ≤ 1 := by
        by_cases hs : singularValue T n = 0
        · rw [(schmidtLeftVec_eq_zero_iff hK n).mpr hs, norm_zero]; norm_num
        · rw [norm_schmidtLeftVec_of_ne_zero hK hs]
      have hbx : ∑ i : Fin m, ‖⟪schmidtRightVec T n, x i⟫_ℂ‖ ^ 2 ≤ 1 := by
        have h1 : ∑ i : Fin m, ‖⟪schmidtRightVec T n, x i⟫_ℂ‖ ^ 2 =
            ∑ i ∈ (Finset.univ : Finset (Fin m)), ‖⟪x i, schmidtRightVec T n⟫_ℂ‖ ^ 2 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← inner_conj_symm, RCLike.norm_conj]
        rw [h1]
        exact (hx.sum_inner_products_le (schmidtRightVec T n)).trans
          (by nlinarith [norm_nonneg (schmidtRightVec T n)])
      have hby : ∑ i : Fin m, ‖⟪y i, schmidtLeftVec T n⟫_ℂ‖ ^ 2 ≤ 1 :=
        (hy.sum_inner_products_le (schmidtLeftVec T n)).trans
          (by nlinarith [norm_nonneg (schmidtLeftVec T n)])
      dsimp only [w]
      rw [Finset.sum_add_distrib]
      linarith
    have hw_sum : ∑ n ∈ Finset.range M, w n ≤ m := by
      calc ∑ n ∈ Finset.range M, w n
          = (1 / 2 : ℝ) * ∑ i : Fin m,
              ((∑ n ∈ Finset.range M, ‖⟪schmidtRightVec T n, x i⟫_ℂ‖ ^ 2) +
                (∑ n ∈ Finset.range M, ‖⟪y i, schmidtLeftVec T n⟫_ℂ‖ ^ 2)) := by
            dsimp only [w]
            rw [← Finset.mul_sum, Finset.sum_comm]
            congr 1
            refine Finset.sum_congr rfl fun i _ => Finset.sum_add_distrib
        _ ≤ (1 / 2 : ℝ) * ∑ _i : Fin m, ((1 : ℝ) + 1) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => add_le_add ?_ ?_)
              (by norm_num)
            · exact (sum_norm_inner_schmidtRightVec_le hK M (x i)).trans (by rw [hx.1 i]; norm_num)
            · exact (sum_norm_inner_schmidtLeftVec_le hK M (y i)).trans (by rw [hy.1 i]; norm_num)
        _ = m := by simp; ring
    exact hstep1.trans (sum_mul_le_sum_of_antitone_weights
      (singularValue_nonneg T) (antitone_singularValue hK) hw_nn hw_le hw_sum hmM)
  have hlim : Tendsto (fun M => ∑ i : Fin m, ‖⟪y i, schmidtPartialSum T M (x i)⟫_ℂ‖)
      atTop (𝓝 (∑ i : Fin m, ‖⟪y i, T (x i)⟫_ℂ‖)) := by
    refine tendsto_finset_sum_real Finset.univ fun i _ => ?_
    have happly : Tendsto (fun M => schmidtPartialSum T M (x i)) atTop (𝓝 (T (x i))) :=
      ((ContinuousLinearMap.apply ℂ H₂ (x i)).continuous.tendsto T).comp (tendsto_schmidtPartialSum hK)
    exact ((continuous_const.inner continuous_id).norm.tendsto (T (x i))).comp happly
  exact le_of_tendsto hlim (eventually_atTop.mpr ⟨m, hM_bound⟩)

/-- **Ky Fan Additive Majorization:** for all compact `A, B : H₁ →L[ℂ] H₂` and all `N : ℕ`,
`∑_{k < N} s_k(A + B) ≤ ∑_{k < N} s_k(A) + ∑_{k < N} s_k(B)`. -/
theorem kyFanNorm_add_le {A B : H₁ →L[ℂ] H₂}
    (hA : IsCompactOperator A) (hB : IsCompactOperator B) (N : ℕ) :
    kyFanNorm (A + B) N ≤ kyFanNorm A N + kyFanNorm B N := by
  classical
  have hAB : IsCompactOperator (A + B) := hA.add hB
  let S : Finset ℕ := (Finset.range N).filter (fun k => singularValue (A + B) k ≠ 0)
  let m : ℕ := S.card
  have hmN : m ≤ N := (Finset.card_filter_le _ _).trans_eq (Finset.card_range N)
  have hS_eq : S = Finset.range m := by
    have hdown : ∀ k < N, singularValue (A + B) k ≠ 0 → ∀ j ≤ k, singularValue (A + B) j ≠ 0 := by
      intro k _ hk j hjk hj0
      have hle := antitone_singularValue hAB hjk
      rw [hj0] at hle
      exact hk (le_antisymm hle (singularValue_nonneg _ k))
    ext k
    simp only [Finset.mem_range, S, Finset.mem_filter]
    by_cases hmem : k < N ∧ singularValue (A + B) k ≠ 0
    · refine ⟨fun _ => ?_, fun _ => hmem⟩
      have hsub : Finset.range (k + 1) ⊆ S := fun j hj => by
        have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt_of_le_of_lt hjk hmem.1),
          hdown k hmem.1 hmem.2 j hjk⟩
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_range] at hcard
      exact hcard
    · refine ⟨fun h => absurd h hmem, fun hkm => ?_⟩
      by_contra hnot
      have hsub : S ⊆ Finset.range k := fun j hj => by
        obtain ⟨hjN, hjne⟩ := Finset.mem_filter.mp hj
        rw [Finset.mem_range] at hjN ⊢
        by_contra hkj
        have hle : k ≤ j := Nat.le_of_not_lt hkj
        exact hnot ⟨lt_of_le_of_lt hle hjN, hdown j hjN hjne k hle⟩
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_range] at hcard
      omega
  have hpos : ∀ i : Fin m, singularValue (A + B) i.1 ≠ 0 := fun i => by
    have hi : i.1 ∈ S := by rw [hS_eq]; exact Finset.mem_range.mpr i.2
    exact (Finset.mem_filter.mp hi).2
  have hu : Orthonormal ℂ (fun i : Fin m => schmidtRightVec (A + B) i.1) := by
    have hinj : Function.Injective (fun i : Fin m =>
        (⟨i.1, hpos i⟩ : {n : ℕ // singularValue (A + B) n ≠ 0})) :=
      fun a b h => Fin.ext (congrArg Subtype.val h)
    exact (orthonormal_schmidtRightVec_support hAB).comp _ hinj
  have hv : Orthonormal ℂ (fun i : Fin m => schmidtLeftVec (A + B) i.1) := by
    have hinj : Function.Injective (fun i : Fin m =>
        (⟨i.1, hpos i⟩ : {n : ℕ // singularValue (A + B) n ≠ 0})) :=
      fun a b h => Fin.ext (congrArg Subtype.val h)
    exact (orthonormal_schmidtLeftVec_support hAB).comp _ hinj
  have hsum_AB : kyFanNorm (A + B) N =
      ∑ i : Fin m, ‖⟪schmidtLeftVec (A + B) i.1, (A + B) (schmidtRightVec (A + B) i.1)⟫_ℂ‖ := by
    have h1 : kyFanNorm (A + B) N = ∑ k ∈ S, singularValue (A + B) k := by
      unfold kyFanNorm
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.range N)
        (fun k => singularValue (A + B) k ≠ 0)]
      have h0 : ∑ k ∈ (Finset.range N).filter (fun k => ¬ singularValue (A + B) k ≠ 0),
          singularValue (A + B) k = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        simpa using (Finset.mem_filter.mp hk).2
      rw [h0, add_zero]
    rw [h1, hS_eq, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [apply_schmidtRightVec hAB i.1, inner_smul_right,
      inner_self_eq_norm_sq_to_K, norm_schmidtLeftVec_of_ne_zero hAB (hpos i)]
    simp [Real.norm_of_nonneg (singularValue_nonneg (A + B) i.1)]
  have hmono_A : kyFanNorm A m ≤ kyFanNorm A N :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmN)
      fun k _ _ => singularValue_nonneg A k
  have hmono_B : kyFanNorm B m ≤ kyFanNorm B N :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmN)
      fun k _ _ => singularValue_nonneg B k
  calc kyFanNorm (A + B) N
      = ∑ i : Fin m, ‖⟪schmidtLeftVec (A + B) i.1,
          (A + B) (schmidtRightVec (A + B) i.1)⟫_ℂ‖ := hsum_AB
    _ ≤ ∑ i : Fin m, (‖⟪schmidtLeftVec (A + B) i.1, A (schmidtRightVec (A + B) i.1)⟫_ℂ‖ +
          ‖⟪schmidtLeftVec (A + B) i.1, B (schmidtRightVec (A + B) i.1)⟫_ℂ‖) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [add_apply, inner_add_right]
        exact norm_add_le _ _
    _ = (∑ i : Fin m, ‖⟪schmidtLeftVec (A + B) i.1, A (schmidtRightVec (A + B) i.1)⟫_ℂ‖) +
          (∑ i : Fin m, ‖⟪schmidtLeftVec (A + B) i.1, B (schmidtRightVec (A + B) i.1)⟫_ℂ‖) :=
        Finset.sum_add_distrib
    _ ≤ kyFanNorm A m + kyFanNorm B m :=
        add_le_add (sum_norm_inner_le_kyFanNorm hA hu hv) (sum_norm_inner_le_kyFanNorm hB hu hv)
    _ ≤ kyFanNorm A N + kyFanNorm B N := add_le_add hmono_A hmono_B

/-! ### Karamata / Hardy–Littlewood–Pólya Majorization -/

private lemma rpow_sub_rpow_le {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 1 ≤ p) :
    a ^ p - b ^ p ≤ p * a ^ (p - 1) * (a - b) := by
  rcases eq_or_lt_of_le hp with rfl | hpgt
  · simp
  · have hp0 : 0 < p := by linarith
    let q : ℝ := p / (p - 1)
    have hpq : p.HolderConjugate q := by
      rw [Real.holderConjugate_iff]
      refine ⟨hpgt, ?_⟩
      dsimp only [q]
      have hne : p - 1 ≠ 0 := by linarith
      field_simp
      ring
    have hq_mul : (p - 1) * q = p := by
      dsimp only [q]
      have hne : p - 1 ≠ 0 := by linarith
      field_simp
    have hy := Real.young_inequality_of_nonneg hb (Real.rpow_nonneg ha (p - 1)) hpq
    rw [← Real.rpow_mul ha, hq_mul] at hy
    have hy' : p * (b * a ^ (p - 1)) ≤ b ^ p + (p - 1) * a ^ p := by
      have h1 := mul_le_mul_of_nonneg_left hy hp0.le
      have hdiv : p * (b ^ p / p + a ^ p / q) = b ^ p + (p - 1) * a ^ p := by
        dsimp only [q]
        have hne : p - 1 ≠ 0 := by linarith
        field_simp
      linarith
    have ha_pow : a ^ (p - 1) * a = a ^ p := by
      by_cases ha0 : a = 0
      · subst ha0
        rw [Real.zero_rpow (by linarith), Real.zero_rpow (by linarith), mul_zero]
      · rw [← Real.rpow_add_one ha0, sub_add_cancel]
    nlinarith [ha_pow]

private lemma sum_mul_nonpos_of_antitone_of_partial_sum_nonpos {d : ℕ → ℝ} {N : ℕ} :
    ∀ (f : ℕ → ℝ), (∀ k, 0 ≤ f k) → Antitone f →
      (∀ m ≤ N, ∑ k ∈ Finset.range m, d k ≤ 0) →
      ∑ k ∈ Finset.range N, f k * d k ≤ 0 := by
  induction N with
  | zero => intro _ _ _ _; simp
  | succ r ih =>
    intro f hf_nn hf_anti hDr
    have hs : ∑ k ∈ Finset.range (r + 1), f k * d k =
        f r * (∑ k ∈ Finset.range (r + 1), d k) +
          ∑ k ∈ Finset.range r, max (f k - f r) 0 * d k := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add, Finset.mul_sum]
      have heq : ∑ k ∈ Finset.range r, max (f k - f r) 0 * d k =
          (∑ k ∈ Finset.range r, f k * d k) - ∑ k ∈ Finset.range r, f r * d k := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [max_eq_left (sub_nonneg.mpr (hf_anti (Finset.mem_range.mp hk).le))]
        ring
      linarith
    rw [hs]
    refine add_nonpos (mul_nonpos_of_nonneg_of_nonpos (hf_nn r) (hDr (r + 1) le_rfl)) ?_
    exact ih (fun k => max (f k - f r) 0) (fun _ => le_max_right _ _)
      (fun i j hij => max_le_max_right 0 (sub_le_sub_right (hf_anti hij) (f r)))
      (fun m hm => hDr m (hm.trans (Nat.le_succ r)))

/-- **Karamata / Hardy–Littlewood–Pólya Majorization (`t ↦ t^p`, `1 ≤ p`):**
If `a, b : ℕ → ℝ` are nonnegative with `a` antitone and `∑_{k < m} a_k ≤ ∑_{k < m} b_k` for all
`m ≤ N`, then `∑_{k < N} a_k^p ≤ ∑_{k < N} b_k^p`. -/
theorem sum_rpow_le_of_submajorizes {a b : ℕ → ℝ} {p : ℝ} (hp : 1 ≤ p) {N : ℕ}
    (ha_nn : ∀ k, 0 ≤ a k) (hb_nn : ∀ k, 0 ≤ b k) (ha_anti : Antitone a)
    (hmaj : ∀ m ≤ N, ∑ k ∈ Finset.range m, a k ≤ ∑ k ∈ Finset.range m, b k) :
    ∑ k ∈ Finset.range N, a k ^ p ≤ ∑ k ∈ Finset.range N, b k ^ p := by
  have hsub : ∑ k ∈ Finset.range N, a k ^ p - ∑ k ∈ Finset.range N, b k ^ p ≤ 0 := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.sum_le_sum fun k _ => rpow_sub_rpow_le (ha_nn k) (hb_nn k) hp).trans ?_
    refine sum_mul_nonpos_of_antitone_of_partial_sum_nonpos
      (d := fun k => a k - b k) (fun k => p * a k ^ (p - 1))
      (fun k => mul_nonneg (by linarith) (Real.rpow_nonneg (ha_nn k) _))
      (fun i j hij => mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (ha_nn j) (ha_anti hij) (sub_nonneg.mpr hp)) (by linarith))
      (fun m hm => by
        rw [Finset.sum_sub_distrib]
        exact sub_nonpos.mpr (hmaj m hm))
  linarith

end KyFanCore

/-! ### Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: on `ℂ`, `kyFanNorm (id + id) 1 ≤ kyFanNorm id 1 + kyFanNorm id 1`. -/
example :
    kyFanNorm (ContinuousLinearMap.id ℂ ℂ + ContinuousLinearMap.id ℂ ℂ) 1 ≤
      kyFanNorm (ContinuousLinearMap.id ℂ ℂ) 1 + kyFanNorm (ContinuousLinearMap.id ℂ ℂ) 1 :=
  kyFanNorm_add_le (isCompactOperator_of_locallyCompactSpace_dom _)
    (isCompactOperator_of_locallyCompactSpace_dom _) 1

end Foundations.LibOp
