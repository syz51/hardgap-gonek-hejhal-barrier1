/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
/-
Foundations of `Lib-Op` (`standalone formalization`, Milestone M2):
Compact Positive Fractional Powers `|T|^r` (`r > 0`), `S_2 · S_2 → S_1` Product Bound
& `S_1 = S_2 · S_2` Factorization Theorem.

For compact operators `T : H₁ →L[ℂ] H₂` between complex Hilbert spaces:
1. Defines `IsTraceClass T := IsSchatten 1 T` and `traceNorm T := schattenNorm 1 T`.
2. Constructs `absPowerOp T r : H₁ →L[ℂ] H₁` (`r > 0`) as the operator-norm limit of
   `∑_{k < N} s_k(T)^r ⟨u_k, ·⟩ u_k`, proving compactness, positivity,
   `s_k(absPowerOp T r) = s_k(T)^r`, `absPowerOp T r ∘L absPowerOp T s = absPowerOp T (r + s)`,
   and `absPowerOp T 1 = absOp T`.
3. Proves the **`S_2 · S_2 → S_1` product theorem** (`‖A ∘L B‖_1 ≤ ‖A‖_2 * ‖B‖_2`) and the
   **`S_1 = S_2 · S_2` factorization theorem** (`T ∈ S_1 ↔ ∃ A B ∈ S_2, T = A ∘L B`).
-/
import Foundations.LibOp.HilbertSchmidt

set_option autoImplicit false

namespace Foundations.LibOp

open ContinuousLinearMap InnerProductSpace Filter Topology
open scoped InnerProduct

section CompactPowersCore

variable {H₀ H₁ H₂ H₃ : Type*}
  [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
  [NormedAddCommGroup H₃] [InnerProductSpace ℂ H₃] [CompleteSpace H₃]

/-- `IsTraceClass T` holds when `T : H₁ →L[ℂ] H₂` belongs to the Schatten class `S_1`. -/
def IsTraceClass (T : H₁ →L[ℂ] H₂) : Prop :=
  IsSchatten 1 T

/-- The trace norm `‖T‖_1 := schattenNorm 1 T`. -/
noncomputable def traceNorm (T : H₁ →L[ℂ] H₂) : ℝ :=
  schattenNorm 1 T

theorem isTraceClass_iff_isSchatten_one (T : H₁ →L[ℂ] H₂) :
    IsTraceClass T ↔ IsSchatten 1 T := Iff.rfl

theorem traceNorm_eq_tsum_singularValue (T : H₁ →L[ℂ] H₂) :
    traceNorm T = ∑' n : ℕ, singularValue T n := by
  simp [traceNorm, schattenNorm]

theorem traceNorm_nonneg (T : H₁ →L[ℂ] H₂) : 0 ≤ traceNorm T :=
  schattenNorm_nonneg 1 T

theorem norm_le_traceNorm {T : H₁ →L[ℂ] H₂} (hT : IsTraceClass T) : ‖T‖ ≤ traceNorm T :=
  norm_le_schattenNorm zero_lt_one hT

theorem isTraceClass_zero : IsTraceClass (0 : H₁ →L[ℂ] H₂) := isSchatten_zero zero_lt_one
theorem traceNorm_zero : traceNorm (0 : H₁ →L[ℂ] H₂) = 0 := schattenNorm_zero zero_lt_one
theorem IsTraceClass.add {S T : H₁ →L[ℂ] H₂} (hS : IsTraceClass S) (hT : IsTraceClass T) :
    IsTraceClass (S + T) := IsSchatten.add le_rfl hS hT
theorem IsTraceClass.sub {S T : H₁ →L[ℂ] H₂} (hS : IsTraceClass S) (hT : IsTraceClass T) :
    IsTraceClass (S - T) := IsSchatten.sub le_rfl hS hT
theorem IsTraceClass.neg {T : H₁ →L[ℂ] H₂} (hT : IsTraceClass T) :
    IsTraceClass (-T) := IsSchatten.neg hT
theorem IsTraceClass.smul {T : H₁ →L[ℂ] H₂} (hT : IsTraceClass T) (c : ℂ) :
    IsTraceClass (c • T) := IsSchatten.smul hT c
theorem IsTraceClass.adjoint {T : H₁ →L[ℂ] H₂} (hT : IsTraceClass T) :
    IsTraceClass (T†) := IsSchatten.adjoint hT
theorem traceNorm_adjoint {T : H₁ →L[ℂ] H₂} (hK : IsCompactOperator T) :
    traceNorm (T†) = traceNorm T := schattenNorm_adjoint hK
theorem IsTraceClass.comp_left {T : H₁ →L[ℂ] H₂} (hT : IsTraceClass T) (A : H₂ →L[ℂ] H₃) :
    IsTraceClass (A ∘L T) := IsSchatten.comp_left zero_lt_one hT A
theorem IsTraceClass.comp_right {T : H₁ →L[ℂ] H₂} (hT : IsTraceClass T) (B : H₀ →L[ℂ] H₁) :
    IsTraceClass (T ∘L B) := IsSchatten.comp_right zero_lt_one hT B
theorem IsTraceClass.isHilbertSchmidt {T : H₁ →L[ℂ] H₂} (hT : IsTraceClass T) :
    IsHilbertSchmidt T := IsSchatten.mono zero_lt_one (by norm_num) hT
theorem hsNorm_le_traceNorm {T : H₁ →L[ℂ] H₂} (hT : IsTraceClass T) :
    hsNorm T ≤ traceNorm T := schattenNorm_anti zero_lt_one (by norm_num) hT

/-! ### Compact Positive Fractional Powers `|T|^r` (`r > 0`) -/

/-- The `N`-th finite-rank spectral partial sum of `|T|^r` (`r > 0`). -/
noncomputable def absPowerPartialSum (T : H₁ →L[ℂ] H₂) (r : ℝ) (N : ℕ) : H₁ →L[ℂ] H₁ :=
  ∑ k ∈ Finset.range N,
    ((singularValue T k ^ r : ℝ) : ℂ) • rankOne ℂ (schmidtRightVec T k) (schmidtRightVec T k)

/-- The compact positive fractional power `|T|^r := ∑_k s_k(T)^r ⟨u_k, ·⟩ u_k` (`r > 0`). -/
noncomputable def absPowerOp (T : H₁ →L[ℂ] H₂) (r : ℝ) : H₁ →L[ℂ] H₁ :=
  limUnder atTop (absPowerPartialSum T r)

private lemma norm_sub_absPowerPartialSum_le {T : H₁ →L[ℂ] H₂} (hK : IsCompactOperator T)
    {r : ℝ} (hr : 0 < r) {M N : ℕ} (hMN : M ≤ N) :
    ‖absPowerPartialSum T r N - absPowerPartialSum T r M‖ ≤ singularValue T M ^ r := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.rpow_nonneg (singularValue_nonneg T M) r)
    fun x => ?_
  let D : H₁ →L[ℂ] H₁ := ∑ k ∈ Finset.Ico M N,
    ((singularValue T k ^ r : ℝ) : ℂ) • rankOne ℂ (schmidtRightVec T k) (schmidtRightVec T k)
  have hdiff : absPowerPartialSum T r N - absPowerPartialSum T r M = D := by
    dsimp only [D, absPowerPartialSum]
    rw [← Finset.sum_range_add_sum_Ico _ hMN, add_sub_cancel_left]
  have hsq : ‖D x‖ ^ 2 =
      ∑ k ∈ Finset.Ico M N, (singularValue T k ^ r) ^ 2 * ‖⟪schmidtRightVec T k, x⟫_ℂ‖ ^ 2 := by
    have hinner : ⟪D x, D x⟫_ℂ =
        ∑ k ∈ Finset.Ico M N,
          (((singularValue T k ^ r) ^ 2 * ‖⟪schmidtRightVec T k, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      simp only [D, FunLike.coe_sum, Finset.sum_apply, smul_apply, rankOne_apply, sum_inner]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [inner_sum, Finset.sum_eq_single k]
      · by_cases hs : singularValue T k = 0
        · simp [hs, Real.zero_rpow hr.ne']
        · rw [inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right,
            inner_self_eq_norm_sq_to_K, norm_schmidtRightVec_of_ne_zero hK hs]
          simp only [Complex.conj_ofReal, RCLike.ofReal_one, one_pow, mul_one]
          have h1 : ((singularValue T k ^ r : ℝ) : ℂ) * (starRingEnd ℂ ⟪schmidtRightVec T k, x⟫_ℂ *
              (((singularValue T k ^ r : ℝ) : ℂ) * ⟪schmidtRightVec T k, x⟫_ℂ)) =
              (((singularValue T k ^ r : ℝ) : ℂ) ^ 2) *
                (starRingEnd ℂ ⟪schmidtRightVec T k, x⟫_ℂ * ⟪schmidtRightVec T k, x⟫_ℂ) := by ring
          rw [h1, Complex.conj_mul']
          push_cast; rfl
      · intro j _ hjk
        rw [inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right,
          inner_schmidtRightVec_eq_zero_of_ne hK hjk.symm]
        simp
      · intro hnot; exact absurd hk hnot
    have hre := congrArg Complex.re hinner
    have hself : (⟪D x, D x⟫_ℂ).re = ‖D x‖ ^ 2 := by
      simpa [-Complex.ofReal_pow] using (inner_self_eq_norm_sq (𝕜 := ℂ) (D x))
    rw [hself, Complex.re_sum] at hre
    simpa only [Complex.ofReal_re] using hre
  rw [hdiff]
  have hle : ‖D x‖ ^ 2 ≤ (singularValue T M ^ r * ‖x‖) ^ 2 := by
    rw [hsq, mul_pow]
    calc ∑ k ∈ Finset.Ico M N, (singularValue T k ^ r) ^ 2 * ‖⟪schmidtRightVec T k, x⟫_ℂ‖ ^ 2
        ≤ ∑ k ∈ Finset.Ico M N, (singularValue T M ^ r) ^ 2 * ‖⟪schmidtRightVec T k, x⟫_ℂ‖ ^ 2 := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hMk : M ≤ k := (Finset.mem_Ico.mp hk).1
          have hsr : singularValue T k ^ r ≤ singularValue T M ^ r :=
            Real.rpow_le_rpow (singularValue_nonneg T k) (antitone_singularValue hK hMk) hr.le
          have hsq' : (singularValue T k ^ r) ^ 2 ≤ (singularValue T M ^ r) ^ 2 :=
            pow_le_pow_left₀ (Real.rpow_nonneg (singularValue_nonneg T k) r) hsr 2
          exact mul_le_mul_of_nonneg_right hsq' (sq_nonneg _)
      _ = (singularValue T M ^ r) ^ 2 * ∑ k ∈ Finset.Ico M N, ‖⟪schmidtRightVec T k, x⟫_ℂ‖ ^ 2 := by
          rw [Finset.mul_sum]
      _ ≤ (singularValue T M ^ r) ^ 2 * ∑ k ∈ Finset.range N, ‖⟪schmidtRightVec T k, x⟫_ℂ‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
            (fun k hk => Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2)
            fun _ _ _ => sq_nonneg _) (sq_nonneg _)
      _ ≤ (singularValue T M ^ r) ^ 2 * ‖x‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (sum_norm_inner_schmidtRightVec_le hK N x) (sq_nonneg _)
  nlinarith [norm_nonneg (D x),
    mul_nonneg (Real.rpow_nonneg (singularValue_nonneg T M) r) (norm_nonneg x)]

theorem tendsto_absPowerPartialSum {T : H₁ →L[ℂ] H₂} (hK : IsCompactOperator T)
    {r : ℝ} (hr : 0 < r) :
    Tendsto (absPowerPartialSum T r) atTop (𝓝 (absPowerOp T r)) := by
  have hlim0 : Tendsto (fun M => singularValue T M ^ r) atTop (𝓝 0) := by
    have hcont : ContinuousAt (fun x : ℝ => x ^ r) 0 :=
      Real.continuousAt_rpow_const 0 r (Or.inr hr.le)
    simpa [Function.comp_def, Real.zero_rpow hr.ne'] using hcont.tendsto.comp (tendsto_singularValue_zero hK)
  have hcauchy : CauchySeq (absPowerPartialSum T r) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    rw [Metric.tendsto_atTop] at hlim0
    obtain ⟨M, hM⟩ := hlim0 ε hε
    refine ⟨M, fun m hm n hn => ?_⟩
    rw [dist_eq_norm]
    rcases le_total m n with hmn | hnm
    · rw [norm_sub_rev]
      calc ‖absPowerPartialSum T r n - absPowerPartialSum T r m‖
          ≤ singularValue T m ^ r := norm_sub_absPowerPartialSum_le hK hr hmn
        _ < ε := by
            have h := hM m hm
            rwa [Real.dist_eq, sub_zero, abs_of_nonneg (Real.rpow_nonneg (singularValue_nonneg T m) r)] at h
    · calc ‖absPowerPartialSum T r m - absPowerPartialSum T r n‖
          ≤ singularValue T n ^ r := norm_sub_absPowerPartialSum_le hK hr hnm
        _ < ε := by
            have h := hM n hn
            rwa [Real.dist_eq, sub_zero, abs_of_nonneg (Real.rpow_nonneg (singularValue_nonneg T n) r)] at h
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
  have heq : absPowerOp T r = L := hL.limUnder_eq
  rwa [heq]

theorem isCompactOperator_absPowerOp {T : H₁ →L[ℂ] H₂} (hK : IsCompactOperator T)
    {r : ℝ} (hr : 0 < r) : IsCompactOperator (absPowerOp T r) :=
  isCompactOperator_of_tendsto (tendsto_absPowerPartialSum hK hr)
    (Filter.Eventually.of_forall fun N =>
      (hasRankLe_finset_sum_rankOne (Finset.range N) (fun k => ((singularValue T k ^ r : ℝ) : ℂ))
        (schmidtRightVec T) (schmidtRightVec T)).isCompactOperator)

theorem norm_sub_absPowerPartialSum_op_le {T : H₁ →L[ℂ] H₂} (hK : IsCompactOperator T)
    {r : ℝ} (hr : 0 < r) (M : ℕ) :
    ‖absPowerOp T r - absPowerPartialSum T r M‖ ≤ singularValue T M ^ r := by
  have hlim : Tendsto (fun N => ‖absPowerPartialSum T r N - absPowerPartialSum T r M‖)
      atTop (𝓝 ‖absPowerOp T r - absPowerPartialSum T r M‖) :=
    (tendsto_absPowerPartialSum hK hr |>.sub tendsto_const_nhds).norm
  exact le_of_tendsto hlim (eventually_atTop.mpr ⟨M, fun N hMN =>
    norm_sub_absPowerPartialSum_le hK hr hMN⟩)

theorem absPowerOp_apply_schmidtRightVec {T : H₁ →L[ℂ] H₂} (hK : IsCompactOperator T)
    {r : ℝ} (hr : 0 < r) (k : ℕ) :
    absPowerOp T r (schmidtRightVec T k) = ((singularValue T k ^ r : ℝ) : ℂ) • schmidtRightVec T k := by
  have hlim : Tendsto (fun N => absPowerPartialSum T r N (schmidtRightVec T k))
      atTop (𝓝 (absPowerOp T r (schmidtRightVec T k))) :=
    ((ContinuousLinearMap.apply ℂ H₁ (schmidtRightVec T k)).continuous.tendsto _).comp
      (tendsto_absPowerPartialSum hK hr)
  have hev : ∀ N ≥ k + 1,
      absPowerPartialSum T r N (schmidtRightVec T k) =
        ((singularValue T k ^ r : ℝ) : ℂ) • schmidtRightVec T k := fun N hN => by
    simp only [absPowerPartialSum, FunLike.coe_sum, Finset.sum_apply, smul_apply, rankOne_apply]
    rw [Finset.sum_eq_single k]
    · by_cases hs : singularValue T k = 0
      · rw [(schmidtRightVec_eq_zero_iff hK k).mpr hs]; simp
      · rw [inner_self_eq_norm_sq_to_K, norm_schmidtRightVec_of_ne_zero hK hs]; simp
    · intro j _ hjk
      rw [inner_schmidtRightVec_eq_zero_of_ne hK hjk, zero_smul, smul_zero]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  exact tendsto_nhds_unique hlim
    (tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨k + 1, fun N hN => (hev N hN).symm⟩))

theorem singularValue_absPowerOp {T : H₁ →L[ℂ] H₂} (hK : IsCompactOperator T)
    {r : ℝ} (hr : 0 < r) (k : ℕ) :
    singularValue (absPowerOp T r) k = singularValue T k ^ r := by
  have hK' := isCompactOperator_absPowerOp hK hr
  let σ : ℕ → ℝ := fun n => singularValue T n ^ r
  have hσ_nn : ∀ n, 0 ≤ σ n := fun n => Real.rpow_nonneg (singularValue_nonneg T n) r
  have hσ_anti : Antitone σ := fun i j hij =>
    Real.rpow_le_rpow (singularValue_nonneg T j) (antitone_singularValue hK hij) hr.le
  have hne_iff : ∀ n, σ n ≠ 0 ↔ singularValue T n ≠ 0 := fun n => by
    simp only [σ, ne_eq, Real.rpow_eq_zero (singularValue_nonneg T n) hr.ne']
  let embed : {n : ℕ // σ n ≠ 0} → {m : ℕ // singularValue T m ≠ 0} :=
    fun n => ⟨n.1, (hne_iff n.1).mp n.2⟩
  have hinj : Function.Injective embed := fun a b h =>
    Subtype.ext (congrArg (Subtype.val : {m : ℕ // singularValue T m ≠ 0} → ℕ) h)
  have hu : Orthonormal ℂ (fun n : {n : ℕ // σ n ≠ 0} => schmidtRightVec T n.1) :=
    (orthonormal_schmidtRightVec_support hK).comp embed hinj
  exact singularValue_eq_of_schmidt hK' hσ_nn hσ_anti hu hu
    (absPowerOp_apply_schmidtRightVec hK hr) (norm_sub_absPowerPartialSum_op_le hK hr) k

theorem absPowerOp_isPositive {T : H₁ →L[ℂ] H₂} (hK : IsCompactOperator T)
    {r : ℝ} (hr : 0 < r) : (absPowerOp T r).IsPositive := by
  have hsymm : (absPowerOp T r).IsSymmetric := by
    intro x y
    have hL : Tendsto (fun N => ⟪absPowerPartialSum T r N x, y⟫_ℂ)
        atTop (𝓝 ⟪absPowerOp T r x, y⟫_ℂ) :=
      ((continuous_id.inner continuous_const).tendsto _).comp
        (((ContinuousLinearMap.apply ℂ H₁ x).continuous.tendsto _).comp (tendsto_absPowerPartialSum hK hr))
    have hR : Tendsto (fun N => ⟪x, absPowerPartialSum T r N y⟫_ℂ)
        atTop (𝓝 ⟪x, absPowerOp T r y⟫_ℂ) :=
      ((continuous_const.inner continuous_id).tendsto _).comp
        (((ContinuousLinearMap.apply ℂ H₁ y).continuous.tendsto _).comp (tendsto_absPowerPartialSum hK hr))
    have heq : ∀ N, ⟪absPowerPartialSum T r N x, y⟫_ℂ = ⟪x, absPowerPartialSum T r N y⟫_ℂ := fun N => by
      simp only [absPowerPartialSum, FunLike.coe_sum, Finset.sum_apply, smul_apply, rankOne_apply,
        sum_inner, inner_sum, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← inner_conj_symm (x := x), ← inner_conj_symm (x := schmidtRightVec T k)]
      ring
    exact tendsto_nhds_unique hL (hR.congr fun N => (heq N).symm)
  refine ⟨hsymm, fun x => ?_⟩
  have hlim : Tendsto (fun N => RCLike.re ⟪absPowerPartialSum T r N x, x⟫_ℂ)
      atTop (𝓝 (RCLike.re ⟪absPowerOp T r x, x⟫_ℂ)) :=
    (Complex.continuous_re.tendsto _).comp <|
      ((continuous_id.inner continuous_const).tendsto _).comp <|
        ((ContinuousLinearMap.apply ℂ H₁ x).continuous.tendsto _).comp (tendsto_absPowerPartialSum hK hr)
  refine ge_of_tendsto hlim (Filter.Eventually.of_forall fun N => ?_)
  have hval : RCLike.re ⟪absPowerPartialSum T r N x, x⟫_ℂ =
      ∑ k ∈ Finset.range N, singularValue T k ^ r * ‖⟪schmidtRightVec T k, x⟫_ℂ‖ ^ 2 := by
    simp only [absPowerPartialSum, FunLike.coe_sum, Finset.sum_apply, smul_apply, rankOne_apply,
      sum_inner, RCLike.re_to_complex, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [inner_smul_left, inner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul,
      Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [hval]
  exact Finset.sum_nonneg fun k _ => mul_nonneg (Real.rpow_nonneg (singularValue_nonneg T k) r) (sq_nonneg _)

theorem absPowerOp_comp_absPowerOp {T : H₁ →L[ℂ] H₂} (hK : IsCompactOperator T)
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    absPowerOp T r ∘L absPowerOp T s = absPowerOp T (r + s) := by
  have hcomp_part : ∀ N : ℕ, absPowerPartialSum T r N ∘L absPowerPartialSum T s N =
      absPowerPartialSum T (r + s) N := fun N => by
    ext x
    simp only [comp_apply, absPowerPartialSum, FunLike.coe_sum, Finset.sum_apply,
      smul_apply, rankOne_apply, map_sum, map_smul]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.sum_eq_single k]
    · by_cases hsk : singularValue T k = 0
      · rw [(schmidtRightVec_eq_zero_iff hK k).mpr hsk]; simp
      · rw [inner_self_eq_norm_sq_to_K, norm_schmidtRightVec_of_ne_zero hK hsk]
        simp only [RCLike.ofReal_one, one_pow, mul_one, smul_smul]
        congr 1
        rw [Real.rpow_add (lt_of_le_of_ne (singularValue_nonneg T k) (Ne.symm hsk)),
          Complex.ofReal_mul]
        ring
    · intro j _ hjk
      rw [inner_schmidtRightVec_eq_zero_of_ne hK hjk]; simp
    · intro hnot; exact absurd hk hnot
  have hlim1 : Tendsto (fun N => absPowerPartialSum T r N ∘L absPowerPartialSum T s N)
      atTop (𝓝 (absPowerOp T r ∘L absPowerOp T s)) :=
    ((ContinuousLinearMap.compL ℂ H₁ H₁ H₁).continuous₂.tendsto _).comp
      ((tendsto_absPowerPartialSum hK hr).prodMk_nhds (tendsto_absPowerPartialSum hK hs))
  have hlim2 : Tendsto (absPowerPartialSum T (r + s)) atTop (𝓝 (absPowerOp T (r + s))) :=
    tendsto_absPowerPartialSum hK (add_pos hr hs)
  exact tendsto_nhds_unique hlim1 (hlim2.congr fun N => (hcomp_part N).symm)

theorem absPowerOp_one {T : H₁ →L[ℂ] H₂} (hK : IsCompactOperator T) :
    absPowerOp T 1 = absOp T := by
  have hcomp : absPowerOp T 1 ∘L absPowerOp T 1 = absOp T ∘L absOp T := by
    rw [absOp_comp_absOp, absPowerOp_comp_absPowerOp hK zero_lt_one zero_lt_one]
    have hlim1 : Tendsto (absPowerPartialSum T (1 + 1)) atTop (𝓝 (absPowerOp T (1 + 1))) :=
      tendsto_absPowerPartialSum hK (by norm_num)
    have hlim2 : Tendsto (spectralPartialSum (T† ∘L T)) atTop (𝓝 (T† ∘L T)) :=
      tendsto_spectralPartialSum (isCompactOperator_adjoint_comp_self hK)
        (ContinuousLinearMap.isPositive_adjoint_comp_self T).isSymmetric
    have heq : ∀ N, absPowerPartialSum T (1 + 1) N = spectralPartialSum (T† ∘L T) N := fun N => by
      unfold absPowerPartialSum spectralPartialSum schmidtRightVec
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [show (1 : ℝ) + 1 = 2 by norm_num, Real.rpow_two, sq_singularValue hK k]
    exact tendsto_nhds_unique hlim1 (hlim2.congr fun N => (heq N).symm)
  have hP1 : (0 : H₁ →L[ℂ] H₁) ≤ absPowerOp T 1 :=
    ContinuousLinearMap.nonneg_iff_isPositive.mpr (absPowerOp_isPositive hK zero_lt_one)
  have hsq1 : absPowerOp T 1 * absPowerOp T 1 = T† ∘L T := by
    change absPowerOp T 1 ∘L absPowerOp T 1 = T† ∘L T
    rw [hcomp, absOp_comp_absOp]
  exact ((CFC.sqrt_eq_iff (T† ∘L T) (absPowerOp T 1) (adjoint_comp_self_nonneg T) hP1).mpr hsq1).symm

/-! ### `S_2 · S_2 → S_1` Product Bound & `S_1 = S_2 · S_2` Factorization -/

/-- Bessel sum bound for an arbitrary finite orthonormal family under a Hilbert–Schmidt operator:
`∑_{i < m} ‖B (x i)‖^2 ≤ ‖B‖_2^2`. -/
theorem sum_norm_apply_sq_le_hsNorm_sq {B : H₁ →L[ℂ] H₂} (hB : IsHilbertSchmidt B)
    {m : ℕ} {x : Fin m → H₁} (hx : Orthonormal ℂ x) :
    ∑ i : Fin m, ‖B (x i)‖ ^ 2 ≤ hsNorm B ^ 2 := by
  have hsum_i : ∀ i : Fin m,
      HasSum (fun n : ℕ => singularValue B n ^ 2 * ‖⟪schmidtRightVec B n, x i⟫_ℂ‖ ^ 2) (‖B (x i)‖ ^ 2) :=
    fun i => hasSum_sq_norm_apply_schmidt hB.1 (x i)
  have hsum_all : HasSum (fun n : ℕ => ∑ i : Fin m,
      singularValue B n ^ 2 * ‖⟪schmidtRightVec B n, x i⟫_ℂ‖ ^ 2)
      (∑ i : Fin m, ‖B (x i)‖ ^ 2) :=
    hasSum_sum fun i _ => hsum_i i
  rw [← hsum_all.tsum_eq, hsNorm_sq_eq_tsum_singularValue]
  have hB2 : Summable (fun n : ℕ => singularValue B n ^ 2) := by
    simpa only [Real.rpow_two] using hB.2
  refine hsum_all.summable.tsum_le_tsum (fun n => ?_) hB2
  rw [← Finset.mul_sum]
  have hu_le : ∑ i : Fin m, ‖⟪schmidtRightVec B n, x i⟫_ℂ‖ ^ 2 ≤ 1 := by
    have hconj : ∑ i : Fin m, ‖⟪schmidtRightVec B n, x i⟫_ℂ‖ ^ 2 =
        ∑ i ∈ (Finset.univ : Finset (Fin m)), ‖⟪x i, schmidtRightVec B n⟫_ℂ‖ ^ 2 :=
      Finset.sum_congr rfl fun i _ => by rw [← inner_conj_symm, RCLike.norm_conj]
    rw [hconj]
    have hnu : ‖schmidtRightVec B n‖ ≤ 1 := by
      by_cases hs : singularValue B n = 0
      · rw [(schmidtRightVec_eq_zero_iff hB.1 n).mpr hs, norm_zero]; norm_num
      · rw [norm_schmidtRightVec_of_ne_zero hB.1 hs]
    exact (hx.sum_inner_products_le (schmidtRightVec B n)).trans
      (by nlinarith [norm_nonneg (schmidtRightVec B n)])
  calc singularValue B n ^ 2 * ∑ i : Fin m, ‖⟪schmidtRightVec B n, x i⟫_ℂ‖ ^ 2
      ≤ singularValue B n ^ 2 * 1 := mul_le_mul_of_nonneg_left hu_le (sq_nonneg _)
    _ = singularValue B n ^ 2 := mul_one _

/-- **`S_2 · S_2 → S_1` Product Theorem:**
If `A : H₂ →L[ℂ] H₃` and `B : H₁ →L[ℂ] H₂` are Hilbert–Schmidt, then `A ∘L B` is trace-class
with `‖A ∘L B‖_1 ≤ ‖A‖_2 * ‖B‖_2`. -/
theorem hs_comp_isTraceClass_and_norm_le {A : H₂ →L[ℂ] H₃} {B : H₁ →L[ℂ] H₂}
    (hA : IsHilbertSchmidt A) (hB : IsHilbertSchmidt B) :
    IsTraceClass (A ∘L B) ∧ traceNorm (A ∘L B) ≤ hsNorm A * hsNorm B := by
  have hAB_K : IsCompactOperator (A ∘L B) := by
    rw [ContinuousLinearMap.coe_comp]; exact hB.1.clm_comp A
  have hfin : ∀ N : ℕ, ∑ k ∈ Finset.range N, singularValue (A ∘L B) k ≤ hsNorm A * hsNorm B := by
    intro N
    classical
    let S : Finset ℕ := (Finset.range N).filter (fun k => singularValue (A ∘L B) k ≠ 0)
    let m : ℕ := S.card
    have hS_eq : S = Finset.range m := by
      have hdown : ∀ k < N, singularValue (A ∘L B) k ≠ 0 → ∀ j ≤ k, singularValue (A ∘L B) j ≠ 0 := by
        intro k _ hk j hjk hj0
        have hle := antitone_singularValue hAB_K hjk
        rw [hj0] at hle
        exact hk (le_antisymm hle (singularValue_nonneg _ k))
      ext k; simp only [Finset.mem_range, S, Finset.mem_filter]
      by_cases hmem : k < N ∧ singularValue (A ∘L B) k ≠ 0
      · refine ⟨fun _ => ?_, fun _ => hmem⟩
        have hsub : Finset.range (k + 1) ⊆ S := fun j hj =>
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
            (lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hmem.1),
            hdown k hmem.1 hmem.2 j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))⟩
        simpa using Finset.card_le_card hsub
      · refine ⟨fun h => absurd h hmem, fun hkm => ?_⟩
        by_contra hnot
        have hsub : S ⊆ Finset.range k := fun j hj => by
          obtain ⟨hjN, hjne⟩ := Finset.mem_filter.mp hj
          rw [Finset.mem_range] at hjN ⊢
          by_contra hkj
          exact hnot ⟨lt_of_le_of_lt (Nat.le_of_not_lt hkj) hjN, hdown j hjN hjne k (Nat.le_of_not_lt hkj)⟩
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_range] at hcard; omega
    have hpos : ∀ i : Fin m, singularValue (A ∘L B) i.1 ≠ 0 := fun i => by
      have hi : i.1 ∈ S := by rw [hS_eq]; exact Finset.mem_range.mpr i.2
      exact (Finset.mem_filter.mp hi).2
    have hu : Orthonormal ℂ (fun i : Fin m => schmidtRightVec (A ∘L B) i.1) :=
      (orthonormal_schmidtRightVec_support hAB_K).comp (fun i : Fin m => ⟨i.1, hpos i⟩)
        (fun _ _ h => Fin.ext (congrArg Subtype.val h))
    have hv : Orthonormal ℂ (fun i : Fin m => schmidtLeftVec (A ∘L B) i.1) :=
      (orthonormal_schmidtLeftVec_support hAB_K).comp (fun i : Fin m => ⟨i.1, hpos i⟩)
        (fun _ _ h => Fin.ext (congrArg Subtype.val h))
    have hsum_eq : ∑ k ∈ Finset.range N, singularValue (A ∘L B) k =
        ∑ i : Fin m, ‖⟪(A†) (schmidtLeftVec (A ∘L B) i.1), B (schmidtRightVec (A ∘L B) i.1)⟫_ℂ‖ := by
      have h1 : ∑ k ∈ Finset.range N, singularValue (A ∘L B) k = ∑ k ∈ S, singularValue (A ∘L B) k := by
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.range N) (fun k => singularValue (A ∘L B) k ≠ 0)]
        have h0 : ∑ k ∈ (Finset.range N).filter (fun k => ¬ singularValue (A ∘L B) k ≠ 0),
            singularValue (A ∘L B) k = 0 :=
          Finset.sum_eq_zero fun k hk => by simpa using (Finset.mem_filter.mp hk).2
        rw [h0, add_zero]
      rw [h1, hS_eq, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [adjoint_inner_left]
      change singularValue (A ∘L B) i.1 =
        ‖⟪schmidtLeftVec (A ∘L B) i.1, (A ∘L B) (schmidtRightVec (A ∘L B) i.1)⟫_ℂ‖
      rw [apply_schmidtRightVec hAB_K i.1, inner_smul_right, inner_self_eq_norm_sq_to_K,
        norm_schmidtLeftVec_of_ne_zero hAB_K (hpos i)]
      simp [Real.norm_of_nonneg (singularValue_nonneg (A ∘L B) i.1)]
    rw [hsum_eq]
    have hcs := Real.inner_le_Lp_mul_Lq_of_nonneg (s := (Finset.univ : Finset (Fin m)))
      (f := fun i => ‖(A†) (schmidtLeftVec (A ∘L B) i.1)‖)
      (g := fun i => ‖B (schmidtRightVec (A ∘L B) i.1)‖)
      Real.HolderConjugate.two_two (fun _ _ => norm_nonneg _) (fun _ _ => norm_nonneg _)
    have hA_bd : (∑ i : Fin m, ‖(A†) (schmidtLeftVec (A ∘L B) i.1)‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) ≤
        hsNorm A := by
      simp only [Real.rpow_two, ← Real.sqrt_eq_rpow]
      calc Real.sqrt (∑ i : Fin m, ‖(A†) (schmidtLeftVec (A ∘L B) i.1)‖ ^ 2)
          ≤ Real.sqrt (hsNorm (A†) ^ 2) := Real.sqrt_le_sqrt (sum_norm_apply_sq_le_hsNorm_sq hA.adjoint hv)
        _ = hsNorm A := by rw [Real.sqrt_sq (hsNorm_nonneg _), hsNorm_adjoint hA.1]
    have hB_bd : (∑ i : Fin m, ‖B (schmidtRightVec (A ∘L B) i.1)‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) ≤
        hsNorm B := by
      simp only [Real.rpow_two, ← Real.sqrt_eq_rpow]
      calc Real.sqrt (∑ i : Fin m, ‖B (schmidtRightVec (A ∘L B) i.1)‖ ^ 2)
          ≤ Real.sqrt (hsNorm B ^ 2) := Real.sqrt_le_sqrt (sum_norm_apply_sq_le_hsNorm_sq hB hu)
        _ = hsNorm B := Real.sqrt_sq (hsNorm_nonneg B)
    calc ∑ i : Fin m, ‖⟪(A†) (schmidtLeftVec (A ∘L B) i.1), B (schmidtRightVec (A ∘L B) i.1)⟫_ℂ‖
        ≤ ∑ i : Fin m, ‖(A†) (schmidtLeftVec (A ∘L B) i.1)‖ * ‖B (schmidtRightVec (A ∘L B) i.1)‖ :=
          Finset.sum_le_sum fun i _ => norm_inner_le_norm _ _
      _ ≤ (∑ i : Fin m, ‖(A†) (schmidtLeftVec (A ∘L B) i.1)‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) *
            (∑ i : Fin m, ‖B (schmidtRightVec (A ∘L B) i.1)‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := hcs
      _ ≤ hsNorm A * hsNorm B :=
          mul_le_mul hA_bd hB_bd (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => by positivity) _)
            (hsNorm_nonneg A)
  have hsum : Summable (fun k : ℕ => singularValue (A ∘L B) k ^ (1 : ℝ)) := by
    simp only [Real.rpow_one]
    exact summable_of_sum_range_le (singularValue_nonneg _) hfin
  refine ⟨⟨hAB_K, hsum⟩, ?_⟩
  rw [traceNorm_eq_tsum_singularValue]
  exact (by simpa only [Real.rpow_one] using hsum : Summable (singularValue (A ∘L B))).tsum_le_of_sum_range_le hfin

theorem IsHilbertSchmidt.comp_isTraceClass {A : H₂ →L[ℂ] H₃} {B : H₁ →L[ℂ] H₂}
    (hA : IsHilbertSchmidt A) (hB : IsHilbertSchmidt B) : IsTraceClass (A ∘L B) :=
  (hs_comp_isTraceClass_and_norm_le hA hB).1

theorem traceNorm_comp_le_hsNorm_mul_hsNorm {A : H₂ →L[ℂ] H₃} {B : H₁ →L[ℂ] H₂}
    (hA : IsHilbertSchmidt A) (hB : IsHilbertSchmidt B) :
    traceNorm (A ∘L B) ≤ hsNorm A * hsNorm B :=
  (hs_comp_isTraceClass_and_norm_le hA hB).2

/-- **`S_1 = S_2 · S_2` Factorization Theorem:**
`T : H₁ →L[ℂ] H₂` is trace-class iff `T = A ∘L B` for Hilbert–Schmidt `A : H₁ →L[ℂ] H₂` and
`B : H₁ →L[ℂ] H₁` (constructed explicitly as `A = U ∘L |T|^{1/2}`, `B = |T|^{1/2}`). -/
theorem isTraceClass_iff_exists_hs_comp (T : H₁ →L[ℂ] H₂) :
    IsTraceClass T ↔
      ∃ (A : H₁ →L[ℂ] H₂) (B : H₁ →L[ℂ] H₁),
        IsHilbertSchmidt A ∧ IsHilbertSchmidt B ∧ T = A ∘L B := by
  constructor
  · intro hT
    let B : H₁ →L[ℂ] H₁ := absPowerOp T (1 / 2)
    let A : H₁ →L[ℂ] H₂ := polarPartialIsometry T ∘L B
    have hB_HS : IsHilbertSchmidt B := by
      refine ⟨isCompactOperator_absPowerOp hT.1 (by norm_num), ?_⟩
      have hfun : (fun n : ℕ => singularValue B n ^ (2 : ℝ)) =
          fun n => singularValue T n ^ (1 : ℝ) := by
        ext n
        rw [singularValue_absPowerOp hT.1 (by norm_num), ← Real.rpow_mul (singularValue_nonneg T n)]
        norm_num
      rw [hfun]; exact hT.2
    have hA_HS : IsHilbertSchmidt A := hB_HS.comp_left (polarPartialIsometry T)
    have hcomp : A ∘L B = T := by
      dsimp only [A, B]
      rw [ContinuousLinearMap.comp_assoc, absPowerOp_comp_absPowerOp hT.1 (by norm_num) (by norm_num),
        show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, absPowerOp_one hT.1,
        polarPartialIsometry_comp_absOp]
    exact ⟨A, B, hA_HS, hB_HS, hcomp.symm⟩
  · rintro ⟨A, B, hA, hB, rfl⟩
    exact hA.comp_isTraceClass hB

end CompactPowersCore

/-! ### Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: on `ℂ`, `|4 • id|^{1/2}` has `s_0 = 2`, and `4 • id` factors as a product
of two Hilbert–Schmidt operators. -/
example :
    singularValue (absPowerOp ((4 : ℂ) • ContinuousLinearMap.id ℂ ℂ) (1 / 2)) 0 = 2 ∧
      IsTraceClass ((4 : ℂ) • ContinuousLinearMap.id ℂ ℂ) ∧
      ∃ A B : ℂ →L[ℂ] ℂ, IsHilbertSchmidt A ∧ IsHilbertSchmidt B ∧
        (4 : ℂ) • ContinuousLinearMap.id ℂ ℂ = A ∘L B := by
  have hK : IsCompactOperator ((4 : ℂ) • ContinuousLinearMap.id ℂ ℂ) :=
    isCompactOperator_of_locallyCompactSpace_dom _
  have h0 : singularValue ((4 : ℂ) • ContinuousLinearMap.id ℂ ℂ) 0 = 4 := by
    rw [singularValue_zero_eq_norm hK, norm_smul]; norm_num
  have hrank : HasRankLe ((4 : ℂ) • ContinuousLinearMap.id ℂ ℂ) 1 := by
    refine ⟨inferInstance, (Submodule.finrank_le _).trans ?_⟩
    simp
  have htc : IsTraceClass ((4 : ℂ) • ContinuousLinearMap.id ℂ ℂ) := hrank.isSchatten zero_lt_one
  refine ⟨?_, htc, (isTraceClass_iff_exists_hs_comp _).mp htc⟩
  rw [singularValue_absPowerOp hK (by norm_num), h0]
  rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
  norm_num

end Foundations.LibOp
