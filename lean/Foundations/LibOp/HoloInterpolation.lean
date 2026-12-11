/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
/-
Foundations of `Lib-Op` (`standalone formalization`, Milestone M2):
Analytic Finite-Rank Schmidt Interpolation & Hadamard Three-Lines Toolkit.

Provides the holomorphic interpolation engine for `NoncommutativeHolder.lean`:
1. `norm_le_of_vertical_strip_exp_sum`: Hadamard Three-Lines Principle on `0 ≤ Re z ≤ 1` for
   finite complex exponential sums `∑ a ∈ s, coeff a * exp (z * rate a)` via
   `PhragmenLindelof.vertical_strip`.
2. `holoSchmidtOp T M α z`: analytic finite-rank Schmidt family
   `∑_{k < M, s_k ≠ 0} exp (z * (α * log s_k)) • rankOne v_k u_k` with:
   - `norm_holoSchmidtOp_le_one` on `Re z = 0`,
   - `traceNorm_holoSchmidtOp_le` on `Re z = 1`,
   - `schattenNorm_holoSchmidtOp_le` on `Re z > 0`,
   - `holoSchmidtOp_eq_schmidtPartialSum` at real `t` with `α * t = 1`.
3. Reusable trace-linearity & truncation lemmas `opTrace_finset_sum`,
   `schmidtPartialSum_eq_self_of_hasRankLe`, and `schattenNorm_schmidtPartialSum_le`.
-/
import Foundations.LibOp.TraceClass
import Mathlib.Analysis.Complex.PhragmenLindelof

set_option autoImplicit false

namespace Foundations.LibOp

open ContinuousLinearMap InnerProductSpace Filter Topology
open scoped InnerProduct

section HoloInterpolationCore

variable {H₁ H₂ H : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A finite sum of trace-class operators is trace class. -/
theorem isTraceClass_finset_sum {ι : Type*} (s : Finset ι) (f : ι → H →L[ℂ] H)
    (hf : ∀ i ∈ s, IsTraceClass (f i)) :
    IsTraceClass (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isTraceClass_zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Trace of a finite sum of trace-class operators equals the sum of traces. -/
theorem opTrace_finset_sum {ι : Type*} (s : Finset ι) (f : ι → H →L[ℂ] H)
    (hf : ∀ i ∈ s, IsTraceClass (f i)) :
    opTrace (∑ i ∈ s, f i) = ∑ i ∈ s, opTrace (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hs_tc : IsTraceClass (∑ i ∈ s, f i) :=
      isTraceClass_finset_sum s f fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [opTrace_add (hf a (Finset.mem_insert_self a s)) hs_tc,
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

/-- **Hadamard Three-Lines Principle for Finite Exponential Sums:**
For `F z = ∑ a ∈ s, coeff a * exp (z * (rate a : ℂ))` with real rates, boundary bounds
`‖F z‖ ≤ C` on `Re z = 0` and `Re z = 1` imply `‖F z‖ ≤ C` throughout `0 ≤ Re z ≤ 1`. -/
theorem norm_le_of_vertical_strip_exp_sum {ι : Type*} (s : Finset ι)
    (coeff : ι → ℂ) (rate : ι → ℝ) {C : ℝ}
    (hle0 : ∀ z : ℂ, z.re = 0 → ‖∑ a ∈ s, coeff a * Complex.exp (z * (rate a : ℂ))‖ ≤ C)
    (hle1 : ∀ z : ℂ, z.re = 1 → ‖∑ a ∈ s, coeff a * Complex.exp (z * (rate a : ℂ))‖ ≤ C)
    {z : ℂ} (hz0 : 0 ≤ z.re) (hz1 : z.re ≤ 1) :
    ‖∑ a ∈ s, coeff a * Complex.exp (z * (rate a : ℂ))‖ ≤ C := by
  let F : ℂ → ℂ := fun w => ∑ a ∈ s, coeff a * Complex.exp (w * (rate a : ℂ))
  have hdiff : Differentiable ℂ F := by
    refine Differentiable.fun_sum fun a _ => ?_
    exact (differentiable_const _).mul ((differentiable_id.mul_const _).cexp)
  have hbdd : ∃ M : ℝ, ∀ w : ℂ, 0 < w.re → w.re < 1 → ‖F w‖ ≤ M := by
    refine ⟨∑ a ∈ s, ‖coeff a‖ * max 1 (Real.exp (rate a)), fun w hw0 hw1 => ?_⟩
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    rw [norm_mul, Complex.norm_exp]
    have hre : (w * (rate a : ℂ)).re = w.re * rate a := by simp
    rw [hre]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    by_cases hr : 0 ≤ rate a
    · exact (Real.exp_le_exp.mpr (by nlinarith)).trans (le_max_right _ _)
    · have hle0' : w.re * rate a ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hw0.le (le_of_not_ge hr)
      exact (Real.exp_le_exp.mpr hle0').trans (by simp)
  obtain ⟨M, hM⟩ := hbdd
  have hB : ∃ c < Real.pi / ((1 : ℝ) - 0), ∃ B : ℝ,
      F =O[comap (fun w : ℂ => |w.im|) atTop ⊓ 𝓟 (Complex.re ⁻¹' Set.Ioo 0 1)]
        fun w => Real.exp (B * Real.exp (c * |w.im|)) := by
    refine ⟨0, by positivity, 0, ?_⟩
    rw [Asymptotics.isBigO_iff]
    refine ⟨max M 0, ?_⟩
    refine Filter.mem_inf_of_right ?_
    filter_upwards [Filter.mem_principal_self _] with w hw
    simp only [zero_mul, Real.exp_zero, Real.norm_eq_abs, abs_one, mul_one]
    exact (hM w hw.1 hw.2).trans (le_max_left _ _)
  exact PhragmenLindelof.vertical_strip hdiff.diffContOnCl hB hle0 hle1 hz0 hz1

/-! ### Analytic Finite-Rank Schmidt Family -/

/-- Support indices `k < M` where `singularValue T k ≠ 0`. -/
noncomputable def activeIdx (T : H₁ →L[ℂ] H₂) (M : ℕ) : Finset ℕ :=
  (Finset.range M).filter (fun k => singularValue T k ≠ 0)

/-- Analytic finite-rank interpolation family:
`T_{M, α}(z) := ∑_{k < M, s_k ≠ 0} exp (z * (α * log s_k)) • rankOne v_k u_k`. -/
noncomputable def holoSchmidtOp (T : H₁ →L[ℂ] H₂) (M : ℕ) (α : ℝ) (z : ℂ) : H₁ →L[ℂ] H₂ :=
  ∑ k ∈ activeIdx T M,
    Complex.exp (z * ((α * Real.log (singularValue T k) : ℝ) : ℂ)) •
      rankOne ℂ (schmidtLeftVec T k) (schmidtRightVec T k)

/-- Operator-norm bound for a finite Schmidt-diagonal combination with uniformly bounded weights. -/
theorem norm_sum_rankOne_le_of_orthonormal {T : H₁ →L[ℂ] H₂} (hK : IsCompactOperator T)
    (M : ℕ) (c : ℕ → ℂ) {B : ℝ} (hB : 0 ≤ B) (hc : ∀ k ∈ activeIdx T M, ‖c k‖ ≤ B) :
    ‖∑ k ∈ activeIdx T M, c k • rankOne ℂ (schmidtLeftVec T k) (schmidtRightVec T k)‖ ≤ B := by
  refine ContinuousLinearMap.opNorm_le_bound _ hB fun x => ?_
  set S : H₁ →L[ℂ] H₂ := ∑ k ∈ activeIdx T M,
    c k • rankOne ℂ (schmidtLeftVec T k) (schmidtRightVec T k)
  have hsq : ‖S x‖ ^ 2 = ∑ k ∈ activeIdx T M, ‖c k‖ ^ 2 * ‖⟪schmidtRightVec T k, x⟫_ℂ‖ ^ 2 := by
    have hinner : ⟪S x, S x⟫_ℂ =
        ∑ k ∈ activeIdx T M, ((‖c k‖ ^ 2 * ‖⟪schmidtRightVec T k, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      simp only [S, FunLike.coe_sum, Finset.sum_apply, smul_apply, rankOne_apply, sum_inner]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hpos : singularValue T k ≠ 0 := (Finset.mem_filter.mp hk).2
      rw [inner_sum, Finset.sum_eq_single k]
      · rw [inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right,
          inner_self_eq_norm_sq_to_K, norm_schmidtLeftVec_of_ne_zero hK hpos]
        simp only [RCLike.ofReal_one, one_pow, mul_one]
        have h1 : starRingEnd ℂ (c k) * (starRingEnd ℂ ⟪schmidtRightVec T k, x⟫_ℂ *
            (c k * ⟪schmidtRightVec T k, x⟫_ℂ)) =
            (starRingEnd ℂ (c k) * c k) *
              (starRingEnd ℂ ⟪schmidtRightVec T k, x⟫_ℂ * ⟪schmidtRightVec T k, x⟫_ℂ) := by ring
        rw [h1, Complex.conj_mul', Complex.conj_mul']
        push_cast; rfl
      · intro j _ hjk
        rw [inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right,
          inner_schmidtLeftVec_eq_zero_of_ne hK hjk.symm]
        simp
      · intro hnot; exact absurd hk hnot
    have hre := congrArg Complex.re hinner
    have hself : (⟪S x, S x⟫_ℂ).re = ‖S x‖ ^ 2 := by
      simpa [-Complex.ofReal_pow] using (inner_self_eq_norm_sq (𝕜 := ℂ) (S x))
    rw [hself, Complex.re_sum] at hre
    simpa only [Complex.ofReal_re] using hre
  have hle : ‖S x‖ ^ 2 ≤ (B * ‖x‖) ^ 2 := by
    rw [hsq, mul_pow]
    calc ∑ k ∈ activeIdx T M, ‖c k‖ ^ 2 * ‖⟪schmidtRightVec T k, x⟫_ℂ‖ ^ 2
        ≤ ∑ k ∈ activeIdx T M, B ^ 2 * ‖⟪schmidtRightVec T k, x⟫_ℂ‖ ^ 2 :=
          Finset.sum_le_sum fun k hk =>
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hc k hk) 2) (sq_nonneg _)
      _ = B ^ 2 * ∑ k ∈ activeIdx T M, ‖⟪schmidtRightVec T k, x⟫_ℂ‖ ^ 2 := by rw [Finset.mul_sum]
      _ ≤ B ^ 2 * ∑ k ∈ Finset.range M, ‖⟪schmidtRightVec T k, x⟫_ℂ‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _) (sq_nonneg _)
      _ ≤ B ^ 2 * ‖x‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (sum_norm_inner_schmidtRightVec_le hK M x) (sq_nonneg _)
  nlinarith [norm_nonneg (S x), mul_nonneg hB (norm_nonneg x)]

/-- Trace norm of `rankOne ℂ v u` is `≤ ‖v‖ * ‖u‖`. -/
theorem traceNorm_rankOne_le (v : H₂) (u : H₁) :
    traceNorm (rankOne ℂ v u) ≤ ‖v‖ * ‖u‖ := by
  have hrank : HasRankLe (rankOne ℂ v u) 1 := hasRankLe_rankOne v u
  have htail : ∀ n, n ≠ 0 → singularValue (rankOne ℂ v u) n = 0 := fun n hn =>
    singularValue_eq_zero_of_hasRankLe hrank (Nat.one_le_iff_ne_zero.mpr hn)
  rw [traceNorm_eq_tsum_singularValue, tsum_eq_single 0 htail,
    singularValue_zero_eq_norm hrank.isCompactOperator, InnerProductSpace.norm_rankOne]

/-- Trace norm bound for a finite Schmidt-diagonal combination. -/
theorem traceNorm_sum_rankOne_le {T : H₁ →L[ℂ] H₂} (hK : IsCompactOperator T)
    (M : ℕ) (c : ℕ → ℂ) :
    traceNorm (∑ k ∈ activeIdx T M, c k • rankOne ℂ (schmidtLeftVec T k) (schmidtRightVec T k)) ≤
      ∑ k ∈ activeIdx T M, ‖c k‖ := by
  classical
  have hrec : ∀ s : Finset ℕ, (∀ k ∈ s, singularValue T k ≠ 0) →
      traceNorm (∑ k ∈ s, c k • rankOne ℂ (schmidtLeftVec T k) (schmidtRightVec T k)) ≤
        ∑ k ∈ s, ‖c k‖ := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simp [traceNorm_zero]
    | @insert a s ha ih =>
      intro hs
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have ha_tc : IsTraceClass (c a • rankOne ℂ (schmidtLeftVec T a) (schmidtRightVec T a)) :=
        ((hasRankLe_rankOne _ _).smul (c a)).isSchatten zero_lt_one
      have hs_tc : IsTraceClass (∑ k ∈ s, c k • rankOne ℂ (schmidtLeftVec T k) (schmidtRightVec T k)) :=
        (hasRankLe_finset_sum_rankOne s c (schmidtLeftVec T) (schmidtRightVec T)).isSchatten zero_lt_one
      have ha_pos := hs a (Finset.mem_insert_self a s)
      have ha_norm : traceNorm (c a • rankOne ℂ (schmidtLeftVec T a) (schmidtRightVec T a)) ≤ ‖c a‖ := by
        rw [traceNorm, schattenNorm_smul zero_lt_one (hasRankLe_rankOne _ _).isCompactOperator]
        have h1 := traceNorm_rankOne_le (schmidtLeftVec T a) (schmidtRightVec T a)
        rw [norm_schmidtLeftVec_of_ne_zero hK ha_pos, norm_schmidtRightVec_of_ne_zero hK ha_pos,
          mul_one] at h1
        exact (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)).trans_eq (mul_one _)
      exact (schattenNorm_add_le le_rfl ha_tc hs_tc).trans
        (add_le_add ha_norm (ih fun k hk => hs k (Finset.mem_insert_of_mem hk)))
  exact hrec (activeIdx T M) fun k hk => (Finset.mem_filter.mp hk).2

/-- Exact `S_s`-norm bound for `holoSchmidtOp T M α z` when `α > 0`, `s > 0`, and `Re z > 0`. -/
theorem schattenNorm_holoSchmidtOp_le {T : H₁ →L[ℂ] H₂} (hK : IsCompactOperator T)
    (M : ℕ) {α s : ℝ} (hα : 0 < α) (hs : 0 < s) {z : ℂ} (hz : 0 < z.re) :
    schattenNorm s (holoSchmidtOp T M α z) ≤
      (∑ k ∈ activeIdx T M, singularValue T k ^ (s * (α * z.re))) ^ s⁻¹ := by
  have hβ : 0 < α * z.re := mul_pos hα hz
  let S : H₁ →L[ℂ] H₂ := holoSchmidtOp T M α z
  have hK_S : IsCompactOperator S := (hasRankLe_finset_sum_rankOne _ _ _ _).isCompactOperator
  let σ : ℕ → ℝ := fun k => if k < M then singularValue T k ^ (α * z.re) else 0
  let φ : ℕ → ℂ := fun k =>
    Complex.exp (Complex.I * ((z.im * (α * Real.log (singularValue T k)) : ℝ) : ℂ))
  let v' : ℕ → H₂ := fun k => φ k • schmidtLeftVec T k
  have hφ_norm : ∀ k, ‖φ k‖ = 1 := fun k => by
    simp only [φ, Complex.norm_exp, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, sub_self, Real.exp_zero]
  have hcoeff : ∀ k ∈ activeIdx T M,
      Complex.exp (z * ((α * Real.log (singularValue T k) : ℝ) : ℂ)) = (σ k : ℂ) * φ k := by
    intro k hk
    have hkM : k < M := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
    have hsk_pos : 0 < singularValue T k :=
      lt_of_le_of_ne (singularValue_nonneg T k) (Ne.symm (Finset.mem_filter.mp hk).2)
    have hsplit : z * ((α * Real.log (singularValue T k) : ℝ) : ℂ) =
        ((z.re * (α * Real.log (singularValue T k)) : ℝ) : ℂ) +
          Complex.I * ((z.im * (α * Real.log (singularValue T k)) : ℝ) : ℂ) := by
      apply Complex.ext <;> simp
    rw [hsplit, Complex.exp_add, ← Complex.ofReal_exp]
    congr 1
    simp only [σ, ite_eq_left hkM]
    congr 1
    rw [Real.rpow_def_of_pos hsk_pos]
    congr 1; ring
  have hS_eq : S = ∑ k ∈ Finset.range M, (σ k : ℂ) • rankOne ℂ (v' k) (schmidtRightVec T k) := by
    have h1 : S = ∑ k ∈ activeIdx T M, (σ k : ℂ) • rankOne ℂ (v' k) (schmidtRightVec T k) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [hcoeff k hk]
      ext x
      simp [v', rankOne_apply, smul_smul, mul_assoc]
    rw [h1]
    unfold activeIdx
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range M) (fun k => singularValue T k ≠ 0)]
    have h0 : ∑ k ∈ (Finset.range M).filter (fun k => ¬ singularValue T k ≠ 0),
        (σ k : ℂ) • rankOne ℂ (v' k) (schmidtRightVec T k) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      have hsk0 : singularValue T k = 0 := by simpa using (Finset.mem_filter.mp hk).2
      have hkM : k < M := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
      simp [σ, hkM, hsk0, Real.zero_rpow hβ.ne']
    rw [h0, add_zero]
  have hσ_nn : ∀ k, 0 ≤ σ k := fun k => by
    dsimp only [σ]
    by_cases hk : k < M
    · rw [ite_eq_left hk]; exact Real.rpow_nonneg (singularValue_nonneg T k) _
    · rw [ite_eq_right hk]
  have hσ_anti : Antitone σ := by
    intro i j hij
    dsimp only [σ]
    by_cases hi : i < M
    · rw [ite_eq_left hi]
      by_cases hj : j < M
      · rw [ite_eq_left hj]
        exact Real.rpow_le_rpow (singularValue_nonneg T j) (antitone_singularValue hK hij) hβ.le
      · rw [ite_eq_right hj]
        exact Real.rpow_nonneg (singularValue_nonneg T i) _
    · have hj : ¬ j < M := by omega
      rw [ite_eq_right hi, ite_eq_right hj]
  have hne_imp : ∀ k, σ k ≠ 0 → singularValue T k ≠ 0 := fun k h h0 => by
    apply h; dsimp only [σ]; split_ifs <;> simp [h0, Real.zero_rpow hβ.ne']
  let embed : {k : ℕ // σ k ≠ 0} → {n : ℕ // singularValue T n ≠ 0} :=
    fun k => ⟨k.1, hne_imp k.1 k.2⟩
  have hinj : Function.Injective embed := fun a b h =>
    Subtype.ext (congrArg (Subtype.val : {n : ℕ // singularValue T n ≠ 0} → ℕ) h)
  have hu : Orthonormal ℂ (fun k : {k : ℕ // σ k ≠ 0} => schmidtRightVec T k.1) :=
    (orthonormal_schmidtRightVec_support hK).comp embed hinj
  have hv' : Orthonormal ℂ (fun k : {k : ℕ // σ k ≠ 0} => v' k.1) := by
    rw [orthonormal_iff_ite]
    intro i j
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl]
      dsimp only [v']
      rw [inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K,
        norm_schmidtLeftVec_of_ne_zero hK (hne_imp i.1 i.2)]
      simp only [RCLike.ofReal_one, one_pow, mul_one]
      rw [Complex.conj_mul', hφ_norm]; simp
    · rw [ite_eq_right hij]
      dsimp only [v']
      rw [inner_smul_left, inner_smul_right,
        inner_schmidtLeftVec_eq_zero_of_ne hK (fun h => hij (Subtype.ext h))]
      simp
  have hact : ∀ k, S (schmidtRightVec T k) = (σ k : ℂ) • v' k := fun k => by
    rw [hS_eq]
    simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, rankOne_apply]
    by_cases hkM : k < M
    · rw [Finset.sum_eq_single k]
      · by_cases hsk : singularValue T k = 0
        · simp [σ, hkM, hsk, Real.zero_rpow hβ.ne']
        · rw [inner_self_eq_norm_sq_to_K, norm_schmidtRightVec_of_ne_zero hK hsk]; simp
      · intro j _ hjk
        rw [inner_schmidtRightVec_eq_zero_of_ne hK hjk, zero_smul, smul_zero]
      · intro hnot; exact absurd (Finset.mem_range.mpr hkM) hnot
    · have h0 : ∑ j ∈ Finset.range M, (σ j : ℂ) • ⟪schmidtRightVec T j, schmidtRightVec T k⟫_ℂ • v' j = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hjk : j ≠ k := fun h => hkM (h ▸ Finset.mem_range.mp hj)
        rw [inner_schmidtRightVec_eq_zero_of_ne hK hjk, zero_smul, smul_zero]
      rw [h0]; simp [σ, hkM]
  have herr : ∀ N, ‖S - ∑ i ∈ Finset.range N, (σ i : ℂ) • rankOne ℂ (v' i) (schmidtRightVec T i)‖ ≤ σ N := by
    intro N
    by_cases hNM : M ≤ N
    · have hsub : S - ∑ i ∈ Finset.range N, (σ i : ℂ) • rankOne ℂ (v' i) (schmidtRightVec T i) = 0 := by
        rw [hS_eq, ← Finset.sum_range_add_sum_Ico _ hNM]
        have htail : ∑ i ∈ Finset.Ico M N, (σ i : ℂ) • rankOne ℂ (v' i) (schmidtRightVec T i) = 0 :=
          Finset.sum_eq_zero fun i hi => by simp [σ, not_lt.mpr (Finset.mem_Ico.mp hi).1]
        rw [htail, add_zero, sub_self]
      rw [hsub, norm_zero]; exact hσ_nn N
    · push Not at hNM
      have hdiff : S - ∑ i ∈ Finset.range N, (σ i : ℂ) • rankOne ℂ (v' i) (schmidtRightVec T i) =
          ∑ i ∈ Finset.Ico N M, (σ i : ℂ) • rankOne ℂ (v' i) (schmidtRightVec T i) := by
        rw [hS_eq, ← Finset.sum_range_add_sum_Ico _ hNM.le, add_sub_cancel_left]
      rw [hdiff]
      have hrew : ∑ i ∈ Finset.Ico N M, (σ i : ℂ) • rankOne ℂ (v' i) (schmidtRightVec T i) =
          ∑ i ∈ activeIdx T M, (if N ≤ i then (σ i : ℂ) * φ i else 0) •
            rankOne ℂ (schmidtLeftVec T i) (schmidtRightVec T i) := by
        have h1 : ∑ i ∈ Finset.Ico N M, (σ i : ℂ) • rankOne ℂ (v' i) (schmidtRightVec T i) =
            ∑ i ∈ Finset.range M, (if N ≤ i then (σ i : ℂ) * φ i else 0) •
              rankOne ℂ (schmidtLeftVec T i) (schmidtRightVec T i) := by
          rw [← Finset.sum_range_add_sum_Ico _ hNM.le]
          have hleft : ∑ i ∈ Finset.range N, (if N ≤ i then (σ i : ℂ) * φ i else 0) •
              rankOne ℂ (schmidtLeftVec T i) (schmidtRightVec T i) = 0 :=
            Finset.sum_eq_zero fun i hi => by simp [not_le.mpr (Finset.mem_range.mp hi)]
          rw [hleft, zero_add]
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [ite_eq_left (Finset.mem_Ico.mp hi).1]
          ext x
          simp [v', rankOne_apply, smul_smul, mul_assoc]
        rw [h1]
        unfold activeIdx
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.range M) (fun k => singularValue T k ≠ 0)]
        have h0 : ∑ i ∈ (Finset.range M).filter (fun k => ¬ singularValue T k ≠ 0),
            (if N ≤ i then (σ i : ℂ) * φ i else 0) •
              rankOne ℂ (schmidtLeftVec T i) (schmidtRightVec T i) = 0 :=
          Finset.sum_eq_zero fun i hi => by
            have hsk0 : singularValue T i = 0 := by simpa using (Finset.mem_filter.mp hi).2
            have hiM : i < M := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
            simp [σ, hiM, hsk0, Real.zero_rpow hβ.ne']
        rw [h0, add_zero]
      rw [hrew]
      refine norm_sum_rankOne_le_of_orthonormal hK M _ (hσ_nn N) fun k _ => ?_
      split_ifs with hNk
      · rw [norm_mul, hφ_norm, mul_one, Complex.norm_real, Real.norm_of_nonneg (hσ_nn k)]
        exact hσ_anti hNk
      · rw [norm_zero]; exact hσ_nn N
  have hsv : ∀ k, singularValue S k = σ k :=
    singularValue_eq_of_schmidt hK_S hσ_nn hσ_anti hu hv' hact herr
  have htsum_eq : ∑' k : ℕ, singularValue S k ^ s =
      ∑ k ∈ activeIdx T M, singularValue T k ^ (s * (α * z.re)) := by
    rw [tsum_eq_sum (s := activeIdx T M)]
    · refine Finset.sum_congr rfl fun k hk => ?_
      have hkM : k < M := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
      rw [hsv k]
      simp only [σ, ite_eq_left hkM]
      rw [← Real.rpow_mul (singularValue_nonneg T k), mul_comm (α * z.re) s]
    · intro k hk
      rw [hsv k]
      by_cases hkM : k < M
      · have hsk0 : singularValue T k = 0 := by
          by_contra hne
          exact hk (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkM, hne⟩)
        simp [σ, hkM, hsk0, Real.zero_rpow hβ.ne', Real.zero_rpow hs.ne']
      · simp [σ, hkM, Real.zero_rpow hs.ne']
  unfold schattenNorm
  rw [htsum_eq]

/-- On `z.re = 0`, `‖holoSchmidtOp T M α z‖ ≤ 1`. -/
theorem norm_holoSchmidtOp_le_one {T : H₁ →L[ℂ] H₂} (hK : IsCompactOperator T)
    (M : ℕ) (α : ℝ) {z : ℂ} (hz : z.re = 0) :
    ‖holoSchmidtOp T M α z‖ ≤ 1 := by
  refine norm_sum_rankOne_le_of_orthonormal hK M _ zero_le_one fun k _ => ?_
  rw [Complex.norm_exp]; simp [hz]

/-- On `z.re = 1`, `traceNorm (holoSchmidtOp T M α z) ≤ ∑ k ∈ activeIdx T M, s_k(T)^α`. -/
theorem traceNorm_holoSchmidtOp_le {T : H₁ →L[ℂ] H₂} (hK : IsCompactOperator T)
    (M : ℕ) (α : ℝ) {z : ℂ} (hz : z.re = 1) :
    traceNorm (holoSchmidtOp T M α z) ≤ ∑ k ∈ activeIdx T M, singularValue T k ^ α := by
  refine (traceNorm_sum_rankOne_le hK M _).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun k hk => ?_
  have hpos : 0 < singularValue T k :=
    lt_of_le_of_ne (singularValue_nonneg T k) (Ne.symm (Finset.mem_filter.mp hk).2)
  rw [Complex.norm_exp]
  have hre : (z * ((α * Real.log (singularValue T k) : ℝ) : ℂ)).re =
      α * Real.log (singularValue T k) := by simp [hz]
  rw [hre, Real.rpow_def_of_pos hpos, mul_comm]

/-- At a real point `t` with `α * t = 1`, `holoSchmidtOp T M α (t : ℂ) = schmidtPartialSum T M`. -/
theorem holoSchmidtOp_eq_schmidtPartialSum (T : H₁ →L[ℂ] H₂)
    (M : ℕ) {α t : ℝ} (hαt : α * t = 1) :
    holoSchmidtOp T M α (t : ℂ) = schmidtPartialSum T M := by
  unfold holoSchmidtOp schmidtPartialSum activeIdx
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range M) (fun k => singularValue T k ≠ 0)]
  have h0 : ∑ k ∈ (Finset.range M).filter (fun k => ¬ singularValue T k ≠ 0),
      (singularValue T k : ℂ) • rankOne ℂ (schmidtLeftVec T k) (schmidtRightVec T k) = 0 :=
    Finset.sum_eq_zero fun k hk => by
      have hsk0 : singularValue T k = 0 := by simpa using (Finset.mem_filter.mp hk).2
      simp [hsk0]
  rw [h0, add_zero]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hpos : 0 < singularValue T k :=
    lt_of_le_of_ne (singularValue_nonneg T k) (Ne.symm (Finset.mem_filter.mp hk).2)
  congr 1
  rw [← Complex.ofReal_mul, ← Complex.ofReal_exp]
  congr 1
  have hmul : t * (α * Real.log (singularValue T k)) = Real.log (singularValue T k) := by
    calc t * (α * Real.log (singularValue T k))
        = (α * t) * Real.log (singularValue T k) := by ring
      _ = Real.log (singularValue T k) := by rw [hαt, one_mul]
  rw [hmul, Real.exp_log hpos]

/-- `schmidtPartialSum F r = F` whenever `HasRankLe F r`. -/
theorem schmidtPartialSum_eq_self_of_hasRankLe {F : H₁ →L[ℂ] H₂} {r : ℕ}
    (hF : HasRankLe F r) : schmidtPartialSum F r = F := by
  have h0 : ‖F - schmidtPartialSum F r‖ = 0 := by
    rw [norm_sub_schmidtPartialSum hF.isCompactOperator r,
      singularValue_eq_zero_of_hasRankLe hF le_rfl]
  exact (sub_eq_zero.mp (norm_eq_zero.mp h0)).symm

/-- Truncating a Schatten operator via `schmidtPartialSum` never increases its Schatten norm:
`‖schmidtPartialSum T M‖_p ≤ ‖T‖_p` (`p > 0`). -/
theorem schattenNorm_schmidtPartialSum_le {p : ℝ} (hp : 0 < p)
    {T : H₁ →L[ℂ] H₂} (hT : IsSchatten p T) (M : ℕ) :
    schattenNorm p (schmidtPartialSum T M) ≤ schattenNorm p T := by
  let P : H₁ →L[ℂ] H₁ := ∑ k ∈ activeIdx T M,
    (1 : ℂ) • rankOne ℂ (schmidtRightVec T k) (schmidtRightVec T k)
  have hTP : T ∘L P = schmidtPartialSum T M := by
    ext x
    simp only [P, schmidtPartialSum, comp_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply,
      rankOne_apply, map_sum, map_smul, one_smul]
    unfold activeIdx
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range M) (fun k => singularValue T k ≠ 0)]
    have h0 : ∑ k ∈ (Finset.range M).filter (fun k => ¬ singularValue T k ≠ 0),
        (singularValue T k : ℂ) • ⟪schmidtRightVec T k, x⟫_ℂ • schmidtLeftVec T k = 0 :=
      Finset.sum_eq_zero fun k hk => by
        have hsk0 : singularValue T k = 0 := by simpa using (Finset.mem_filter.mp hk).2
        simp [hsk0]
    rw [h0, add_zero]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [apply_schmidtRightVec hT.1 k, smul_comm]
  have hP_norm : ‖P‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
    rw [one_mul]
    have hsq : ‖P x‖ ^ 2 = ∑ k ∈ activeIdx T M, ‖⟪schmidtRightVec T k, x⟫_ℂ‖ ^ 2 := by
      have hinner : ⟪P x, P x⟫_ℂ =
          ∑ k ∈ activeIdx T M, ((‖⟪schmidtRightVec T k, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
        simp only [P, FunLike.coe_sum, Finset.sum_apply, rankOne_apply, one_smul, sum_inner]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hpos : singularValue T k ≠ 0 := (Finset.mem_filter.mp hk).2
        rw [inner_sum, Finset.sum_eq_single k]
        · rw [inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K,
            norm_schmidtRightVec_of_ne_zero hT.1 hpos]
          simp only [RCLike.ofReal_one, one_pow, mul_one]
          rw [Complex.conj_mul']; push_cast; rfl
        · intro j _ hjk
          rw [inner_smul_left, inner_smul_right, inner_schmidtRightVec_eq_zero_of_ne hT.1 hjk.symm]
          simp
        · intro hnot; exact absurd hk hnot
      have hre := congrArg Complex.re hinner
      have hself : (⟪P x, P x⟫_ℂ).re = ‖P x‖ ^ 2 := by
        simpa [-Complex.ofReal_pow] using (inner_self_eq_norm_sq (𝕜 := ℂ) (P x))
      rw [hself, Complex.re_sum] at hre
      simpa only [Complex.ofReal_re] using hre
    have hle : ‖P x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [hsq]
      exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun _ _ _ => sq_nonneg _).trans (sum_norm_inner_schmidtRightVec_le hT.1 M x)
    nlinarith [norm_nonneg (P x), norm_nonneg x]
  rw [← hTP]
  exact (schattenNorm_comp_right_le hp hT P).trans
    ((mul_le_mul_of_nonneg_right hP_norm (schattenNorm_nonneg p T)).trans_eq (one_mul _))

end HoloInterpolationCore

/-! ### Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: on `ℂ`, `holoSchmidtOp id 1 2 (1/2) = id` and `‖holoSchmidtOp id 1 2 (I)‖ ≤ 1`. -/
example :
    holoSchmidtOp (ContinuousLinearMap.id ℂ ℂ) 1 2 ((1 / 2 : ℝ) : ℂ) = ContinuousLinearMap.id ℂ ℂ ∧
      ‖holoSchmidtOp (ContinuousLinearMap.id ℂ ℂ) 1 2 Complex.I‖ ≤ 1 := by
  have hrank : HasRankLe (ContinuousLinearMap.id ℂ ℂ) 1 :=
    ⟨inferInstance, (Submodule.finrank_le _).trans (by simp)⟩
  refine ⟨?_, norm_holoSchmidtOp_le_one hrank.isCompactOperator 1 2 (by simp)⟩
  rw [holoSchmidtOp_eq_schmidtPartialSum _ 1 (by norm_num),
    schmidtPartialSum_eq_self_of_hasRankLe hrank]

end Foundations.LibOp
