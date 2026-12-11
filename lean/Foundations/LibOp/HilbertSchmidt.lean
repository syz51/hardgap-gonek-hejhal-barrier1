/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
/-
Foundations of `Lib-Op` (`standalone formalization`, Milestone M2):
Hilbert–Schmidt Class `S_2(H₁, H₂)`, Basis-Independent HS Norm & HS Inner Product.

For bounded operators `T : H₁ →L[ℂ] H₂` between complex Hilbert spaces:
1. Defines `IsHilbertSchmidt T := IsSchatten 2 T` and `hsNorm T := schattenNorm 2 T`, with
   exact compatibility `isHilbertSchmidt_iff_isSchatten_two`.
2. Proves automatic compactness from a square-summable basis bound:
   `Summable (fun i => ‖T (b i)‖ ^ 2) → IsCompactOperator T` for any `b : HilbertBasis ι ℂ H₁`.
3. Proves the **basis-independent Hilbert–Schmidt characterization**:
   `IsHilbertSchmidt T ↔ Summable (fun i => ‖T (b i)‖ ^ 2)` and
   `hsNorm T ^ 2 = ∑' i, ‖T (b i)‖ ^ 2 = ∑' n, singularValue T n ^ 2` for every
   `b : HilbertBasis ι ℂ H₁` (and every finite `OrthonormalBasis ι ℂ H₁`), plus
   `∑' i, ‖T (b₁ i)‖ ^ 2 = ∑' j, ‖(T†) (b₂ j)‖ ^ 2`.
4. Defines the basis-independent **Hilbert–Schmidt inner product** `hsInner S T : ℂ` via
   polarization, proves `hsInner S T = ∑' i, ⟪S (b i), T (b i)⟫_ℂ` for every basis `b`,
   sesquilinearity, conjugate symmetry, `hsInner T T = (hsNorm T ^ 2 : ℂ)`,
   **Cauchy–Schwarz** `‖hsInner S T‖ ≤ hsNorm S * hsNorm T`, `hsInner (S†) (T†) = hsInner T S`,
   and exact rank-one formulas.
-/
import Foundations.LibOp.SchattenBasic
import Mathlib.Analysis.InnerProductSpace.l2Space

set_option autoImplicit false

namespace Foundations.LibOp

open ContinuousLinearMap InnerProductSpace Filter Topology
open scoped InnerProduct ENNReal

section HilbertSchmidtCore

variable {H₀ H₁ H₂ H₃ : Type*}
  [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
  [NormedAddCommGroup H₃] [InnerProductSpace ℂ H₃] [CompleteSpace H₃]

/-- `IsHilbertSchmidt T` holds when `T : H₁ →L[ℂ] H₂` lies in the Schatten class `S_2`. -/
def IsHilbertSchmidt (T : H₁ →L[ℂ] H₂) : Prop :=
  IsSchatten 2 T

/-- The Hilbert–Schmidt norm `‖T‖_2 := schattenNorm 2 T`. -/
noncomputable def hsNorm (T : H₁ →L[ℂ] H₂) : ℝ :=
  schattenNorm 2 T

/-- Exact bridge `IsHilbertSchmidt T ↔ IsSchatten 2 T`. -/
theorem isHilbertSchmidt_iff_isSchatten_two (T : H₁ →L[ℂ] H₂) :
    IsHilbertSchmidt T ↔ IsSchatten 2 T := Iff.rfl

theorem IsHilbertSchmidt.isCompactOperator {T : H₁ →L[ℂ] H₂} (hT : IsHilbertSchmidt T) :
    IsCompactOperator T := hT.1

theorem hsNorm_nonneg (T : H₁ →L[ℂ] H₂) : 0 ≤ hsNorm T :=
  schattenNorm_nonneg 2 T

/-- `‖T‖_2 ^ 2 = ∑'_n s_n(T) ^ 2`. -/
theorem hsNorm_sq_eq_tsum_singularValue (T : H₁ →L[ℂ] H₂) :
    hsNorm T ^ 2 = ∑' n : ℕ, singularValue T n ^ 2 := by
  have h := schattenNorm_rpow (p := 2) (by norm_num) T
  simpa only [hsNorm, Real.rpow_two] using h

theorem norm_le_hsNorm {T : H₁ →L[ℂ] H₂} (hT : IsHilbertSchmidt T) : ‖T‖ ≤ hsNorm T :=
  norm_le_schattenNorm (by norm_num) hT

theorem isHilbertSchmidt_zero : IsHilbertSchmidt (0 : H₁ →L[ℂ] H₂) :=
  isSchatten_zero (by norm_num)

theorem hsNorm_zero : hsNorm (0 : H₁ →L[ℂ] H₂) = 0 :=
  schattenNorm_zero (by norm_num)

theorem hsNorm_eq_zero_iff {T : H₁ →L[ℂ] H₂} (hT : IsHilbertSchmidt T) :
    hsNorm T = 0 ↔ T = 0 :=
  schattenNorm_eq_zero_iff (by norm_num) hT

theorem IsHilbertSchmidt.add {S T : H₁ →L[ℂ] H₂}
    (hS : IsHilbertSchmidt S) (hT : IsHilbertSchmidt T) : IsHilbertSchmidt (S + T) :=
  IsSchatten.add (by norm_num) hS hT

theorem IsHilbertSchmidt.sub {S T : H₁ →L[ℂ] H₂}
    (hS : IsHilbertSchmidt S) (hT : IsHilbertSchmidt T) : IsHilbertSchmidt (S - T) :=
  IsSchatten.sub (by norm_num) hS hT

theorem IsHilbertSchmidt.neg {T : H₁ →L[ℂ] H₂} (hT : IsHilbertSchmidt T) :
    IsHilbertSchmidt (-T) :=
  IsSchatten.neg hT

theorem IsHilbertSchmidt.smul {T : H₁ →L[ℂ] H₂} (hT : IsHilbertSchmidt T) (c : ℂ) :
    IsHilbertSchmidt (c • T) :=
  IsSchatten.smul hT c

theorem IsHilbertSchmidt.adjoint {T : H₁ →L[ℂ] H₂} (hT : IsHilbertSchmidt T) :
    IsHilbertSchmidt (T†) :=
  IsSchatten.adjoint hT

theorem hsNorm_adjoint {T : H₁ →L[ℂ] H₂} (hK : IsCompactOperator T) :
    hsNorm (T†) = hsNorm T :=
  schattenNorm_adjoint hK

theorem hsNorm_smul {T : H₁ →L[ℂ] H₂} (hK : IsCompactOperator T) (c : ℂ) :
    hsNorm (c • T) = ‖c‖ * hsNorm T :=
  schattenNorm_smul (by norm_num) hK c

theorem hsNorm_add_le {S T : H₁ →L[ℂ] H₂}
    (hS : IsHilbertSchmidt S) (hT : IsHilbertSchmidt T) :
    hsNorm (S + T) ≤ hsNorm S + hsNorm T :=
  schattenNorm_add_le (by norm_num) hS hT

theorem IsHilbertSchmidt.comp_left {T : H₁ →L[ℂ] H₂} (hT : IsHilbertSchmidt T)
    (A : H₂ →L[ℂ] H₃) : IsHilbertSchmidt (A ∘L T) :=
  IsSchatten.comp_left (by norm_num) hT A

theorem IsHilbertSchmidt.comp_right {T : H₁ →L[ℂ] H₂} (hT : IsHilbertSchmidt T)
    (B : H₀ →L[ℂ] H₁) : IsHilbertSchmidt (T ∘L B) :=
  IsSchatten.comp_right (by norm_num) hT B

theorem hsNorm_comp_le {T : H₁ →L[ℂ] H₂} (hT : IsHilbertSchmidt T)
    (A : H₂ →L[ℂ] H₃) (B : H₀ →L[ℂ] H₁) :
    hsNorm (A ∘L T ∘L B) ≤ ‖A‖ * ‖B‖ * hsNorm T :=
  schattenNorm_comp_le (by norm_num) hT A B

/-! ### Parseval Identities & Basis-Independent Hilbert–Schmidt Characterization -/

omit [CompleteSpace H₁] in
/-- Parseval identity for a Hilbert basis: `∑'_i ‖⟪b i, x⟫‖^2 = ‖x‖^2`. -/
theorem hilbertBasis_hasSum_norm_sq_inner {ι : Type*} (b : HilbertBasis ι ℂ H₁) (x : H₁) :
    HasSum (fun i : ι => ‖⟪b i, x⟫_ℂ‖ ^ 2) (‖x‖ ^ 2) := by
  have h := (b.hasSum_inner_mul_inner x x).map Complex.reAddGroupHom Complex.continuous_re
  have hfun : (fun i : ι => Complex.reAddGroupHom (⟪x, b i⟫_ℂ * ⟪b i, x⟫_ℂ)) =
      fun i => ‖⟪b i, x⟫_ℂ‖ ^ 2 := by
    ext i
    change (⟪x, b i⟫_ℂ * ⟪b i, x⟫_ℂ).re = ‖⟪b i, x⟫_ℂ‖ ^ 2
    rw [← inner_conj_symm (x := x) (y := b i), Complex.conj_mul',
      ← Complex.ofReal_pow, Complex.ofReal_re]
  have hlim : Complex.reAddGroupHom ⟪x, x⟫_ℂ = ‖x‖ ^ 2 := by
    change (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2
    simpa [-Complex.ofReal_pow] using (inner_self_eq_norm_sq (𝕜 := ℂ) x)
  rwa [Function.comp_def, hfun, hlim] at h

/-- Pointwise Schmidt Parseval identity: for compact `T : H₁ →L[ℂ] H₂` and every `x : H₁`,
`HasSum (fun n => s_n(T)^2 * ‖⟪u_n, x⟫‖^2) (‖T x‖^2)`. -/
theorem hasSum_sq_norm_apply_schmidt {T : H₁ →L[ℂ] H₂} (hK : IsCompactOperator T) (x : H₁) :
    HasSum (fun n : ℕ => singularValue T n ^ 2 * ‖⟪schmidtRightVec T n, x⟫_ℂ‖ ^ 2) (‖T x‖ ^ 2) := by
  have hpart : ∀ N : ℕ, ‖schmidtPartialSum T N x‖ ^ 2 =
      ∑ n ∈ Finset.range N, singularValue T n ^ 2 * ‖⟪schmidtRightVec T n, x⟫_ℂ‖ ^ 2 := by
    intro N
    have hinner : ⟪schmidtPartialSum T N x, schmidtPartialSum T N x⟫_ℂ =
        ∑ n ∈ Finset.range N, ((singularValue T n ^ 2 * ‖⟪schmidtRightVec T n, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      simp only [schmidtPartialSum, FunLike.coe_sum, Finset.sum_apply, smul_apply, rankOne_apply,
        sum_inner]
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [inner_sum, Finset.sum_eq_single n]
      · by_cases hs : singularValue T n = 0
        · simp [hs]
        · rw [inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right,
            inner_self_eq_norm_sq_to_K, norm_schmidtLeftVec_of_ne_zero hK hs]
          simp only [Complex.conj_ofReal, RCLike.ofReal_one, one_pow, mul_one]
          have h1 : (singularValue T n : ℂ) * (starRingEnd ℂ ⟪schmidtRightVec T n, x⟫_ℂ *
              ((singularValue T n : ℂ) * ⟪schmidtRightVec T n, x⟫_ℂ)) =
              ((singularValue T n : ℂ) ^ 2) *
                (starRingEnd ℂ ⟪schmidtRightVec T n, x⟫_ℂ * ⟪schmidtRightVec T n, x⟫_ℂ) := by ring
          rw [h1, Complex.conj_mul']
          push_cast; rfl
      · intro k _ hkn
        rw [inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right,
          inner_schmidtLeftVec_eq_zero_of_ne hK hkn.symm]
        simp
      · intro hnot; exact absurd hn hnot
    have hre := congrArg Complex.re hinner
    have hself : (⟪schmidtPartialSum T N x, schmidtPartialSum T N x⟫_ℂ).re =
        ‖schmidtPartialSum T N x‖ ^ 2 := by
      simpa [-Complex.ofReal_pow] using (inner_self_eq_norm_sq (𝕜 := ℂ) (schmidtPartialSum T N x))
    rw [hself, Complex.re_sum] at hre
    simpa only [Complex.ofReal_re] using hre
  have hlim : Tendsto (fun N => ∑ n ∈ Finset.range N,
      singularValue T n ^ 2 * ‖⟪schmidtRightVec T n, x⟫_ℂ‖ ^ 2) atTop (𝓝 (‖T x‖ ^ 2)) := by
    have heq : (fun N => ∑ n ∈ Finset.range N,
        singularValue T n ^ 2 * ‖⟪schmidtRightVec T n, x⟫_ℂ‖ ^ 2) =
        fun N => ‖schmidtPartialSum T N x‖ ^ 2 := by
      ext N; exact (hpart N).symm
    rw [heq]
    have happly : Tendsto (fun N => schmidtPartialSum T N x) atTop (𝓝 (T x)) :=
      ((ContinuousLinearMap.apply ℂ H₂ x).continuous.tendsto T).comp (tendsto_schmidtPartialSum hK)
    exact ((continuous_norm.pow 2).tendsto (T x)).comp happly
  exact (hasSum_iff_tendsto_nat_of_nonneg (fun n => mul_nonneg (sq_nonneg _) (sq_nonneg _)) _).mpr hlim

/-- **Automatic Compactness from Square-Summable Basis Action:**
If `∑'_i ‖T (b i)‖^2 < ∞` for some `HilbertBasis ι ℂ H₁`, then `T` is compact. -/
theorem isCompactOperator_of_summable_basis_norm_sq {ι : Type*}
    (b : HilbertBasis ι ℂ H₁) {T : H₁ →L[ℂ] H₂}
    (hsum : Summable (fun i : ι => ‖T (b i)‖ ^ 2)) :
    IsCompactOperator T := by
  classical
  rw [isCompactOperator_iff_mem_closure_finiteRank, Metric.mem_closure_iff]
  intro ε hε
  have hhas := hsum.hasSum
  rw [HasSum, SummationFilter.unconditional_filter, Metric.tendsto_atTop] at hhas
  obtain ⟨s₀, hs₀⟩ := hhas (ε ^ 2 / 4) (by positivity)
  let F : H₁ →L[ℂ] H₂ := ∑ i ∈ s₀, (1 : ℂ) • rankOne ℂ (T (b i)) (b i)
  refine ⟨F, ⟨s₀.card, hasRankLe_finset_sum_rankOne s₀ (fun _ => (1 : ℂ)) (fun i => T (b i)) b⟩, ?_⟩
  rw [dist_eq_norm]
  have hnorm : ‖T - F‖ ≤ ε / 2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
    have htail_sq : ∑' i : ι, (if i ∈ s₀ then (0 : ℝ) else ‖T (b i)‖ ^ 2) ≤ ε ^ 2 / 4 := by
      have hfin : ∑ i ∈ s₀, ‖T (b i)‖ ^ 2 +
          ∑' i : ι, (if i ∈ s₀ then (0 : ℝ) else ‖T (b i)‖ ^ 2) =
          ∑' i : ι, ‖T (b i)‖ ^ 2 := by
        have h1 : Summable (fun i : ι => if i ∈ s₀ then ‖T (b i)‖ ^ 2 else 0) :=
          summable_of_ne_finset_zero (s := s₀) fun i hi => by simp [hi]
        have h2 : Summable (fun i : ι => if i ∈ s₀ then (0 : ℝ) else ‖T (b i)‖ ^ 2) :=
          Summable.of_nonneg_of_le (fun i => by split_ifs <;> positivity)
            (fun i => by by_cases hi : i ∈ s₀ <;> simp [hi]) hsum
        have hsum1 : ∑ i ∈ s₀, ‖T (b i)‖ ^ 2 =
            ∑' i : ι, (if i ∈ s₀ then ‖T (b i)‖ ^ 2 else 0) := by
          rw [tsum_eq_sum (s := s₀) (fun i hi => by simp [hi])]
          exact Finset.sum_congr rfl fun i hi => by simp [hi]
        rw [hsum1, ← h1.tsum_add h2]
        refine tsum_congr fun i => ?_
        split_ifs <;> simp
      have hdist := hs₀ s₀ le_rfl
      rw [Real.dist_eq] at hdist
      have hle := (abs_lt.mp hdist).1
      linarith
    have hrepr : HasSum (fun i : ι => (if i ∈ s₀ then (0 : H₂) else ⟪b i, x⟫_ℂ • T (b i)))
        ((T - F) x) := by
      have hTx : HasSum (fun i : ι => ⟪b i, x⟫_ℂ • T (b i)) (T x) := by
        have h1 := (b.hasSum_repr x).mapL T
        convert h1 using 1
        ext i
        rw [b.repr_apply_apply, map_smul]
      have hFx : HasSum (fun i : ι => if i ∈ s₀ then ⟪b i, x⟫_ℂ • T (b i) else 0) (F x) := by
        have hsum_eq : ∑ i ∈ s₀, (if i ∈ s₀ then ⟪b i, x⟫_ℂ • T (b i) else 0) = F x := by
          have h1 : ∑ i ∈ s₀, (if i ∈ s₀ then ⟪b i, x⟫_ℂ • T (b i) else 0) =
              ∑ i ∈ s₀, ⟪b i, x⟫_ℂ • T (b i) :=
            Finset.sum_congr rfl fun i hi => by simp [hi]
          rw [h1]
          simp [F, rankOne_apply]
        rw [← hsum_eq]
        exact hasSum_sum_of_ne_finset_zero (s := s₀) fun i hi => by simp [hi]
      have hsub := hTx.sub hFx
      convert hsub using 1
      ext i
      split_ifs <;> simp
    have hnorm_sum : Summable (fun i : ι =>
        ‖if i ∈ s₀ then (0 : H₂) else ⟪b i, x⟫_ℂ • T (b i)‖) := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => ?_)
        ((hilbertBasis_hasSum_norm_sq_inner b x).summable.add hsum |>.mul_left (1 / 2 : ℝ))
      split_ifs
      · rw [norm_zero]; positivity
      · rw [norm_smul]
        have hsq : 0 ≤ (‖⟪b i, x⟫_ℂ‖ - ‖T (b i)‖) ^ 2 := sq_nonneg _
        nlinarith
    have hle_tsum : ‖(T - F) x‖ ≤ ∑' i : ι, ‖if i ∈ s₀ then (0 : H₂) else ⟪b i, x⟫_ℂ • T (b i)‖ := by
      have h1 := norm_tsum_le_tsum_norm hnorm_sum
      rwa [hrepr.tsum_eq] at h1
    have hcs : ∑' i : ι, ‖if i ∈ s₀ then (0 : H₂) else ⟪b i, x⟫_ℂ • T (b i)‖ ≤
        (∑' i : ι, (if i ∈ s₀ then (0 : ℝ) else ‖T (b i)‖) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) *
          (∑' i : ι, ‖⟪b i, x⟫_ℂ‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
      have hf : Summable (fun i : ι => (if i ∈ s₀ then (0 : ℝ) else ‖T (b i)‖) ^ (2 : ℝ)) := by
        have hrew : (fun i : ι => (if i ∈ s₀ then (0 : ℝ) else ‖T (b i)‖) ^ (2 : ℝ)) =
            fun i => if i ∈ s₀ then 0 else ‖T (b i)‖ ^ 2 := by
          ext i; split_ifs <;> simp
        rw [hrew]
        exact Summable.of_nonneg_of_le (fun i => by split_ifs <;> positivity)
          (fun i => by by_cases hi : i ∈ s₀ <;> simp [hi]) hsum
      have hg : Summable (fun i : ι => ‖⟪b i, x⟫_ℂ‖ ^ (2 : ℝ)) := by
        simpa only [Real.rpow_two] using (hilbertBasis_hasSum_norm_sq_inner b x).summable
      have hholder := Real.inner_le_Lp_mul_Lq_tsum_of_nonneg Real.HolderConjugate.two_two
        (fun i => by split_ifs <;> positivity) (fun _ => norm_nonneg _) hf hg
      have hfun : (fun i : ι => ‖if i ∈ s₀ then (0 : H₂) else ⟪b i, x⟫_ℂ • T (b i)‖) =
          fun i => (if i ∈ s₀ then (0 : ℝ) else ‖T (b i)‖) * ‖⟪b i, x⟫_ℂ‖ := by
        ext i; split_ifs <;> simp [norm_smul, mul_comm]
      rw [hfun]
      exact hholder
    have hfac1 : (∑' i : ι, (if i ∈ s₀ then (0 : ℝ) else ‖T (b i)‖) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) ≤
        ε / 2 := by
      have hrew : (fun i : ι => (if i ∈ s₀ then (0 : ℝ) else ‖T (b i)‖) ^ (2 : ℝ)) =
          fun i => if i ∈ s₀ then 0 else ‖T (b i)‖ ^ 2 := by
        ext i; split_ifs <;> simp
      rw [hrew, ← Real.sqrt_eq_rpow]
      calc Real.sqrt (∑' i : ι, if i ∈ s₀ then 0 else ‖T (b i)‖ ^ 2)
          ≤ Real.sqrt (ε ^ 2 / 4) := Real.sqrt_le_sqrt htail_sq
        _ = ε / 2 := by
            rw [show ε ^ 2 / 4 = (ε / 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    have hfac2 : (∑' i : ι, ‖⟪b i, x⟫_ℂ‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) = ‖x‖ := by
      simp only [Real.rpow_two, (hilbertBasis_hasSum_norm_sq_inner b x).tsum_eq,
        ← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg x)]
    calc ‖(T - F) x‖
        ≤ (∑' i : ι, (if i ∈ s₀ then (0 : ℝ) else ‖T (b i)‖) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) * ‖x‖ :=
          hle_tsum.trans (hcs.trans_eq (by rw [hfac2]))
      _ ≤ (ε / 2) * ‖x‖ := mul_le_mul_of_nonneg_right hfac1 (norm_nonneg x)
  linarith [norm_sub_rev F T]

/-- Core `ENNReal` Tonelli identity for compact operators:
`∑'_i ofReal ‖T (b i)‖^2 = ∑'_n ofReal (s_n(T)^2)` for ANY `HilbertBasis ι ℂ H₁`. -/
private theorem ennreal_tsum_norm_apply_sq_eq {ι : Type*} (b : HilbertBasis ι ℂ H₁)
    {T : H₁ →L[ℂ] H₂} (hK : IsCompactOperator T) :
    ∑' i : ι, ENNReal.ofReal (‖T (b i)‖ ^ 2) =
      ∑' n : ℕ, ENNReal.ofReal (singularValue T n ^ 2) := by
  have hinner : ∀ i : ι, ENNReal.ofReal (‖T (b i)‖ ^ 2) =
      ∑' n : ℕ, ENNReal.ofReal (singularValue T n ^ 2 * ‖⟪schmidtRightVec T n, b i⟫_ℂ‖ ^ 2) := by
    intro i
    have h := hasSum_sq_norm_apply_schmidt hK (b i)
    rw [← h.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) h.summable]
  calc ∑' i : ι, ENNReal.ofReal (‖T (b i)‖ ^ 2)
      = ∑' i : ι, ∑' n : ℕ,
          ENNReal.ofReal (singularValue T n ^ 2 * ‖⟪schmidtRightVec T n, b i⟫_ℂ‖ ^ 2) :=
        tsum_congr hinner
    _ = ∑' n : ℕ, ∑' i : ι,
          ENNReal.ofReal (singularValue T n ^ 2 * ‖⟪schmidtRightVec T n, b i⟫_ℂ‖ ^ 2) :=
        tsum_comm
    _ = ∑' n : ℕ, ENNReal.ofReal (singularValue T n ^ 2) := by
        refine tsum_congr fun n => ?_
        have hmul : (fun i : ι =>
            ENNReal.ofReal (singularValue T n ^ 2 * ‖⟪schmidtRightVec T n, b i⟫_ℂ‖ ^ 2)) =
            fun i => ENNReal.ofReal (singularValue T n ^ 2) *
              ENNReal.ofReal (‖⟪b i, schmidtRightVec T n⟫_ℂ‖ ^ 2) := by
          ext i
          rw [ENNReal.ofReal_mul (sq_nonneg _), ← inner_conj_symm (x := b i), RCLike.norm_conj]
        rw [hmul, ENNReal.tsum_mul_left]
        have hpar := hilbertBasis_hasSum_norm_sq_inner b (schmidtRightVec T n)
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hpar.summable, hpar.tsum_eq]
        by_cases hs : singularValue T n = 0
        · simp [hs]
        · rw [norm_schmidtRightVec_of_ne_zero hK hs]; simp

/-- Helper: a nonnegative real family whose `ENNReal.ofReal` `tsum` is finite is `Summable`. -/
private theorem summable_of_tsum_ofReal_ne_top {ι : Type*} {f : ι → ℝ}
    (hf : ∀ i, 0 ≤ f i) (hfin : ∑' i : ι, ENNReal.ofReal (f i) ≠ ⊤) :
    Summable f := by
  refine summable_of_sum_le (c := (∑' i : ι, ENNReal.ofReal (f i)).toReal) hf fun s => ?_
  have hle : ENNReal.ofReal (∑ i ∈ s, f i) ≤ ∑' i : ι, ENNReal.ofReal (f i) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => hf i)]
    exact sum_le_tsum s
  exact (ENNReal.ofReal_le_iff_le_toReal hfin).mp hle

/-- **Basis-Independent Hilbert–Schmidt Characterization:**
For EVERY `b : HilbertBasis ι ℂ H₁` and EVERY bounded `T : H₁ →L[ℂ] H₂`,
`IsHilbertSchmidt T ↔ Summable (fun i => ‖T (b i)‖ ^ 2)`. -/
theorem isHilbertSchmidt_iff_summable_basis {ι : Type*} (b : HilbertBasis ι ℂ H₁)
    (T : H₁ →L[ℂ] H₂) :
    IsHilbertSchmidt T ↔ Summable (fun i : ι => ‖T (b i)‖ ^ 2) := by
  constructor
  · intro hT
    have hfin : ∑' n : ℕ, ENNReal.ofReal (singularValue T n ^ 2) ≠ ⊤ := by
      have hsum : Summable (fun n : ℕ => singularValue T n ^ 2) := by
        simpa only [Real.rpow_two] using hT.2
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hsum]
      exact ENNReal.ofReal_ne_top
    rw [← ennreal_tsum_norm_apply_sq_eq b hT.1] at hfin
    exact summable_of_tsum_ofReal_ne_top (fun _ => sq_nonneg _) hfin
  · intro hsum
    have hK := isCompactOperator_of_summable_basis_norm_sq b hsum
    have hfin : ∑' i : ι, ENNReal.ofReal (‖T (b i)‖ ^ 2) ≠ ⊤ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hsum]
      exact ENNReal.ofReal_ne_top
    rw [ennreal_tsum_norm_apply_sq_eq b hK] at hfin
    have hsv := summable_of_tsum_ofReal_ne_top (fun _ => sq_nonneg _) hfin
    refine ⟨hK, ?_⟩
    simpa only [Real.rpow_two] using hsv

/-- **Basis-Independent Hilbert–Schmidt Norm Identity:**
For EVERY `b : HilbertBasis ι ℂ H₁` and every `T ∈ S_2`,
`hsNorm T ^ 2 = ∑' i, ‖T (b i)‖ ^ 2`. -/
theorem hsNorm_sq_eq_tsum_basis {ι : Type*} (b : HilbertBasis ι ℂ H₁)
    {T : H₁ →L[ℂ] H₂} (hT : IsHilbertSchmidt T) :
    hsNorm T ^ 2 = ∑' i : ι, ‖T (b i)‖ ^ 2 := by
  have hsum_b := (isHilbertSchmidt_iff_summable_basis b T).mp hT
  have hsum_s : Summable (fun n : ℕ => singularValue T n ^ 2) := by
    simpa only [Real.rpow_two] using hT.2
  have heq := ennreal_tsum_norm_apply_sq_eq b hT.1
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hsum_b,
    ← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hsum_s] at heq
  have hreal := ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg fun _ => sq_nonneg _)
    (tsum_nonneg fun _ => sq_nonneg _) |>.mp heq
  rw [hsNorm_sq_eq_tsum_singularValue, ← hreal]

/-- Finite-dimensional `OrthonormalBasis` specialization: every operator is Hilbert–Schmidt and
`hsNorm T ^ 2 = ∑ i, ‖T (b i)‖ ^ 2`. -/
theorem isHilbertSchmidt_of_orthonormalBasis {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℂ H₁) (T : H₁ →L[ℂ] H₂) :
    IsHilbertSchmidt T :=
  (isHilbertSchmidt_iff_summable_basis b.toHilbertBasis T).mpr (hasSum_fintype _).summable

theorem hsNorm_sq_eq_sum_orthonormalBasis {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℂ H₁) (T : H₁ →L[ℂ] H₂) :
    hsNorm T ^ 2 = ∑ i : ι, ‖T (b i)‖ ^ 2 := by
  have h := hsNorm_sq_eq_tsum_basis b.toHilbertBasis (isHilbertSchmidt_of_orthonormalBasis b T)
  simpa [OrthonormalBasis.coe_toHilbertBasis, tsum_fintype] using h

/-- Adjoint basis symmetry: `∑'_i ‖T (b₁ i)‖^2 = ∑'_j ‖(T†) (b₂ j)‖^2` for `T ∈ S_2`. -/
theorem tsum_norm_apply_sq_eq_adjoint {ι₁ ι₂ : Type*}
    (b₁ : HilbertBasis ι₁ ℂ H₁) (b₂ : HilbertBasis ι₂ ℂ H₂)
    {T : H₁ →L[ℂ] H₂} (hT : IsHilbertSchmidt T) :
    ∑' i : ι₁, ‖T (b₁ i)‖ ^ 2 = ∑' j : ι₂, ‖(T†) (b₂ j)‖ ^ 2 := by
  rw [← hsNorm_sq_eq_tsum_basis b₁ hT, ← hsNorm_sq_eq_tsum_basis b₂ hT.adjoint,
    hsNorm_adjoint hT.1]

/-! ### Hilbert–Schmidt Inner Product & Cauchy–Schwarz -/

/-- Basis-independent Hilbert–Schmidt inner product `⟨S, T⟩_HS`, defined via polarization of
`hsNorm` (matches Mathlib's sesquilinearity: conjugate-linear in `S`, linear in `T`). -/
noncomputable def hsInner (S T : H₁ →L[ℂ] H₂) : ℂ :=
  (1 / 4 : ℂ) *
    (((hsNorm (S + T) ^ 2 - hsNorm (S - T) ^ 2 : ℝ) : ℂ) +
      Complex.I * ((hsNorm (S - Complex.I • T) ^ 2 - hsNorm (S + Complex.I • T) ^ 2 : ℝ) : ℂ))

omit [CompleteSpace H₂] in
/-- Pointwise complex polarization identity for `⟪x, y⟫_ℂ`. -/
private lemma inner_eq_polarization (x y : H₂) :
    ⟪x, y⟫_ℂ = (1 / 4 : ℂ) *
      (((‖x + y‖ ^ 2 - ‖x - y‖ ^ 2 : ℝ) : ℂ) +
        Complex.I * ((‖x - Complex.I • y‖ ^ 2 - ‖x + Complex.I • y‖ ^ 2 : ℝ) : ℂ)) := by
  have hre : ‖x + y‖ ^ 2 - ‖x - y‖ ^ 2 = 4 * (⟪x, y⟫_ℂ).re := by
    rw [norm_add_sq (𝕜 := ℂ) x y, norm_sub_sq (𝕜 := ℂ) x y]
    simp only [RCLike.re_to_complex]
    ring
  have him : ‖x - Complex.I • y‖ ^ 2 - ‖x + Complex.I • y‖ ^ 2 = 4 * (⟪x, y⟫_ℂ).im := by
    rw [norm_sub_sq (𝕜 := ℂ) x (Complex.I • y), norm_add_sq (𝕜 := ℂ) x (Complex.I • y),
      inner_smul_right]
    simp only [RCLike.re_to_complex, Complex.mul_re, Complex.I_re, Complex.I_im]
    ring
  rw [hre, him]
  apply Complex.ext <;> simp

/-- Absolute summability of `i ↦ ⟪S (b i), T (b i)⟫_ℂ` for `S, T ∈ S_2`. -/
theorem summable_norm_inner_basis_of_hs {ι : Type*} (b : HilbertBasis ι ℂ H₁)
    {S T : H₁ →L[ℂ] H₂} (hS : IsHilbertSchmidt S) (hT : IsHilbertSchmidt T) :
    Summable (fun i : ι => ‖⟪S (b i), T (b i)⟫_ℂ‖) := by
  have hS' := (isHilbertSchmidt_iff_summable_basis b S).mp hS
  have hT' := (isHilbertSchmidt_iff_summable_basis b T).mp hT
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => ?_)
    ((hS'.add hT').mul_left (1 / 2 : ℝ))
  have hcs := norm_inner_le_norm (𝕜 := ℂ) (S (b i)) (T (b i))
  have hsq : 0 ≤ (‖S (b i)‖ - ‖T (b i)‖) ^ 2 := sq_nonneg _
  nlinarith

theorem summable_inner_basis_of_hs {ι : Type*} (b : HilbertBasis ι ℂ H₁)
    {S T : H₁ →L[ℂ] H₂} (hS : IsHilbertSchmidt S) (hT : IsHilbertSchmidt T) :
    Summable (fun i : ι => ⟪S (b i), T (b i)⟫_ℂ) :=
  (summable_norm_inner_basis_of_hs b hS hT).of_norm

/-- **Basis-Independent Formula for `hsInner`:**
For EVERY `b : HilbertBasis ι ℂ H₁` and `S, T ∈ S_2`,
`hsInner S T = ∑' i, ⟪S (b i), T (b i)⟫_ℂ`. -/
theorem hsInner_eq_tsum_basis {ι : Type*} (b : HilbertBasis ι ℂ H₁)
    {S T : H₁ →L[ℂ] H₂} (hS : IsHilbertSchmidt S) (hT : IsHilbertSchmidt T) :
    hsInner S T = ∑' i : ι, ⟪S (b i), T (b i)⟫_ℂ := by
  have h1 := hS.add hT
  have h2 := hS.sub hT
  have h3 := hS.sub (hT.smul Complex.I)
  have h4 := hS.add (hT.smul Complex.I)
  have hs1 := (isHilbertSchmidt_iff_summable_basis b _).mp h1
  have hs2 := (isHilbertSchmidt_iff_summable_basis b _).mp h2
  have hs3 := (isHilbertSchmidt_iff_summable_basis b _).mp h3
  have hs4 := (isHilbertSchmidt_iff_summable_basis b _).mp h4
  have hc : ∀ {f : ι → ℝ}, Summable f → ∑' i : ι, (f i : ℂ) = ((∑' i : ι, f i : ℝ) : ℂ) :=
    fun hf => (Complex.ofRealCLM.map_tsum hf).symm
  have h12c : Summable (fun i : ι => ((‖(S + T) (b i)‖ ^ 2 - ‖(S - T) (b i)‖ ^ 2 : ℝ) : ℂ)) :=
    Complex.ofRealCLM.summable (hs1.sub hs2)
  have h34c : Summable (fun i : ι => ((‖(S - Complex.I • T) (b i)‖ ^ 2 - ‖(S + Complex.I • T) (b i)‖ ^ 2 : ℝ) : ℂ)) :=
    Complex.ofRealCLM.summable (hs3.sub hs4)
  unfold hsInner
  rw [hsNorm_sq_eq_tsum_basis b h1, hsNorm_sq_eq_tsum_basis b h2,
    hsNorm_sq_eq_tsum_basis b h3, hsNorm_sq_eq_tsum_basis b h4,
    ← hs1.tsum_sub hs2, ← hs3.tsum_sub hs4,
    ← hc (hs1.sub hs2), ← hc (hs3.sub hs4),
    ← tsum_mul_left, ← h12c.tsum_add (h34c.mul_left Complex.I),
    ← tsum_mul_left]
  refine tsum_congr fun i => ?_
  rw [inner_eq_polarization (S (b i)) (T (b i))]
  simp only [add_apply, sub_apply, smul_apply]

theorem hsInner_eq_sum_orthonormalBasis {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℂ H₁) (S T : H₁ →L[ℂ] H₂) :
    hsInner S T = ∑ i : ι, ⟪S (b i), T (b i)⟫_ℂ := by
  have h := hsInner_eq_tsum_basis b.toHilbertBasis
    (isHilbertSchmidt_of_orthonormalBasis b S) (isHilbertSchmidt_of_orthonormalBasis b T)
  simpa [OrthonormalBasis.coe_toHilbertBasis, tsum_fintype] using h

/-- `hsInner T T = (hsNorm T ^ 2 : ℂ)` for `T ∈ S_2`. -/
theorem hsInner_self_eq_hsNorm_sq {T : H₁ →L[ℂ] H₂} (hT : IsHilbertSchmidt T) :
    hsInner T T = ((hsNorm T ^ 2 : ℝ) : ℂ) := by
  obtain ⟨ι, b, _⟩ := exists_hilbertBasis ℂ H₁
  rw [hsInner_eq_tsum_basis b hT hT, hsNorm_sq_eq_tsum_basis b hT]
  change ∑' i : ι, ⟪T (b i), T (b i)⟫_ℂ = Complex.ofRealCLM (∑' i : ι, ‖T (b i)‖ ^ 2)
  rw [Complex.ofRealCLM.map_tsum ((isHilbertSchmidt_iff_summable_basis b T).mp hT)]
  refine tsum_congr fun i => ?_
  rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (T (b i))]
  simp [Complex.ofRealCLM_apply]

/-- Conjugate symmetry: `starRingEnd ℂ (hsInner S T) = hsInner T S`. -/
theorem hsInner_conj_symm {S T : H₁ →L[ℂ] H₂}
    (hS : IsHilbertSchmidt S) (hT : IsHilbertSchmidt T) :
    starRingEnd ℂ (hsInner S T) = hsInner T S := by
  obtain ⟨ι, b, _⟩ := exists_hilbertBasis ℂ H₁
  rw [hsInner_eq_tsum_basis b hS hT, hsInner_eq_tsum_basis b hT hS]
  change Complex.conjCLE.toContinuousLinearMap (∑' i : ι, ⟪S (b i), T (b i)⟫_ℂ) = _
  rw [Complex.conjCLE.toContinuousLinearMap.map_tsum (summable_inner_basis_of_hs b hS hT)]
  refine tsum_congr fun i => ?_
  exact inner_conj_symm _ _

theorem hsInner_add_left {S₁ S₂ T : H₁ →L[ℂ] H₂}
    (hS₁ : IsHilbertSchmidt S₁) (hS₂ : IsHilbertSchmidt S₂) (hT : IsHilbertSchmidt T) :
    hsInner (S₁ + S₂) T = hsInner S₁ T + hsInner S₂ T := by
  obtain ⟨ι, b, _⟩ := exists_hilbertBasis ℂ H₁
  rw [hsInner_eq_tsum_basis b (hS₁.add hS₂) hT, hsInner_eq_tsum_basis b hS₁ hT,
    hsInner_eq_tsum_basis b hS₂ hT,
    ← (summable_inner_basis_of_hs b hS₁ hT).tsum_add (summable_inner_basis_of_hs b hS₂ hT)]
  refine tsum_congr fun i => by simp [inner_add_left]

theorem hsInner_add_right {S T₁ T₂ : H₁ →L[ℂ] H₂}
    (hS : IsHilbertSchmidt S) (hT₁ : IsHilbertSchmidt T₁) (hT₂ : IsHilbertSchmidt T₂) :
    hsInner S (T₁ + T₂) = hsInner S T₁ + hsInner S T₂ := by
  obtain ⟨ι, b, _⟩ := exists_hilbertBasis ℂ H₁
  rw [hsInner_eq_tsum_basis b hS (hT₁.add hT₂), hsInner_eq_tsum_basis b hS hT₁,
    hsInner_eq_tsum_basis b hS hT₂,
    ← (summable_inner_basis_of_hs b hS hT₁).tsum_add (summable_inner_basis_of_hs b hS hT₂)]
  refine tsum_congr fun i => by simp [inner_add_right]

theorem hsInner_smul_left {S T : H₁ →L[ℂ] H₂}
    (hS : IsHilbertSchmidt S) (hT : IsHilbertSchmidt T) (c : ℂ) :
    hsInner (c • S) T = starRingEnd ℂ c * hsInner S T := by
  obtain ⟨ι, b, _⟩ := exists_hilbertBasis ℂ H₁
  rw [hsInner_eq_tsum_basis b (hS.smul c) hT, hsInner_eq_tsum_basis b hS hT, ← tsum_mul_left]
  refine tsum_congr fun i => by simp [inner_smul_left]

theorem hsInner_smul_right {S T : H₁ →L[ℂ] H₂}
    (hS : IsHilbertSchmidt S) (hT : IsHilbertSchmidt T) (c : ℂ) :
    hsInner S (c • T) = c * hsInner S T := by
  obtain ⟨ι, b, _⟩ := exists_hilbertBasis ℂ H₁
  rw [hsInner_eq_tsum_basis b hS (hT.smul c), hsInner_eq_tsum_basis b hS hT, ← tsum_mul_left]
  refine tsum_congr fun i => by simp [inner_smul_right]

/-- **Hilbert–Schmidt Cauchy–Schwarz Inequality:** `‖⟨S, T⟩_HS‖ ≤ ‖S‖_2 * ‖T‖_2`. -/
theorem norm_hsInner_le {S T : H₁ →L[ℂ] H₂}
    (hS : IsHilbertSchmidt S) (hT : IsHilbertSchmidt T) :
    ‖hsInner S T‖ ≤ hsNorm S * hsNorm T := by
  obtain ⟨ι, b, _⟩ := exists_hilbertBasis ℂ H₁
  rw [hsInner_eq_tsum_basis b hS hT]
  have hS' : Summable (fun i : ι => ‖S (b i)‖ ^ (2 : ℝ)) := by
    simpa only [Real.rpow_two] using (isHilbertSchmidt_iff_summable_basis b S).mp hS
  have hT' : Summable (fun i : ι => ‖T (b i)‖ ^ (2 : ℝ)) := by
    simpa only [Real.rpow_two] using (isHilbertSchmidt_iff_summable_basis b T).mp hT
  have hprod : Summable (fun i : ι => ‖S (b i)‖ * ‖T (b i)‖) :=
    (Real.summable_and_inner_le_Lp_mul_Lq_tsum_of_nonneg Real.HolderConjugate.two_two
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) hS' hT').1
  calc ‖∑' i : ι, ⟪S (b i), T (b i)⟫_ℂ‖
      ≤ ∑' i : ι, ‖⟪S (b i), T (b i)⟫_ℂ‖ :=
        norm_tsum_le_tsum_norm (summable_norm_inner_basis_of_hs b hS hT)
    _ ≤ ∑' i : ι, ‖S (b i)‖ * ‖T (b i)‖ :=
        (summable_norm_inner_basis_of_hs b hS hT).tsum_le_tsum
          (fun i => norm_inner_le_norm _ _) hprod
    _ ≤ (∑' i : ι, ‖S (b i)‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) *
          (∑' i : ι, ‖T (b i)‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) :=
        Real.inner_le_Lp_mul_Lq_tsum_of_nonneg Real.HolderConjugate.two_two
          (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) hS' hT'
    _ = hsNorm S * hsNorm T := by
        simp only [Real.rpow_two, ← hsNorm_sq_eq_tsum_basis b hS, ← hsNorm_sq_eq_tsum_basis b hT,
          ← Real.sqrt_eq_rpow, Real.sqrt_sq (hsNorm_nonneg S), Real.sqrt_sq (hsNorm_nonneg T)]

/-- **Adjoint Symmetry of `hsInner`:** `⟨S†, T†⟩_HS = ⟨T, S⟩_HS` for `S, T ∈ S_2`. -/
theorem hsInner_adjoint {S T : H₁ →L[ℂ] H₂}
    (hS : IsHilbertSchmidt S) (hT : IsHilbertSchmidt T) :
    hsInner (S†) (T†) = hsInner T S := by
  obtain ⟨ι₁, b₁, _⟩ := exists_hilbertBasis ℂ H₁
  obtain ⟨ι₂, b₂, _⟩ := exists_hilbertBasis ℂ H₂
  rw [hsInner_eq_tsum_basis b₂ hS.adjoint hT.adjoint, hsInner_eq_tsum_basis b₁ hT hS]
  have hf_sum : Summable (Function.uncurry fun j : ι₂ => fun i : ι₁ =>
      ⟪(S†) (b₂ j), b₁ i⟫_ℂ * ⟪b₁ i, (T†) (b₂ j)⟫_ℂ) := by
    refine Summable.of_norm ?_
    have hA : Summable (fun p : ι₂ × ι₁ => ‖⟪(S†) (b₂ p.1), b₁ p.2⟫_ℂ‖ ^ 2) := by
      have h1 : ∀ j : ι₂, HasSum (fun i : ι₁ => ‖⟪b₁ i, (S†) (b₂ j)⟫_ℂ‖ ^ 2) (‖(S†) (b₂ j)‖ ^ 2) :=
        fun j => hilbertBasis_hasSum_norm_sq_inner b₁ ((S†) (b₂ j))
      have h2 : Summable (fun j : ι₂ => ‖(S†) (b₂ j)‖ ^ 2) :=
        (isHilbertSchmidt_iff_summable_basis b₂ (S†)).mp hS.adjoint
      have h3 : Summable (fun p : ι₂ × ι₁ => ‖⟪b₁ p.2, (S†) (b₂ p.1)⟫_ℂ‖ ^ 2) :=
        (summable_prod_of_nonneg (fun _ => sq_nonneg _)).mpr
          ⟨fun j => (h1 j).summable, by simpa only [fun j => (h1 j).tsum_eq] using h2⟩
      refine h3.congr fun p => ?_
      rw [← inner_conj_symm (x := b₁ p.2), RCLike.norm_conj]
    have hB : Summable (fun p : ι₂ × ι₁ => ‖⟪b₁ p.2, (T†) (b₂ p.1)⟫_ℂ‖ ^ 2) := by
      have h1 : ∀ j : ι₂, HasSum (fun i : ι₁ => ‖⟪b₁ i, (T†) (b₂ j)⟫_ℂ‖ ^ 2) (‖(T†) (b₂ j)‖ ^ 2) :=
        fun j => hilbertBasis_hasSum_norm_sq_inner b₁ ((T†) (b₂ j))
      have h2 : Summable (fun j : ι₂ => ‖(T†) (b₂ j)‖ ^ 2) :=
        (isHilbertSchmidt_iff_summable_basis b₂ (T†)).mp hT.adjoint
      exact (summable_prod_of_nonneg (fun _ => sq_nonneg _)).mpr
        ⟨fun j => (h1 j).summable, by simpa only [fun j => (h1 j).tsum_eq] using h2⟩
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => ?_)
      ((hA.add hB).mul_left (1 / 2 : ℝ))
    change ‖⟪(S†) (b₂ p.1), b₁ p.2⟫_ℂ * ⟪b₁ p.2, (T†) (b₂ p.1)⟫_ℂ‖ ≤ _
    rw [norm_mul]
    have hsq : 0 ≤ (‖⟪(S†) (b₂ p.1), b₁ p.2⟫_ℂ‖ - ‖⟪b₁ p.2, (T†) (b₂ p.1)⟫_ℂ‖) ^ 2 := sq_nonneg _
    nlinarith
  have hLHS : ∑' j : ι₂, ⟪(S†) (b₂ j), (T†) (b₂ j)⟫_ℂ =
      ∑' j : ι₂, ∑' i : ι₁, ⟪(S†) (b₂ j), b₁ i⟫_ℂ * ⟪b₁ i, (T†) (b₂ j)⟫_ℂ :=
    tsum_congr fun j => (b₁.tsum_inner_mul_inner _ _).symm
  have hRHS : ∑' i : ι₁, ⟪T (b₁ i), S (b₁ i)⟫_ℂ =
      ∑' i : ι₁, ∑' j : ι₂, ⟪(S†) (b₂ j), b₁ i⟫_ℂ * ⟪b₁ i, (T†) (b₂ j)⟫_ℂ :=
    tsum_congr fun i => by
      rw [← b₂.tsum_inner_mul_inner (T (b₁ i)) (S (b₁ i))]
      refine tsum_congr fun j => ?_
      rw [← adjoint_inner_right T (b₁ i) (b₂ j), ← adjoint_inner_left S (b₁ i) (b₂ j), mul_comm]
  rw [hLHS, hRHS]
  exact (hf_sum.tsum_comm'
    (fun j => b₁.summable_inner_mul_inner _ _)
    (fun i => by
      have h := b₂.summable_inner_mul_inner (T (b₁ i)) (S (b₁ i))
      refine h.congr fun j => ?_
      rw [← adjoint_inner_right T (b₁ i) (b₂ j), ← adjoint_inner_left S (b₁ i) (b₂ j), mul_comm])).symm

/-- Exact Hilbert–Schmidt norm of a rank-one operator: `‖rankOne ℂ v u‖_2 = ‖v‖ * ‖u‖`. -/
theorem hsNorm_rankOne (v : H₂) (u : H₁) :
    hsNorm (rankOne ℂ v u) = ‖v‖ * ‖u‖ := by
  have hHS : IsHilbertSchmidt (rankOne ℂ v u) := (hasRankLe_rankOne v u).isSchatten (by norm_num)
  obtain ⟨ι, b, _⟩ := exists_hilbertBasis ℂ H₁
  have hsq : hsNorm (rankOne ℂ v u) ^ 2 = (‖v‖ * ‖u‖) ^ 2 := by
    rw [hsNorm_sq_eq_tsum_basis b hHS]
    have hfun : (fun i : ι => ‖rankOne ℂ v u (b i)‖ ^ 2) =
        fun i => ‖v‖ ^ 2 * ‖⟪b i, u⟫_ℂ‖ ^ 2 := by
      ext i
      rw [rankOne_apply, norm_smul, ← inner_conj_symm (x := b i), RCLike.norm_conj, mul_pow, mul_comm]
    rw [hfun, tsum_mul_left, (hilbertBasis_hasSum_norm_sq_inner b u).tsum_eq]
    ring
  nlinarith [hsNorm_nonneg (rankOne ℂ v u), mul_nonneg (norm_nonneg v) (norm_nonneg u)]

end HilbertSchmidtCore

/-! ### Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: on `ℂ`, `rankOne ℂ 3 2` is Hilbert–Schmidt with `‖rankOne 3 2‖_2 = 6`
and satisfies `hsInner (id) (2 • id) = 2` and Cauchy–Schwarz. -/
example :
    IsHilbertSchmidt (rankOne ℂ (3 : ℂ) (2 : ℂ)) ∧
      hsNorm (rankOne ℂ (3 : ℂ) (2 : ℂ)) = 6 ∧
      hsInner (ContinuousLinearMap.id ℂ ℂ) ((2 : ℂ) • ContinuousLinearMap.id ℂ ℂ) = 2 ∧
      ‖hsInner (ContinuousLinearMap.id ℂ ℂ) ((2 : ℂ) • ContinuousLinearMap.id ℂ ℂ)‖ ≤
        hsNorm (ContinuousLinearMap.id ℂ ℂ) * hsNorm ((2 : ℂ) • ContinuousLinearMap.id ℂ ℂ) := by
  have h1 : IsHilbertSchmidt (ContinuousLinearMap.id ℂ ℂ) :=
    isHilbertSchmidt_of_orthonormalBasis (OrthonormalBasis.singleton Unit ℂ) _
  refine ⟨(hasRankLe_rankOne (3 : ℂ) (2 : ℂ)).isSchatten (by norm_num), ?_, ?_,
    norm_hsInner_le h1 (h1.smul 2)⟩
  · rw [hsNorm_rankOne]
    norm_num
  · rw [hsInner_eq_sum_orthonormalBasis (OrthonormalBasis.singleton Unit ℂ)]
    simp [OrthonormalBasis.singleton_apply]

end Foundations.LibOp
