/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
/-
Foundations of `Lib-Op` (`standalone formalization`, Milestone M4):
Neumann Series Inverse & Concrete Finite Blaschke Model Spaces `K_{b_a}` and `K_B`.

1. **Neumann Series Inverse (`neumannInv`):**
   - Operator-norm convergent inverse `(1 - A)⁻¹ = ∑' n, A^n` for `‖A‖ < 1`, commuting with any
     operator commuting with `A`.
2. **Single Blaschke Factors (`blaschkeInner a`):**
   - `M_{b_a} = (S - a I)(I - ā S)⁻¹` (`‖a‖ < 1`) proved inner (`IsInnerOp`) directly in `H²(𝔻)`,
     with exact symbol `b_a(w) = (w - a)/(1 - ā w)`, exact rank-1 projection
     `modelProj (blaschkeInner a) = (1 - ‖a‖^2) • rankOne k_a k_a`, and exact `dim K_{b_a} = 1`.
3. **Finite Blaschke Products (`finiteBlaschkeInner as`):**
   - Inner property and Ahern–Clark finite-rank bound `HasRankLe (modelProj B) as.length`.
-/
import Foundations.LibOp.ModelSpaces

set_option autoImplicit false

namespace Foundations.LibOp

open ContinuousLinearMap InnerProductSpace Filter Topology
open scoped InnerProduct

/-! ### Part 1: Neumann Series Inverse -/

/-- Neumann series `∑' n, A^n` inverting `1 - A` when `‖A‖ < 1`. -/
noncomputable def neumannInv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (A : E →L[ℂ] E) : E →L[ℂ] E :=
  ∑' n : ℕ, A ^ n

theorem summable_pow_of_norm_lt_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {A : E →L[ℂ] E} (hA : ‖A‖ < 1) :
    Summable (fun n : ℕ => A ^ n) := by
  refine Summable.of_norm ?_
  have hgeom : Summable (fun n : ℕ => ‖A‖ ^ n) :=
    summable_geometric_of_lt_one (norm_nonneg A) hA
  refine hgeom.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
  cases n with
  | zero =>
    rw [pow_zero, pow_zero]
    exact ContinuousLinearMap.norm_id_le
  | succ k =>
    induction k with
    | zero => simp
    | succ m ih =>
      rw [pow_succ' A (m + 1), pow_succ' ‖A‖ (m + 1)]
      exact (ContinuousLinearMap.opNorm_comp_le A (A ^ (m + 1))).trans
        (mul_le_mul_of_nonneg_left ih (norm_nonneg A))

theorem one_sub_comp_neumannInv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {A : E →L[ℂ] E} (hA : ‖A‖ < 1) :
    (1 - A) ∘L neumannInv A = 1 := by
  have hs := summable_pow_of_norm_lt_one hA
  have hA_mul : HasSum (fun n : ℕ => A ∘L (A ^ n)) (A ∘L neumannInv A) :=
    hs.hasSum.map (ContinuousLinearMap.compL ℂ E E E A) (ContinuousLinearMap.compL ℂ E E E A).continuous
  have hshift : ∑' n : ℕ, A ^ (n + 1) = A ∘L neumannInv A := by
    rw [← hA_mul.tsum_eq]
    refine tsum_congr fun n => ?_
    rw [pow_succ']
    rfl
  change (1 - A) * neumannInv A = 1
  rw [sub_mul, one_mul]
  change neumannInv A - A ∘L neumannInv A = 1
  rw [← hshift, neumannInv, hs.tsum_eq_zero_add, pow_zero, add_sub_cancel_right]

theorem neumannInv_comp_one_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {A : E →L[ℂ] E} (hA : ‖A‖ < 1) :
    neumannInv A ∘L (1 - A) = 1 := by
  have hs := summable_pow_of_norm_lt_one hA
  have hA_mul : HasSum (fun n : ℕ => (A ^ n) ∘L A) (neumannInv A ∘L A) :=
    hs.hasSum.map ((ContinuousLinearMap.compL ℂ E E E).flip A)
      ((ContinuousLinearMap.compL ℂ E E E).flip A).continuous
  have hshift : ∑' n : ℕ, A ^ (n + 1) = neumannInv A ∘L A := by
    rw [← hA_mul.tsum_eq]
    refine tsum_congr fun n => ?_
    rw [pow_succ]
    rfl
  change neumannInv A * (1 - A) = 1
  rw [mul_sub, mul_one]
  change neumannInv A - neumannInv A ∘L A = 1
  rw [← hshift, neumannInv, hs.tsum_eq_zero_add, pow_zero, add_sub_cancel_right]

theorem commute_neumannInv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {A B : E →L[ℂ] E} (hA : ‖A‖ < 1) (hcomm : B ∘L A = A ∘L B) :
    B ∘L neumannInv A = neumannInv A ∘L B := by
  have hs := summable_pow_of_norm_lt_one hA
  have hpow : ∀ n : ℕ, B ∘L (A ^ n) = (A ^ n) ∘L B := by
    intro n
    induction n with
    | zero =>
      change B * 1 = 1 * B
      rw [mul_one, one_mul]
    | succ k ih =>
      rw [pow_succ']
      change B * (A * A ^ k) = (A * A ^ k) * B
      have hBA : B * A = A * B := hcomm
      have hBk : B * A ^ k = A ^ k * B := ih
      rw [← mul_assoc, hBA, mul_assoc, hBk, ← mul_assoc]
  have h1 : HasSum (fun n : ℕ => B ∘L (A ^ n)) (B ∘L neumannInv A) :=
    hs.hasSum.map (ContinuousLinearMap.compL ℂ E E E B) (ContinuousLinearMap.compL ℂ E E E B).continuous
  have h2 : HasSum (fun n : ℕ => (A ^ n) ∘L B) (neumannInv A ∘L B) :=
    hs.hasSum.map ((ContinuousLinearMap.compL ℂ E E E).flip B)
      ((ContinuousLinearMap.compL ℂ E E E).flip B).continuous
  simp_rw [hpow] at h1
  exact h1.unique h2

/-! ### Part 2: Blaschke Factors & Finite Blaschke Products -/

/-- Single Blaschke factor `M_{b_a} = (S - a I) (I - ā S)⁻¹` for `a ∈ 𝔻` (`‖a‖ < 1`). -/
noncomputable def blaschkeInner (a : ℂ) : H2Disk →L[ℂ] H2Disk :=
  (shiftOp - a • ContinuousLinearMap.id ℂ H2Disk) ∘L neumannInv ((starRingEnd ℂ a) • shiftOp)

theorem norm_conj_smul_shiftOp_lt_one {a : ℂ} (ha : ‖a‖ < 1) :
    ‖(starRingEnd ℂ a) • shiftOp‖ < 1 := by
  rw [norm_smul, Complex.norm_conj, norm_shiftOp, mul_one]
  exact ha

/-- **Blaschke Factor Is Inner (`IsInnerOp`):**
Proved directly in `H²(𝔻)` via `‖S g - a g‖^2 = ‖g - ā S g‖^2`. -/
theorem isInnerOp_blaschkeInner {a : ℂ} (ha : ‖a‖ < 1) :
    IsInnerOp (blaschkeInner a) := by
  have hA := norm_conj_smul_shiftOp_lt_one ha
  constructor
  · intro f
    set g : H2Disk := neumannInv ((starRingEnd ℂ a) • shiftOp) f
    have hf : f = g - (starRingEnd ℂ a) • shiftOp g := by
      have h1 := congrArg (fun T : H2Disk →L[ℂ] H2Disk => T f) (one_sub_comp_neumannInv hA)
      simpa [g] using h1.symm
    have hbf : blaschkeInner a f = shiftOp g - a • g := rfl
    have hsq : ‖shiftOp g - a • g‖ ^ 2 = ‖g - (starRingEnd ℂ a) • shiftOp g‖ ^ 2 := by
      rw [norm_sub_sq (𝕜 := ℂ), norm_sub_sq (𝕜 := ℂ), norm_shiftOp_apply,
        norm_smul, norm_smul, Complex.norm_conj, norm_shiftOp_apply,
        inner_smul_right, inner_smul_right]
      have hre : RCLike.re (a * ⟪shiftOp g, g⟫_ℂ) = RCLike.re (starRingEnd ℂ a * ⟪g, shiftOp g⟫_ℂ) := by
        have hconj : starRingEnd ℂ (a * ⟪shiftOp g, g⟫_ℂ) = starRingEnd ℂ a * ⟪g, shiftOp g⟫_ℂ := by
          rw [map_mul, inner_conj_symm]
        rw [← hconj]
        exact (Complex.conj_re _).symm
      rw [hre]
    rw [hbf, hf]
    nlinarith [norm_nonneg (shiftOp g - a • g), norm_nonneg (g - (starRingEnd ℂ a) • shiftOp g)]
  · unfold blaschkeInner
    have hcomm1 : shiftOp ∘L ((starRingEnd ℂ a) • shiftOp) = ((starRingEnd ℂ a) • shiftOp) ∘L shiftOp := by
      ext x n; simp
    have hcomm_inv := commute_neumannInv hA hcomm1
    have hcomm2 : (shiftOp - a • ContinuousLinearMap.id ℂ H2Disk) ∘L shiftOp =
        shiftOp ∘L (shiftOp - a • ContinuousLinearMap.id ℂ H2Disk) := by
      ext x n; simp
    calc
      ((shiftOp - a • ContinuousLinearMap.id ℂ H2Disk) ∘L neumannInv ((starRingEnd ℂ a) • shiftOp)) ∘L shiftOp
          = (shiftOp - a • ContinuousLinearMap.id ℂ H2Disk) ∘L
              (neumannInv ((starRingEnd ℂ a) • shiftOp) ∘L shiftOp) := ContinuousLinearMap.comp_assoc _ _ _
      _ = (shiftOp - a • ContinuousLinearMap.id ℂ H2Disk) ∘L
            (shiftOp ∘L neumannInv ((starRingEnd ℂ a) • shiftOp)) := by rw [hcomm_inv]
      _ = ((shiftOp - a • ContinuousLinearMap.id ℂ H2Disk) ∘L shiftOp) ∘L
            neumannInv ((starRingEnd ℂ a) • shiftOp) := (ContinuousLinearMap.comp_assoc _ _ _).symm
      _ = (shiftOp ∘L (shiftOp - a • ContinuousLinearMap.id ℂ H2Disk)) ∘L
            neumannInv ((starRingEnd ℂ a) • shiftOp) := by rw [hcomm2]
      _ = shiftOp ∘L ((shiftOp - a • ContinuousLinearMap.id ℂ H2Disk) ∘L
            neumannInv ((starRingEnd ℂ a) • shiftOp)) := ContinuousLinearMap.comp_assoc _ _ _

/-- **Exact Blaschke Symbol:** `b_a(w) = (w - a) / (1 - ā w)` for `‖a‖ < 1`, `‖w‖ < 1`. -/
theorem innerSymbol_blaschkeInner {a w : ℂ} (ha : ‖a‖ < 1) (hw : ‖w‖ < 1) :
    innerSymbol (blaschkeInner a) w = (w - a) / (1 - starRingEnd ℂ a * w) := by
  have hA := norm_conj_smul_shiftOp_lt_one ha
  set g : H2Disk := neumannInv ((starRingEnd ℂ a) • shiftOp) (l2BasisVec 0)
  have hg : g - (starRingEnd ℂ a) • shiftOp g = l2BasisVec 0 := by
    have h1 := congrArg (fun T : H2Disk →L[ℂ] H2Disk => T (l2BasisVec 0)) (one_sub_comp_neumannInv hA)
    simpa [g] using h1
  have hden : (1 : ℂ) - starRingEnd ℂ a * w ≠ 0 := by
    intro h
    have h1 : ‖starRingEnd ℂ a * w‖ = 1 := by
      have : starRingEnd ℂ a * w = 1 := (sub_eq_zero.mp h).symm
      rw [this, norm_one]
    rw [norm_mul, Complex.norm_conj] at h1
    nlinarith [norm_nonneg a, norm_nonneg w]
  have heval_g : (1 - starRingEnd ℂ a * w) * h2Eval g w = 1 := by
    have h0 := congrArg (fun f => h2Eval f w) hg
    rw [h2Eval_l2BasisVec, pow_zero] at h0
    rw [← inner_szegoKernel_eq_h2Eval _ hw, inner_sub_right, inner_smul_right,
      inner_szegoKernel_eq_h2Eval _ hw, inner_szegoKernel_eq_h2Eval _ hw,
      h2Eval_shiftOp g hw] at h0
    linear_combination h0
  have heval_b : innerSymbol (blaschkeInner a) w = (w - a) * h2Eval g w := by
    unfold innerSymbol blaschkeInner
    rw [ContinuousLinearMap.comp_apply, ← inner_szegoKernel_eq_h2Eval _ hw]
    change ⟪szegoKernel w hw, shiftOp g - a • g⟫_ℂ = _
    rw [inner_sub_right, inner_smul_right, inner_szegoKernel_eq_h2Eval _ hw,
      inner_szegoKernel_eq_h2Eval _ hw, h2Eval_shiftOp g hw]
    ring
  rw [heval_b, eq_div_iff hden]
  linear_combination (w - a) * heval_g

/-- **Exact Rank-1 Projection onto `K_{b_a}`:**
`P_{K_{b_a}} = (1 - ‖a‖^2) • rankOne k_a k_a`. -/
theorem modelProj_blaschkeInner {a : ℂ} (ha : ‖a‖ < 1) :
    modelProj (blaschkeInner a) =
      (((1 - ‖a‖ ^ 2 : ℝ) : ℂ)) • rankOne ℂ (szegoKernel a ha) (szegoKernel a ha) := by
  have hB := isInnerOp_blaschkeInner ha
  have hsym_a : innerSymbol (blaschkeInner a) a = 0 := by
    rw [innerSymbol_blaschkeInner ha ha, sub_self, zero_div]
  have hk_mem : szegoKernel a ha ∈ modelSpace (blaschkeInner a) := by
    rw [IsInnerOp.mem_modelSpace_iff_adjoint_eq_zero, hB.adjoint_szegoKernel ha, hsym_a,
      map_zero, zero_smul]
  have hproj_k : modelProj (blaschkeInner a) (szegoKernel a ha) = szegoKernel a ha :=
    (hB.mem_modelSpace_iff_modelProj_eq_self _).mp hk_mem
  have hA := norm_conj_smul_shiftOp_lt_one ha
  have hA_back : ‖a • backwardShiftOp‖ < 1 := by
    rw [norm_smul]
    have hbs : ‖backwardShiftOp‖ ≤ 1 := by
      rw [← adjoint_shiftOp, ContinuousLinearMap.adjoint.norm_map, norm_shiftOp]
    nlinarith [norm_nonneg a]
  have hker : ∀ f : H2Disk, ⟪szegoKernel a ha, f⟫_ℂ = 0 → modelProj (blaschkeInner a) f = 0 := by
    intro f hf
    set h : H2Disk := neumannInv (a • backwardShiftOp) (backwardShiftOp f)
    have hh : h - a • backwardShiftOp h = backwardShiftOp f := by
      have h1 := congrArg (fun T : H2Disk →L[ℂ] H2Disk => T (backwardShiftOp f))
        (one_sub_comp_neumannInv hA_back)
      simpa [h] using h1
    have h0_coord : f 0 = -a * h 0 := by
      have hfa : h2Eval f a = 0 := by rw [← inner_szegoKernel_eq_h2Eval f ha, hf]
      have hpow_sum : HasSum (fun n : ℕ => f (n + 1) * a ^ (n + 1)) (h2Eval f a - f 0) := by
        have hs := lp.hasSum_inner (𝕜 := ℂ) (szegoKernel a ha) f
        have hfun : (fun n : ℕ => ⟪szegoKernel a ha n, f n⟫_ℂ) = fun n => f n * a ^ n := by
          ext n; simp [RCLike.inner_apply, map_pow]
        rw [hfun, inner_szegoKernel_eq_h2Eval f ha] at hs
        have hsh := (hasSum_nat_add_iff' 1 (f := fun n => f n * a ^ n)).mpr hs
        simpa [Finset.sum_range_one] using hsh
      have hh0 : HasSum (fun n : ℕ => a ^ n * f (n + 1)) (h 0) := by
        have hs := (summable_pow_of_norm_lt_one hA_back).hasSum
        have hev := hs.map (ContinuousLinearMap.apply ℂ H2Disk (backwardShiftOp f))
          (ContinuousLinearMap.apply ℂ H2Disk (backwardShiftOp f)).continuous
        have hcoord := hev.map (innerSL ℂ (l2BasisVec 0)) (innerSL ℂ (l2BasisVec 0)).continuous
        have hpow : ∀ (x : H2Disk) (m : ℕ), ((a • backwardShiftOp) ^ m) x =
            a ^ m • (backwardShiftOp ^ m) x := by
          intro x m
          induction m with
          | zero => simp
          | succ j ihj =>
            rw [pow_succ']
            change (a • backwardShiftOp) (((a • backwardShiftOp) ^ j) x) =
              a ^ (j + 1) • (backwardShiftOp ^ (j + 1)) x
            rw [ihj, smul_apply, map_smul, smul_smul, pow_succ', pow_succ']
            rfl
        have hback : ∀ (x : H2Disk) (m j : ℕ), ((backwardShiftOp ^ m) x) j = x (j + m) := by
          intro x m
          induction m with
          | zero => intro j; simp
          | succ j ihj =>
            intro i
            rw [pow_succ']
            change backwardShiftOp ((backwardShiftOp ^ j) x) i = x (i + (j + 1))
            rw [backwardShiftOp_apply, ihj]
            have : i + 1 + j = i + (j + 1) := by omega
            rw [this]
        have hterm : ∀ n : ℕ, ⟪l2BasisVec 0, ((a • backwardShiftOp) ^ n) (backwardShiftOp f)⟫_ℂ =
            a ^ n * f (n + 1) := by
          intro n
          rw [inner_l2BasisVec_left, hpow, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, hback,
            zero_add, backwardShiftOp_apply]
        have hcoord' : HasSum (fun n : ℕ => a ^ n * f (n + 1)) (⟪l2BasisVec 0, h⟫_ℂ) :=
          hcoord.congr_fun fun n => (hterm n).symm
        rwa [inner_l2BasisVec_left] at hcoord'
      have hmul := hh0.mul_left a
      have hcongr : (fun n : ℕ => a * (a ^ n * f (n + 1))) = fun n => f (n + 1) * a ^ (n + 1) := by
        ext n; rw [pow_succ']; ring
      rw [hcongr] at hmul
      have heq := hmul.unique hpow_sum
      rw [hfa, zero_sub] at heq
      linear_combination heq
    have hf_eq : f = (shiftOp - a • ContinuousLinearMap.id ℂ H2Disk) h := by
      ext n
      cases n with
      | zero =>
        change f 0 = 0 - a * h 0
        rw [h0_coord]; ring
      | succ k =>
        change f (k + 1) = h k - a * h (k + 1)
        exact (congrArg (fun v : H2Disk => v k) hh).symm
    have hf_ran : f = blaschkeInner a ((1 - (starRingEnd ℂ a) • shiftOp) h) := by
      unfold blaschkeInner
      rw [ContinuousLinearMap.comp_apply]
      have hinv : neumannInv ((starRingEnd ℂ a) • shiftOp) ((1 - (starRingEnd ℂ a) • shiftOp) h) = h := by
        have := congrArg (fun T : H2Disk →L[ℂ] H2Disk => T h) (neumannInv_comp_one_sub hA)
        simpa using this
      rw [hinv]
      exact hf_eq
    rw [hf_ran, ← ContinuousLinearMap.comp_apply, hB.modelProj_comp_inner, zero_apply]
  ext f n
  have h1ma : (1 - ‖a‖ ^ 2 : ℝ) ≠ 0 := by nlinarith [norm_nonneg a]
  set c : ℂ := (((1 - ‖a‖ ^ 2 : ℝ) : ℂ)) * ⟪szegoKernel a ha, f⟫_ℂ
  set g : H2Disk := f - c • szegoKernel a ha
  have hg_orth : ⟪szegoKernel a ha, g⟫_ℂ = 0 := by
    simp only [g, c, inner_sub_right, inner_smul_right]
    have hkk : ⟪szegoKernel a ha, szegoKernel a ha⟫_ℂ = (((1 - ‖a‖ ^ 2)⁻¹ : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K]
      simpa using congrArg (fun r : ℝ => (r : ℂ)) (norm_sq_szegoKernel ha)
    rw [hkk]
    have hinv : (((1 - ‖a‖ ^ 2 : ℝ) : ℂ)) * (((1 - ‖a‖ ^ 2)⁻¹ : ℝ) : ℂ) = 1 := by
      exact_mod_cast mul_inv_cancel₀ h1ma
    linear_combination -⟪szegoKernel a ha, f⟫_ℂ * hinv
  have hfg : f = g + c • szegoKernel a ha := by simp [g]
  have hpf : modelProj (blaschkeInner a) f = c • szegoKernel a ha := by
    conv_lhs => rw [hfg]
    rw [map_add, map_smul, hker g hg_orth, hproj_k, zero_add]
  rw [hpf]
  simp [c, rankOne_apply, mul_smul]

/-- `P_{K_{b_a}}` has rank `≤ 1` (exact rank `1`). -/
theorem hasRankLe_modelProj_blaschkeInner {a : ℂ} (ha : ‖a‖ < 1) :
    HasRankLe (modelProj (blaschkeInner a)) 1 := by
  rw [modelProj_blaschkeInner ha]
  exact (hasRankLe_rankOne _ _).smul _

/-- Exact dimension of a single Blaschke model space: `dim_ℂ K_{b_a} = 1`. -/
theorem finrank_modelSpace_blaschkeInner {a : ℂ} (ha : ‖a‖ < 1) :
    Module.finrank ℂ (modelSpace (blaschkeInner a)) = 1 := by
  have hB := isInnerOp_blaschkeInner ha
  have hsym_a : innerSymbol (blaschkeInner a) a = 0 := by
    rw [innerSymbol_blaschkeInner ha ha, sub_self, zero_div]
  have hk_mem : szegoKernel a ha ∈ modelSpace (blaschkeInner a) := by
    rw [IsInnerOp.mem_modelSpace_iff_adjoint_eq_zero, hB.adjoint_szegoKernel ha, hsym_a,
      map_zero, zero_smul]
  have hk_ne : (⟨szegoKernel a ha, hk_mem⟩ : modelSpace (blaschkeInner a)) ≠ 0 := by
    intro h0
    have hval := congrArg (fun v : modelSpace (blaschkeInner a) => v.1 0) h0
    simp at hval
  have heq : (⊤ : Submodule ℂ (modelSpace (blaschkeInner a))) =
      Submodule.span ℂ {⟨szegoKernel a ha, hk_mem⟩} := by
    ext x
    simp only [Submodule.mem_top, true_iff, Submodule.mem_span_singleton]
    have hx := ((hB.mem_modelSpace_iff_modelProj_eq_self x.1).mp x.2).symm
    rw [modelProj_blaschkeInner ha] at hx
    refine ⟨(((1 - ‖a‖ ^ 2 : ℝ) : ℂ)) * ⟪szegoKernel a ha, x.1⟫_ℂ, ?_⟩
    apply Subtype.ext
    simpa [rankOne_apply, mul_smul] using hx.symm
  rw [← finrank_top, heq, finrank_span_singleton hk_ne]

/-- Finite Blaschke product `B(z) = ∏_{a ∈ as} b_a(z)` as an inner operator on `H²(𝔻)`. -/
noncomputable def finiteBlaschkeInner : List {a : ℂ // ‖a‖ < 1} → (H2Disk →L[ℂ] H2Disk)
  | [] => ContinuousLinearMap.id ℂ H2Disk
  | a :: as => blaschkeInner a.1 ∘L finiteBlaschkeInner as

theorem isInnerOp_finiteBlaschkeInner (as : List {a : ℂ // ‖a‖ < 1}) :
    IsInnerOp (finiteBlaschkeInner as) := by
  induction as with
  | nil => exact isInnerOp_id
  | cons a tl ih => exact (isInnerOp_blaschkeInner a.2).comp ih

theorem hasRankLe_modelProj_finiteBlaschkeInner (as : List {a : ℂ // ‖a‖ < 1}) :
    HasRankLe (modelProj (finiteBlaschkeInner as)) as.length := by
  induction as with
  | nil =>
    have h0 : modelProj (ContinuousLinearMap.id ℂ H2Disk) = 0 := by
      simp [modelProj, ContinuousLinearMap.adjoint_id]
    simpa [finiteBlaschkeInner, h0] using hasRankLe_zero (H₁ := H2Disk) (H₂ := H2Disk) 0
  | cons a tl ih =>
    simp only [finiteBlaschkeInner, List.length_cons]
    have hac := ((isInnerOp_blaschkeInner a.2).modelProj_comp_ahern_clark
      (M₂ := finiteBlaschkeInner tl)).1
    rw [hac]
    have h1 : HasRankLe (modelProj (blaschkeInner a.1)) 1 :=
      hasRankLe_modelProj_blaschkeInner a.2
    have h2 : HasRankLe (blaschkeInner a.1 ∘L modelProj (finiteBlaschkeInner tl) ∘L (blaschkeInner a.1)†)
        tl.length := (ih.comp_right _).comp_left _
    simpa [Nat.add_comm] using h1.add h2

/-! ### Concrete Non-Vacuity Witness -/

/-- Witness: Blaschke factor `b_{1/2}` has `dim K_{b_{1/2}} = 1`, exact symbol `b_{1/2}(0) = -1/2`,
and exact kernel norm `‖k_0^{b_{1/2}}‖^2 = 3/4`. -/
example :
    Module.finrank ℂ (modelSpace (blaschkeInner (1 / 2 : ℂ))) = 1 ∧
      innerSymbol (blaschkeInner (1 / 2 : ℂ)) 0 = -(1 / 2 : ℂ) ∧
      ‖modelKernel (blaschkeInner (1 / 2 : ℂ)) 0 (by norm_num)‖ ^ 2 = 3 / 4 := by
  have ha : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  have hB := isInnerOp_blaschkeInner ha
  refine ⟨finrank_modelSpace_blaschkeInner ha, ?_, ?_⟩
  · rw [innerSymbol_blaschkeInner ha (by norm_num)]; norm_num
  · rw [hB.norm_sq_modelKernel (by norm_num), innerSymbol_blaschkeInner ha (by norm_num)]
    norm_num

end Foundations.LibOp
