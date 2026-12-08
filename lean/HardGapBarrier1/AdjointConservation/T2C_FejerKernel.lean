/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import HardGapBarrier1.AdjointConservation.T2C_SobolevEmbed

/-!
# Barrier 1 Section — Fejér Kernel `L¹`-Unitarity, `√(2M)` Cauchy–Schwarz & Quadratic Decay (`T2C_FejerKernel`)

100% Mathlib-only Fejér kernel analysis on `AddCircle (2 : ℝ)` (`standalone formalization`):
`L¹`-unitarity `‖K_{N/2} g‖_∞ ≤ B`, quadratic bound `x² F_N(x) ≤ 1/N`, Cauchy–Schwarz
`‖K_{2M} g‖_∞ ≤ √(2M) ‖g‖_{L²}` (`ĝ(0) = 0`), and real-`M` rounding `‖(K_{2M} - K_{⌊2M⌋/2}) v₁'‖_∞ ≤ π v₁ / M`.
-/

set_option autoImplicit false

open scoped BigOperators ENNReal
open Complex MeasureTheory Set AddCircle ContinuousLinearMap Filter Topology
open Foundations.LibOp

namespace HardGapBarrier1.AdjointConservation

noncomputable section

/-! ## 1. Literal Integer Fejér Kernel `F_N(t)` & `L¹`-Unitarity -/

/-- Literal order-`N` Fejér kernel `F_N(t) = (1 / N) ‖∑_{j=0}^{N-1} e^{i π j t}‖² ≥ 0` on `AddCircle 2`. -/
def fejerKernel (N : ℕ) (t : AddCircle (2 : ℝ)) : ℝ :=
  (1 / (N : ℝ)) * ‖∑ j ∈ Finset.range N, fourier (T := (2 : ℝ)) (j : ℤ) t‖ ^ 2

lemma fejerKernel_nonneg (N : ℕ) (t : AddCircle (2 : ℝ)) : 0 ≤ fejerKernel N t := by
  unfold fejerKernel; positivity

lemma continuous_fejerKernel (N : ℕ) : Continuous (fejerKernel N) := by
  have hsum : Continuous (fun t : AddCircle (2 : ℝ) =>
      ∑ j ∈ Finset.range N, fourier (T := (2 : ℝ)) (j : ℤ) t) :=
    continuous_finsetSum (Finset.range N) (fun j _ => map_continuous (fourier (j : ℤ)))
  exact continuous_const.mul (hsum.norm.pow 2)

/-- Exact finite Fourier expansion of the Fejér kernel:
`F_N(t) = ∑_{k ∈ (-N, N)} (1 - |k| / N) e^{i π k t}`. -/
theorem fejerKernel_eq_sum {N : ℕ} (hN : 0 < N) (t : AddCircle (2 : ℝ)) :
    (fejerKernel N t : ℂ) =
      ∑ k ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ),
        (fejerWeight ((N : ℝ) / 2) k : ℂ) * fourier (T := (2 : ℝ)) k t := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  -- Expand `‖∑_{j<N} e_j‖² = (∑_j e_j) * conj (∑_l e_l) = ∑_{j, l < N} e_{j - l}`
  have hnorm_sq : ((‖∑ j ∈ Finset.range N, fourier (T := (2 : ℝ)) (j : ℤ) t‖ ^ 2 : ℝ) : ℂ) =
      ∑ j ∈ Finset.range N, ∑ l ∈ Finset.range N, fourier (T := (2 : ℝ)) ((j : ℤ) - (l : ℤ)) t := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hconj : starRingEnd ℂ (fourier (T := (2 : ℝ)) (l : ℤ) t) =
        fourier (T := (2 : ℝ)) (-(l : ℤ)) t := by
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective t
      rw [fourier_coe_apply, fourier_coe_apply, ← Complex.exp_conj]
      congr 1; simp [map_ofNat]
    rw [hconj, ← fourier_add, sub_eq_add_neg]
  -- Count pairs `(j, l) ∈ [0, N)²` with `j - l = k`: exactly `N - k.natAbs` pairs!
  have hgroup : (∑ j ∈ Finset.range N, ∑ l ∈ Finset.range N,
        fourier (T := (2 : ℝ)) ((j : ℤ) - (l : ℤ)) t) =
      ∑ k ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ),
        (((N - k.natAbs : ℕ) : ℝ) : ℂ) * fourier (T := (2 : ℝ)) k t := by
    rw [← Finset.sum_product']
    have hmaps : ∀ p ∈ Finset.range N ×ˢ Finset.range N,
        ((p.1 : ℤ) - (p.2 : ℤ)) ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ) := by
      intro p hp
      simp only [Finset.mem_product, Finset.mem_range, Finset.mem_Ioo] at hp ⊢
      omega
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [Finset.mem_Ioo] at hk
    have hconst : ∑ p ∈ (Finset.range N ×ˢ Finset.range N).filter (fun p => (p.1 : ℤ) - (p.2 : ℤ) = k),
        fourier (T := (2 : ℝ)) ((p.1 : ℤ) - (p.2 : ℤ)) t =
        (((Finset.range N ×ˢ Finset.range N).filter (fun p => (p.1 : ℤ) - (p.2 : ℤ) = k)).card : ℂ) *
          fourier (T := (2 : ℝ)) k t := by
      rw [Finset.sum_congr rfl (fun p hp => by
        rw [(Finset.mem_filter.mp hp).2]), Finset.sum_const, nsmul_eq_mul]
    rw [hconst]
    congr 1
    have hcard : ((Finset.range N ×ˢ Finset.range N).filter (fun p => (p.1 : ℤ) - (p.2 : ℤ) = k)).card =
        N - k.natAbs := by
      by_cases hk0 : 0 ≤ k
      · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hk0
        have hbij : ((Finset.range N ×ˢ Finset.range N).filter (fun p => (p.1 : ℤ) - (p.2 : ℤ) = (m : ℤ))).card =
            (Finset.range (N - m)).card := by
          refine Finset.card_bij (fun p _ => p.2)
            (fun p hp => by simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢; omega)
            (fun p₁ hp₁ p₂ hp₂ h => by
              simp only [Finset.mem_filter] at hp₁ hp₂; ext; · omega
              · exact h)
            (fun b hb => ⟨(b + m, b), by
              simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hb ⊢; omega, rfl⟩)
        rw [hbij, Finset.card_range]; simp
      · obtain ⟨m, hm_eq⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -k by omega)
        have hk_eq : k = -(m : ℤ) := by omega
        subst hk_eq
        have hbij : ((Finset.range N ×ˢ Finset.range N).filter (fun p => (p.1 : ℤ) - (p.2 : ℤ) = -(m : ℤ))).card =
            (Finset.range (N - m)).card := by
          refine Finset.card_bij (fun p _ => p.1)
            (fun p hp => by simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢; omega)
            (fun p₁ hp₁ p₂ hp₂ h => by
              simp only [Finset.mem_filter] at hp₁ hp₂; ext; · exact h
              · omega)
            (fun a ha => ⟨(a, a + m), by
              simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at ha ⊢; omega, rfl⟩)
        rw [hbij, Finset.card_range]; simp
    rw [hcard]; simp
  unfold fejerKernel
  rw [Complex.ofReal_mul, hnorm_sq, hgroup, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  simp only [Finset.mem_Ioo] at hk
  rw [← mul_assoc]
  congr 1
  have hkm : k.natAbs < N := by omega
  have hw : fejerWeight ((N : ℝ) / 2) k = ((N - k.natAbs : ℕ) : ℝ) / (N : ℝ) := by
    unfold fejerWeight
    have h2 : 2 * ((N : ℝ) / 2) = (N : ℝ) := by ring
    have habs : |(k : ℝ)| = (k.natAbs : ℝ) := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    rw [h2, habs, Nat.cast_sub hkm.le]
    have hle : (k.natAbs : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hN_pos).mpr (by exact_mod_cast hkm.le)
    rw [max_eq_right (by linarith)]
    field_simp [hN_pos.ne']
  rw [hw]; push_cast; ring

/-- Unit integral `∫ F_N(t) dhaar2 = 1` for every `N ≥ 1`. -/
theorem integral_fejerKernel {N : ℕ} (hN : 0 < N) :
    ∫ t : AddCircle (2 : ℝ), fejerKernel N t ∂haar2 = 1 := by
  have hc : ((∫ t : AddCircle (2 : ℝ), fejerKernel N t ∂haar2 : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofRealCLM_apply, ← Complex.ofRealCLM.integral_comp_comm
      ((continuous_fejerKernel N).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    simp_rw [Complex.ofRealCLM_apply, fejerKernel_eq_sum hN]
    rw [integral_finsetSum
      (f := fun k t => (fejerWeight ((N : ℝ) / 2) k : ℂ) * fourier (T := (2 : ℝ)) k t) _
      fun k _ => (continuous_const.mul (map_continuous (fourier k))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)]
    have hterm : ∀ k ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ),
        ∫ t : AddCircle (2 : ℝ), (fejerWeight ((N : ℝ) / 2) k : ℂ) * fourier (T := (2 : ℝ)) k t ∂haar2 =
          if k = 0 then 1 else 0 := by
      intro k _
      rw [integral_const_mul]
      have hfc : ∫ t : AddCircle (2 : ℝ), fourier (T := (2 : ℝ)) k t ∂haar2 =
          fourierCoeff (T := (2 : ℝ)) (fourier k) 0 := by
        simp [fourierCoeff]
      rw [hfc, fourierCoeff_fourier]
      by_cases hk : k = 0
      · subst hk; simp
      · simp [hk]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    have h0 : (0 : ℤ) ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ) := by simp [hN]
    simp [h0]
  exact Complex.ofReal_injective hc

/-- Support of `fejerWeight M`: vanishes for `|k| ≥ 2 M`. -/
lemma fejerWeight_eq_zero_of_ge {M : ℝ} (hM : 0 < M) {k : ℤ} (hk : 2 * M ≤ |(k : ℝ)|) :
    fejerWeight M k = 0 := by
  unfold fejerWeight
  have h1 : 1 ≤ |(k : ℝ)| / (2 * M) := (one_le_div (by positivity)).mpr hk
  exact max_eq_left (by linarith)

/-- Finite-sum formula for `fourierEval (fejerOp M hM g)` for any `M > 0`. -/
theorem fourierEval_fejerOp_eq_finset {M : ℝ} (hM : 0 < M) (g : Circle2L2) (x : AddCircle (2 : ℝ)) :
    fourierEval (fejerOp M hM g) x =
      ∑ k ∈ Finset.Icc (-((Nat.floor (2 * M) : ℕ) : ℤ)) ((Nat.floor (2 * M) : ℕ) : ℤ),
        (fejerWeight M k : ℂ) * fourierEquiv2 g k * fourier (T := (2 : ℝ)) k x := by
  unfold fourierEval
  simp_rw [fourierEquiv2_fejerOp]
  refine tsum_eq_sum fun k hk => ?_
  simp only [Finset.mem_Icc, not_and_or, not_le] at hk
  have hge : 2 * M ≤ |(k : ℝ)| := by
    have hfl : 2 * M < (Nat.floor (2 * M) : ℝ) + 1 := Nat.lt_floor_add_one (2 * M)
    rcases hk with h | h
    · have : (Nat.floor (2 * M) : ℤ) + 1 ≤ -k := by omega
      have h1 : (Nat.floor (2 * M) : ℝ) + 1 ≤ -(k : ℝ) := by exact_mod_cast this
      rw [abs_of_neg (by linarith)]; linarith
    · have : (Nat.floor (2 * M) : ℤ) + 1 ≤ k := by omega
      have h1 : (Nat.floor (2 * M) : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast this
      rw [abs_of_pos (by linarith)]; linarith
  rw [fejerWeight_eq_zero_of_ge hM hge]; simp

/-- `t ↦ x - t` preserves `haar2`. -/
private lemma measurePreserving_sub_left (x : AddCircle (2 : ℝ)) :
    MeasurePreserving (fun t : AddCircle (2 : ℝ) => x - t) haar2 haar2 := by
  simpa [Function.comp_def, sub_eq_add_neg] using
    (measurePreserving_add_left haar2 x).comp (Measure.measurePreserving_neg haar2)

/-- Exact convolution representation of `fejerOp (N / 2)` for integer `N ≥ 1`. -/
theorem fourierEval_fejerOp_eq_conv {N : ℕ} (hN : 0 < N) (g : Circle2L2) (x : AddCircle (2 : ℝ)) :
    fourierEval (fejerOp ((N : ℝ) / 2) (by positivity) g) x =
      ∫ t : AddCircle (2 : ℝ), (fejerKernel N t : ℂ) * (g : AddCircle (2 : ℝ) → ℂ) (x - t) ∂haar2 := by
  have hM_pos : 0 < (N : ℝ) / 2 := by positivity
  have hsum : fourierEval (fejerOp ((N : ℝ) / 2) hM_pos g) x =
      ∑ k ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ),
        (fejerWeight ((N : ℝ) / 2) k : ℂ) * fourierEquiv2 g k * fourier (T := (2 : ℝ)) k x := by
    unfold fourierEval; simp_rw [fourierEquiv2_fejerOp]
    refine tsum_eq_sum fun k hk => ?_
    simp only [Finset.mem_Ioo, not_and_or, not_lt] at hk
    have hge : 2 * ((N : ℝ) / 2) ≤ |(k : ℝ)| := by
      rw [show 2 * ((N : ℝ) / 2) = (N : ℝ) by ring]
      rcases hk with h | h
      · have h1 : (k : ℝ) ≤ -(N : ℝ) := by exact_mod_cast h
        rw [abs_of_nonpos (by linarith)]; linarith
      · have h1 : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast h
        rw [abs_of_nonneg (by linarith)]; exact h1
    rw [fejerWeight_eq_zero_of_ge hM_pos hge]; simp
  rw [hsum]; simp_rw [fejerKernel_eq_sum hN, Finset.sum_mul]
  have hmp := measurePreserving_sub_left x
  have hg_shift : Integrable (fun t : AddCircle (2 : ℝ) => (g : AddCircle (2 : ℝ) → ℂ) (x - t)) haar2 :=
    hmp.integrable_comp_of_integrable ((Lp.memLp g).integrable one_le_two)
  have hint_k : ∀ k ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ),
      Integrable (fun t : AddCircle (2 : ℝ) =>
        (fejerWeight ((N : ℝ) / 2) k : ℂ) * fourier (T := (2 : ℝ)) k t *
          (g : AddCircle (2 : ℝ) → ℂ) (x - t)) haar2 := fun k _ =>
    hg_shift.bdd_mul (c := 1)
      (continuous_const.mul (map_continuous (fourier k))).aestronglyMeasurable
      (Eventually.of_forall fun t => by
        rw [norm_mul, show ‖fourier (T := (2 : ℝ)) k t‖ = 1 by rw [fourier_apply]; exact Circle.norm_coe _,
          mul_one, Complex.norm_real, Real.norm_of_nonneg (fejerWeight_nonneg _ _)]
        exact fejerWeight_le_one hM_pos k)
  rw [integral_finsetSum _ hint_k]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hconst : (fun t : AddCircle (2 : ℝ) =>
      (fejerWeight ((N : ℝ) / 2) k : ℂ) * fourier (T := (2 : ℝ)) k t *
        (g : AddCircle (2 : ℝ) → ℂ) (x - t)) =
      fun t => ((fejerWeight ((N : ℝ) / 2) k : ℂ) * fourier (T := (2 : ℝ)) k x) *
        (fourier (T := (2 : ℝ)) (-k) (x - t) * (g : AddCircle (2 : ℝ) → ℂ) (x - t)) := by
    ext t
    have hsplit : fourier (T := (2 : ℝ)) k x * fourier (T := (2 : ℝ)) (-k) (x - t) =
        fourier (T := (2 : ℝ)) k t := by
      obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective x
      obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective t
      rw [← QuotientAddGroup.mk_sub]; simp only [fourier_coe_apply, ← Complex.exp_add]
      congr 1; push_cast; ring
    rw [← hsplit]; ring
  rw [hconst, integral_const_mul]
  have hme : MeasurableEmbedding (fun t : AddCircle (2 : ℝ) => x - t) := by
    simpa [Function.comp_def, sub_eq_add_neg] using
      ((MeasurableEquiv.addLeft x).measurableEmbedding).comp
        (MeasurableEquiv.neg (AddCircle (2 : ℝ))).measurableEmbedding
  have hint_shift : ∫ t : AddCircle (2 : ℝ),
      fourier (T := (2 : ℝ)) (-k) (x - t) * (g : AddCircle (2 : ℝ) → ℂ) (x - t) ∂haar2 =
      fourierEquiv2 g k := by
    rw [fourierEquiv2_apply]
    exact hmp.integral_comp hme (fun u => fourier (-k) u * (g : AddCircle (2 : ℝ) → ℂ) u)
  rw [hint_shift]; ring

/-- **Literal Fejér `L¹`-Unitarity (`N ≥ 1`):**
if `‖g t‖ ≤ B` a.e. on `AddCircle 2`, then `‖(K_{N/2} g)(x)‖ ≤ B` for ALL `x : AddCircle 2`. -/
theorem norm_fourierEval_fejerOp_le {N : ℕ} (hN : 0 < N) {g : Circle2L2} {B : ℝ}
    (hg : ∀ᵐ t ∂haar2, ‖(g : AddCircle (2 : ℝ) → ℂ) t‖ ≤ B) (x : AddCircle (2 : ℝ)) :
    ‖fourierEval (fejerOp ((N : ℝ) / 2) (by positivity) g) x‖ ≤ B := by
  rw [fourierEval_fejerOp_eq_conv hN g x]
  have hmp := measurePreserving_sub_left x
  have hg_shift : ∀ᵐ t ∂haar2, ‖(g : AddCircle (2 : ℝ) → ℂ) (x - t)‖ ≤ B :=
    hmp.quasiMeasurePreserving.ae (p := fun u => ‖(g : AddCircle (2 : ℝ) → ℂ) u‖ ≤ B) hg
  have hint_rhs : Integrable (fun t : AddCircle (2 : ℝ) => fejerKernel N t * B) haar2 :=
    ((continuous_fejerKernel N).mul continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_lhs : Integrable (fun t : AddCircle (2 : ℝ) =>
      ‖(fejerKernel N t : ℂ) * (g : AddCircle (2 : ℝ) → ℂ) (x - t)‖) haar2 := by
    have h1 : Integrable (fun t : AddCircle (2 : ℝ) => (g : AddCircle (2 : ℝ) → ℂ) (x - t)) haar2 :=
      hmp.integrable_comp_of_integrable ((Lp.memLp g).integrable one_le_two)
    refine (h1.bdd_mul (c := (N : ℝ))
      (Complex.continuous_ofReal.comp (continuous_fejerKernel N)).aestronglyMeasurable
      (Eventually.of_forall fun t => ?_)).norm
    simp only [Function.comp_apply, Complex.norm_real, Real.norm_of_nonneg (fejerKernel_nonneg N t)]
    unfold fejerKernel
    have htri : ‖∑ j ∈ Finset.range N, fourier (T := (2 : ℝ)) (j : ℤ) t‖ ≤ (N : ℝ) := by
      calc
        _ ≤ ∑ j ∈ Finset.range N, ‖fourier (T := (2 : ℝ)) (j : ℤ) t‖ := norm_sum_le _ _
        _ = ∑ _j ∈ Finset.range N, (1 : ℝ) := Finset.sum_congr rfl fun j _ => by
              rw [fourier_apply]; exact Circle.norm_coe _
        _ = (N : ℝ) := by simp
    have hsq : ‖∑ j ∈ Finset.range N, fourier (T := (2 : ℝ)) (j : ℤ) t‖ ^ 2 ≤ (N : ℝ) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have := mul_le_mul_of_nonneg_left hsq (show (0 : ℝ) ≤ 1 / (N : ℝ) by positivity)
    linarith [show (1 / (N : ℝ)) * (N : ℝ) ^ 2 = (N : ℝ) by field_simp [hN_pos.ne']]
  calc
    ‖∫ t : AddCircle (2 : ℝ), (fejerKernel N t : ℂ) * (g : AddCircle (2 : ℝ) → ℂ) (x - t) ∂haar2‖
        ≤ ∫ t : AddCircle (2 : ℝ), ‖(fejerKernel N t : ℂ) * (g : AddCircle (2 : ℝ) → ℂ) (x - t)‖ ∂haar2 :=
          norm_integral_le_integral_norm _
    _ ≤ ∫ t : AddCircle (2 : ℝ), fejerKernel N t * B ∂haar2 := by
        refine integral_mono_ae hint_lhs hint_rhs ?_
        filter_upwards [hg_shift] with t ht
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (fejerKernel_nonneg N t)]
        exact mul_le_mul_of_nonneg_left ht (fejerKernel_nonneg N t)
    _ = (∫ t : AddCircle (2 : ℝ), fejerKernel N t ∂haar2) * B := integral_mul_const _ _
    _ = B := by rw [integral_fejerKernel hN, one_mul]

/-! ## 2. Quadratic Fejér Kernel Bound `x² F_N(x) ≤ 1 / N` on `[-1, 1]` -/

/-- Pointwise quadratic decay of the Fejér kernel: `x² * F_N(x) ≤ 1 / N` for `x ∈ [-1, 1]`, `N ≥ 1`. -/
theorem sq_mul_fejerKernel_le {N : ℕ} (hN : 0 < N) {x : ℝ} (hx : |x| ≤ 1) :
    x ^ 2 * fejerKernel N (x : AddCircle (2 : ℝ)) ≤ 1 / (N : ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  -- Telescoping: `(e^{iπx} - 1) * ∑_{j < N} e^{iπjx} = e^{iπNx} - 1`
  have htele : (fourier (T := (2 : ℝ)) 1 (x : AddCircle (2 : ℝ)) - 1) *
      (∑ j ∈ Finset.range N, fourier (T := (2 : ℝ)) (j : ℤ) (x : AddCircle (2 : ℝ))) =
      fourier (T := (2 : ℝ)) (N : ℤ) (x : AddCircle (2 : ℝ)) - 1 := by
    rw [Finset.mul_sum]
    have hstep : ∀ j : ℕ, (fourier (T := (2 : ℝ)) 1 (x : AddCircle (2 : ℝ)) - 1) *
        fourier (T := (2 : ℝ)) (j : ℤ) (x : AddCircle (2 : ℝ)) =
        fourier (T := (2 : ℝ)) ((j + 1 : ℕ) : ℤ) (x : AddCircle (2 : ℝ)) -
        fourier (T := (2 : ℝ)) (j : ℤ) (x : AddCircle (2 : ℝ)) := by
      intro j
      rw [sub_mul, one_mul, ← fourier_add, show (1 : ℤ) + (j : ℤ) = ((j + 1 : ℕ) : ℤ) by omega]
    simp_rw [hstep]
    rw [Finset.sum_range_sub (fun j : ℕ => fourier (T := (2 : ℝ)) (j : ℤ) (x : AddCircle (2 : ℝ))) N]
    simp
  have hnorm_rhs : ‖fourier (T := (2 : ℝ)) (N : ℤ) (x : AddCircle (2 : ℝ)) - 1‖ ^ 2 ≤ 4 := by
    have hle : ‖fourier (T := (2 : ℝ)) (N : ℤ) (x : AddCircle (2 : ℝ)) - 1‖ ≤ 2 := by
      calc
        _ ≤ ‖fourier (T := (2 : ℝ)) (N : ℤ) (x : AddCircle (2 : ℝ))‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = 2 := by rw [fourier_apply, Circle.norm_coe, norm_one]; norm_num
    nlinarith [norm_nonneg (fourier (T := (2 : ℝ)) (N : ℤ) (x : AddCircle (2 : ℝ)) - 1)]
  have hnorm_fac : 4 * x ^ 2 ≤ ‖fourier (T := (2 : ℝ)) 1 (x : AddCircle (2 : ℝ)) - 1‖ ^ 2 := by
    have heq : ‖fourier (T := (2 : ℝ)) 1 (x : AddCircle (2 : ℝ)) - 1‖ ^ 2 =
        4 * Real.sin (Real.pi * (x / 2)) ^ 2 := by
      have hf1 : fourier (T := (2 : ℝ)) 1 (x : AddCircle (2 : ℝ)) =
          Complex.exp ((Real.pi * x : ℝ) * Complex.I) := by
        rw [fourier_coe_apply]; congr 1; push_cast; ring
      rw [hf1, Complex.exp_mul_I, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.one_re, Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.one_im,
        Complex.cos_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_re, Complex.sin_ofReal_im]
      have hsc := Real.sin_sq_add_cos_sq (Real.pi * x)
      have h2 := Real.cos_two_mul (Real.pi * (x / 2))
      have h2' : 2 * (Real.pi * (x / 2)) = Real.pi * x := by ring
      rw [h2'] at h2
      have hsc2 := Real.sin_sq_add_cos_sq (Real.pi * (x / 2))
      nlinarith
    rw [heq]
    have hj := abs_le_half_abs_sin_pi (d := x / 2) (by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith)
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hj 2
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), div_pow, sq_abs, mul_pow, sq_abs] at hsq
    nlinarith
  have hprod_le : 4 * x ^ 2 * ‖∑ j ∈ Finset.range N, fourier (T := (2 : ℝ)) (j : ℤ) (x : AddCircle (2 : ℝ))‖ ^ 2 ≤ 4 := by
    calc
      4 * x ^ 2 * ‖∑ j ∈ Finset.range N, fourier (T := (2 : ℝ)) (j : ℤ) (x : AddCircle (2 : ℝ))‖ ^ 2
          ≤ ‖fourier (T := (2 : ℝ)) 1 (x : AddCircle (2 : ℝ)) - 1‖ ^ 2 *
              ‖∑ j ∈ Finset.range N, fourier (T := (2 : ℝ)) (j : ℤ) (x : AddCircle (2 : ℝ))‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hnorm_fac (sq_nonneg _)
      _ = ‖(fourier (T := (2 : ℝ)) 1 (x : AddCircle (2 : ℝ)) - 1) *
            ∑ j ∈ Finset.range N, fourier (T := (2 : ℝ)) (j : ℤ) (x : AddCircle (2 : ℝ))‖ ^ 2 := by
            rw [norm_mul, mul_pow]
      _ = ‖fourier (T := (2 : ℝ)) (N : ℤ) (x : AddCircle (2 : ℝ)) - 1‖ ^ 2 := by rw [htele]
      _ ≤ 4 := hnorm_rhs
  unfold fejerKernel
  have h1 : x ^ 2 * ‖∑ j ∈ Finset.range N, fourier (T := (2 : ℝ)) (j : ℤ) (x : AddCircle (2 : ℝ))‖ ^ 2 ≤ 1 := by
    linarith
  have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 1 / (N : ℝ) by positivity)
  linarith

/-! ## 3. Cauchy–Schwarz `√(2 M)` Bound & Real-`M` Rounding Bound -/

/-- MVT bound on the Fejér `ℓ²`-norm: `∑_{k=1}^{⌊2M⌋} (1 - k / (2M))² ≤ 2 M / 3` for `M ≥ 1`. -/
lemma sum_fejerWeight_sq_le {M : ℝ} (hM : 1 ≤ M) :
    ∑ k ∈ Finset.Icc (1 : ℕ) (Nat.floor (2 * M)), (1 - (k : ℝ) / (2 * M)) ^ 2 ≤ 2 * M / 3 := by
  have hM_pos : 0 < M := by linarith
  let G : ℝ → ℝ := fun x => -(2 * M / 3) * (1 - x / (2 * M)) ^ 3
  have hstep : ∀ k ∈ Finset.Icc (1 : ℕ) (Nat.floor (2 * M)),
      (1 - (k : ℝ) / (2 * M)) ^ 2 ≤ G (k : ℝ) - G ((k - 1 : ℕ) : ℝ) := by
    intro k hk
    simp only [Finset.mem_Icc] at hk
    have hk_le : (k : ℝ) ≤ 2 * M :=
      le_trans (by exact_mod_cast hk.2) (Nat.floor_le (by linarith))
    have hderiv : ∀ x : ℝ, HasDerivAt G ((1 - x / (2 * M)) ^ 2) x := by
      intro x
      have hd1 : HasDerivAt (fun y => 1 - y / (2 * M)) (-(1 / (2 * M))) x :=
        ((hasDerivAt_id x).div_const (2 * M)).const_sub 1
      have hd2 := (hd1.pow 3).const_mul (-(2 * M / 3))
      have hval : -(2 * M / 3) * ((3 : ℕ) * (1 - x / (2 * M)) ^ (3 - 1) * -(1 / (2 * M))) =
          (1 - x / (2 * M)) ^ 2 := by
        norm_num; field_simp [hM_pos.ne']
      rw [← hval]; exact hd2
    have hab : ((k - 1 : ℕ) : ℝ) < (k : ℝ) := by
      have : k - 1 < k := Nat.sub_lt hk.1 Nat.one_pos
      exact_mod_cast this
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope G (fun x => (1 - x / (2 * M)) ^ 2)
      hab (fun x _ => (hderiv x).continuousAt.continuousWithinAt) (fun x _ => hderiv x)
    have hdiff : (k : ℝ) - ((k - 1 : ℕ) : ℝ) = 1 := by
      rw [Nat.cast_sub hk.1, Nat.cast_one]; ring
    rw [hdiff, div_one] at hslope
    rw [← hslope]
    have h1 : 0 ≤ 1 - (k : ℝ) / (2 * M) := by
      have : (k : ℝ) / (2 * M) ≤ 1 := (div_le_one (by positivity)).mpr hk_le
      linarith
    have h2 : 1 - (k : ℝ) / (2 * M) ≤ 1 - c / (2 * M) := by
      have : c / (2 * M) ≤ (k : ℝ) / (2 * M) := div_le_div_of_nonneg_right hc.2.le (by positivity)
      linarith
    exact pow_le_pow_left₀ h1 h2 2
  have hN_eq : Finset.Icc (1 : ℕ) (Nat.floor (2 * M)) =
      (Finset.range (Nat.floor (2 * M))).image (· + 1) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]; constructor
    · intro ⟨h1, h2⟩; exact ⟨k - 1, by omega, by omega⟩
    · rintro ⟨j, hj, rfl⟩; omega
  calc
    ∑ k ∈ Finset.Icc (1 : ℕ) (Nat.floor (2 * M)), (1 - (k : ℝ) / (2 * M)) ^ 2
        ≤ ∑ k ∈ Finset.Icc (1 : ℕ) (Nat.floor (2 * M)), (G (k : ℝ) - G ((k - 1 : ℕ) : ℝ)) :=
          Finset.sum_le_sum hstep
    _ = ∑ j ∈ Finset.range (Nat.floor (2 * M)), (G ((j + 1 : ℕ) : ℝ) - G (j : ℝ)) := by
        rw [hN_eq, Finset.sum_image (by intro a _ b _ h; exact Nat.add_right_cancel h)]
        refine Finset.sum_congr rfl fun j _ => by simp
    _ = G ((Nat.floor (2 * M) : ℕ) : ℝ) - G 0 := Finset.sum_range_sub (fun j : ℕ => G (j : ℝ)) _
    _ ≤ 0 - G 0 := by
        have hle : (Nat.floor (2 * M) : ℝ) ≤ 2 * M := Nat.floor_le (by linarith)
        have h1 : 0 ≤ 1 - (Nat.floor (2 * M) : ℝ) / (2 * M) := by
          have : (Nat.floor (2 * M) : ℝ) / (2 * M) ≤ 1 := (div_le_one (by positivity)).mpr hle
          linarith
        have hG_le : G ((Nat.floor (2 * M) : ℕ) : ℝ) ≤ 0 := by
          dsimp only [G]
          have : 0 ≤ (1 - (Nat.floor (2 * M) : ℝ) / (2 * M)) ^ 3 := pow_nonneg h1 3
          nlinarith
        linarith
    _ = 2 * M / 3 := by simp [G]

/-- **Cauchy–Schwarz on `K_{2M}` (`ĝ(0) = 0`, all real `M ≥ 1`):**
`‖fourierEval (fejerOp M hM g) t‖ ≤ √(2 M) * ‖g‖`. -/
theorem norm_fourierEval_fejerOp_le_sqrt_two_M {M : ℝ} (hM : 1 ≤ M) {g : Circle2L2}
    (hg0 : fourierEquiv2 g 0 = 0) (t : AddCircle (2 : ℝ)) :
    ‖fourierEval (fejerOp M (by linarith) g) t‖ ≤ Real.sqrt (2 * M) * ‖g‖ := by
  have hM_pos : 0 < M := by linarith
  set N : ℕ := Nat.floor (2 * M)
  rw [fourierEval_fejerOp_eq_finset hM_pos g t]
  set S : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
  have htri : ‖∑ k ∈ S, (fejerWeight M k : ℂ) * fourierEquiv2 g k * fourier (T := (2 : ℝ)) k t‖ ≤
      ∑ k ∈ S, fejerWeight M k * ‖fourierEquiv2 g k‖ := by
    calc
      _ ≤ ∑ k ∈ S, ‖(fejerWeight M k : ℂ) * fourierEquiv2 g k * fourier (T := (2 : ℝ)) k t‖ :=
            norm_sum_le _ _
      _ = ∑ k ∈ S, fejerWeight M k * ‖fourierEquiv2 g k‖ := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [norm_mul, norm_mul, show ‖fourier (T := (2 : ℝ)) k t‖ = 1 by
                rw [fourier_apply]; exact Circle.norm_coe _, mul_one, Complex.norm_real,
              Real.norm_of_nonneg (fejerWeight_nonneg M k)]
  -- Remove `k = 0` since `ĝ(0) = 0`, then apply Cauchy–Schwarz on `S.erase 0`
  have h0_zero : fejerWeight M 0 * ‖fourierEquiv2 g 0‖ = 0 := by rw [hg0, norm_zero, mul_zero]
  have hsum_erase : ∑ k ∈ S, fejerWeight M k * ‖fourierEquiv2 g k‖ =
      ∑ k ∈ S.erase 0, fejerWeight M k * ‖fourierEquiv2 g k‖ := by
    by_cases h0 : (0 : ℤ) ∈ S
    · rw [← Finset.add_sum_erase S _ h0, h0_zero, zero_add]
    · rw [Finset.erase_eq_of_notMem h0]
  have hw_sq : ∑ k ∈ S.erase 0, (fejerWeight M k) ^ 2 ≤ 2 * M := by
    have hsplit : S.erase 0 =
        ((Finset.Icc (1 : ℕ) N).image (fun n : ℕ => (n : ℤ))) ∪
        ((Finset.Icc (1 : ℕ) N).image (fun n : ℕ => -(n : ℤ))) := by
      ext k; simp only [Finset.mem_erase, Finset.mem_Icc, Finset.mem_union, Finset.mem_image, S]
      constructor
      · rintro ⟨hk0, hlo, hhi⟩
        rcases lt_or_gt_of_ne hk0 with hlt | hgt
        · right; exact ⟨(-k).toNat, ⟨by omega, by omega⟩, by omega⟩
        · left; exact ⟨k.toNat, ⟨by omega, by omega⟩, by omega⟩
      · rintro (⟨n, ⟨h1, h2⟩, rfl⟩ | ⟨n, ⟨h1, h2⟩, rfl⟩) <;> refine ⟨by omega, by omega, by omega⟩
    have hdisj : Disjoint ((Finset.Icc (1 : ℕ) N).image (fun n : ℕ => (n : ℤ)))
        ((Finset.Icc (1 : ℕ) N).image (fun n : ℕ => -(n : ℤ))) := by
      rw [Finset.disjoint_left]
      intro k h1 h2
      simp only [Finset.mem_image, Finset.mem_Icc] at h1 h2
      rcases h1 with ⟨a, ⟨ha1, _⟩, rfl⟩
      rcases h2 with ⟨b, ⟨hb1, _⟩, hEq⟩
      omega
    rw [hsplit, Finset.sum_union hdisj,
      Finset.sum_image (by intro a _ b _ h; exact Int.ofNat.inj h),
      Finset.sum_image (by intro a _ b _ h; exact Int.ofNat.inj (neg_inj.mp h))]
    have hpos_eq : ∀ n ∈ Finset.Icc (1 : ℕ) N,
        fejerWeight M (n : ℤ) ^ 2 = (1 - (n : ℝ) / (2 * M)) ^ 2 := by
      intro n hn
      simp only [Finset.mem_Icc] at hn
      have hn_le : (n : ℝ) ≤ 2 * M := le_trans (by exact_mod_cast hn.2) (Nat.floor_le (by linarith))
      have h1 : 0 ≤ 1 - (n : ℝ) / (2 * M) := by
        have : (n : ℝ) / (2 * M) ≤ 1 := (div_le_one (by positivity)).mpr hn_le; linarith
      unfold fejerWeight
      rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg n), max_eq_right h1]
    have hneg_eq : ∀ n ∈ Finset.Icc (1 : ℕ) N,
        fejerWeight M (-(n : ℤ)) ^ 2 = (1 - (n : ℝ) / (2 * M)) ^ 2 := by
      intro n hn; rw [fejerWeight_neg]; exact hpos_eq n hn
    rw [Finset.sum_congr rfl hpos_eq, Finset.sum_congr rfl hneg_eq]
    have hbd := sum_fejerWeight_sq_le hM
    linarith
  have hg_sq : ∑ k ∈ S.erase 0, ‖fourierEquiv2 g k‖ ^ 2 ≤ ‖g‖ ^ 2 := by
    rw [← norm_fourierEquiv2, lp2_norm_sq_eq_tsum]
    exact (lp2_hasSum_norm_sq (fourierEquiv2 g)).summable.sum_le_tsum (S.erase 0) (fun _ _ => sq_nonneg _)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (S.erase 0) (fun k => fejerWeight M k)
    (fun k => ‖fourierEquiv2 g k‖)
  have hsq_le : (∑ k ∈ S.erase 0, fejerWeight M k * ‖fourierEquiv2 g k‖) ^ 2 ≤
      (Real.sqrt (2 * M) * ‖g‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    exact le_trans hcs (mul_le_mul hw_sq hg_sq (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
  have hlhs_nn : 0 ≤ ∑ k ∈ S.erase 0, fejerWeight M k * ‖fourierEquiv2 g k‖ :=
    Finset.sum_nonneg fun k _ => mul_nonneg (fejerWeight_nonneg M k) (norm_nonneg _)
  have hrhs_nn : 0 ≤ Real.sqrt (2 * M) * ‖g‖ := by positivity
  have hfin : ∑ k ∈ S.erase 0, fejerWeight M k * ‖fourierEquiv2 g k‖ ≤ Real.sqrt (2 * M) * ‖g‖ := by
    nlinarith
  linarith

/-- Real-`M` rounding bound: `‖(K_{2M} - K_{⌊2M⌋/2}) v₁'‖_∞ ≤ π v₁(1) / M` for all `M ≥ 1`. -/
theorem norm_fourierEval_fejerOp_sub_floor_v1Deriv_le (m : UncorrelatedBlockPhaseModel)
    {M : ℝ} (hM : 1 ≤ M) (t : AddCircle (2 : ℝ)) :
    ‖fourierEval (fejerOp M (by linarith) (v1DerivL2 m)) t -
      fourierEval (fejerOp ((Nat.floor (2 * M) : ℝ) / 2) (by
        have h2 : (2 : ℕ) ≤ Nat.floor (2 * M) := Nat.le_floor (by norm_num; linarith)
        have : (2 : ℝ) ≤ (Nat.floor (2 * M) : ℝ) := by exact_mod_cast h2
        linarith) (v1DerivL2 m)) t‖ ≤ Real.pi * m.v1 / M := by
  have hM_pos : 0 < M := by linarith
  set N : ℕ := Nat.floor (2 * M)
  have hN2 : 2 ≤ N := Nat.le_floor (by norm_num; linarith)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_le : (N : ℝ) ≤ 2 * M := Nat.floor_le (by linarith)
  have h2M_lt : 2 * M < (N : ℝ) + 1 := Nat.lt_floor_add_one (2 * M)
  have hN_half_pos : 0 < (N : ℝ) / 2 := by positivity
  rw [fourierEval_fejerOp_eq_finset hM_pos, fourierEval_fejerOp_eq_finset hN_half_pos]
  have hfl_eq : Nat.floor (2 * ((N : ℝ) / 2)) = N := by
    rw [show 2 * ((N : ℝ) / 2) = (N : ℝ) by ring, Nat.floor_natCast]
  rw [hfl_eq, ← Finset.sum_sub_distrib]
  set S : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
  have htri : ‖∑ k ∈ S, ((fejerWeight M k : ℂ) * fourierEquiv2 (v1DerivL2 m) k * fourier k t -
        (fejerWeight ((N : ℝ) / 2) k : ℂ) * fourierEquiv2 (v1DerivL2 m) k * fourier k t)‖ ≤
      ∑ k ∈ S, |fejerWeight M k - fejerWeight ((N : ℝ) / 2) k| * ‖fourierEquiv2 (v1DerivL2 m) k‖ := by
    calc
      _ ≤ ∑ k ∈ S, ‖(fejerWeight M k : ℂ) * fourierEquiv2 (v1DerivL2 m) k * fourier k t -
            (fejerWeight ((N : ℝ) / 2) k : ℂ) * fourierEquiv2 (v1DerivL2 m) k * fourier k t‖ :=
          norm_sum_le _ _
      _ = ∑ k ∈ S, |fejerWeight M k - fejerWeight ((N : ℝ) / 2) k| * ‖fourierEquiv2 (v1DerivL2 m) k‖ := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [show (fejerWeight M k : ℂ) * fourierEquiv2 (v1DerivL2 m) k * fourier k t -
              (fejerWeight ((N : ℝ) / 2) k : ℂ) * fourierEquiv2 (v1DerivL2 m) k * fourier k t =
              (((fejerWeight M k - fejerWeight ((N : ℝ) / 2) k : ℝ)) : ℂ) *
                fourierEquiv2 (v1DerivL2 m) k * fourier k t by push_cast; ring]
          rw [norm_mul, norm_mul, show ‖fourier (T := (2 : ℝ)) k t‖ = 1 by
              rw [fourier_apply]; exact Circle.norm_coe _, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hterm : ∀ k ∈ S, |fejerWeight M k - fejerWeight ((N : ℝ) / 2) k| *
      ‖fourierEquiv2 (v1DerivL2 m) k‖ ≤ if k = 0 then 0 else Real.pi * m.v1 / (2 * M * (N : ℝ)) := by
    intro k hk
    by_cases hk0 : k = 0
    · subst hk0; simp
    · simp only [hk0, ↓reduceIte]
      simp only [Finset.mem_Icc, S] at hk
      have hk_leN : |(k : ℝ)| ≤ (N : ℝ) := abs_le.mpr ⟨by exact_mod_cast hk.1, by exact_mod_cast hk.2⟩
      have hk_pos : (0 : ℝ) < |(k : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hk0)
      have hw1 : fejerWeight M k = 1 - |(k : ℝ)| / (2 * M) := by
        unfold fejerWeight
        have : |(k : ℝ)| / (2 * M) ≤ 1 := (div_le_one (by positivity)).mpr (le_trans hk_leN hN_le)
        exact max_eq_right (by linarith)
      have hw2 : fejerWeight ((N : ℝ) / 2) k = 1 - |(k : ℝ)| / (N : ℝ) := by
        unfold fejerWeight
        rw [show 2 * ((N : ℝ) / 2) = (N : ℝ) by ring]
        have : |(k : ℝ)| / (N : ℝ) ≤ 1 := (div_le_one hN_pos).mpr hk_leN
        exact max_eq_right (by linarith)
      have hdiff : |fejerWeight M k - fejerWeight ((N : ℝ) / 2) k| ≤ |(k : ℝ)| / (2 * M * (N : ℝ)) := by
        rw [hw1, hw2, show (1 - |(k : ℝ)| / (2 * M)) - (1 - |(k : ℝ)| / (N : ℝ)) =
          |(k : ℝ)| * (2 * M - (N : ℝ)) / (2 * M * (N : ℝ)) by field_simp [hM_pos.ne', hN_pos.ne']; ring]
        rw [abs_of_nonneg (div_nonneg (mul_nonneg hk_pos.le (by linarith)) (by positivity))]
        exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
      have hfc := norm_fourierEquiv2_v1DerivL2_le m hk0
      calc
        |fejerWeight M k - fejerWeight ((N : ℝ) / 2) k| * ‖fourierEquiv2 (v1DerivL2 m) k‖
            ≤ (|(k : ℝ)| / (2 * M * (N : ℝ))) * (Real.pi * m.v1 / |(k : ℝ)|) :=
              mul_le_mul hdiff hfc (norm_nonneg _) (by positivity)
        _ = Real.pi * m.v1 / (2 * M * (N : ℝ)) := by field_simp [hk_pos.ne', hM_pos.ne', hN_pos.ne']
  have hcard : (S.erase 0).card = 2 * N := by
    have h0 : (0 : ℤ) ∈ S := by simp [S]
    rw [Finset.card_erase_of_mem h0]
    have hc : S.card = (2 * N + 1 : ℕ) := by
      simp only [S, Int.card_Icc]; omega
    omega
  calc
    ‖∑ k ∈ S, ((fejerWeight M k : ℂ) * fourierEquiv2 (v1DerivL2 m) k * fourier k t -
        (fejerWeight ((N : ℝ) / 2) k : ℂ) * fourierEquiv2 (v1DerivL2 m) k * fourier k t)‖
        ≤ ∑ k ∈ S, |fejerWeight M k - fejerWeight ((N : ℝ) / 2) k| * ‖fourierEquiv2 (v1DerivL2 m) k‖ := htri
    _ ≤ ∑ k ∈ S, (if k = 0 then (0 : ℝ) else Real.pi * m.v1 / (2 * M * (N : ℝ))) :=
        Finset.sum_le_sum hterm
    _ = ∑ _k ∈ S.erase 0, (Real.pi * m.v1 / (2 * M * (N : ℝ))) := by
        have h0 : (0 : ℤ) ∈ S := by simp [S]
        rw [← Finset.add_sum_erase S _ h0, show (if (0 : ℤ) = 0 then (0 : ℝ) else Real.pi * m.v1 / (2 * M * (N : ℝ))) = 0 by simp, zero_add]
        refine Finset.sum_congr rfl fun k hk => by simp [Finset.ne_of_mem_erase hk]
    _ = ((2 * N : ℕ) : ℝ) * (Real.pi * m.v1 / (2 * M * (N : ℝ))) := by
        rw [Finset.sum_const, hcard, nsmul_eq_mul]
    _ = Real.pi * m.v1 / M := by push_cast; field_simp [hM_pos.ne', hN_pos.ne']

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Concrete witness: `fejerKernel 4` is nonnegative, integrates to `1`, and obeys `x² F_4(x) ≤ 1/4`. -/
example :
    0 ≤ fejerKernel 4 (0 : AddCircle (2 : ℝ)) ∧
    (∫ t : AddCircle (2 : ℝ), fejerKernel 4 t ∂haar2) = 1 ∧
    (1 / 2 : ℝ) ^ 2 * fejerKernel 4 ((1 / 2 : ℝ) : AddCircle (2 : ℝ)) ≤ 1 / 4 :=
  ⟨fejerKernel_nonneg 4 0, integral_fejerKernel (by norm_num),
   by simpa using sq_mul_fejerKernel_le (N := 4) (by norm_num) (x := 1 / 2) (by norm_num)⟩

end HardGapBarrier1.AdjointConservation
