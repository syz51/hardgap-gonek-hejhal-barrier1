/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
/-
Foundations of `Lib-Op` (`standalone formalization`, Milestone M2):
Rotfel'd Concave Subadditivity & Schatten `p`-Quasi-Triangle Inequality (`0 < p ≤ 1`).

Proves the full infinite-dimensional Rotfel'd subadditivity theorem on complex Hilbert spaces
via elementary Ky Fan truncation majorization and finite piecewise-linear concave envelopes:
1. **Truncation Subadditivity (`ennreal_tsum_min_singularValue_add_le`):**
   for all compact `A, B : H₁ →L[ℂ] H₂` and all `t ≥ 0`,
   `∑'_k min (s_k(A + B)) t ≤ ∑'_k min (s_k(A)) t + ∑'_k min (s_k(B)) t` in `ℝ≥0∞`.
2. **General Concave Rotfel'd Theorem (`rotfeld_concave_ennreal`, `rotfeld_concave_tsum`):**
   for every nondecreasing concave function `f : [0, ∞) → [0, ∞)` with `f 0 = 0`,
   `∑'_k f (s_k(A + B)) ≤ ∑'_k f (s_k(A)) + ∑'_k f (s_k(B))`.
3. **Schatten `p`-Quasi-Triangle Inequality (`0 < p ≤ 1`):**
   `IsSchatten p A → IsSchatten p B → IsSchatten p (A + B)` and
   `‖A + B‖_p^p ≤ ‖A‖_p^p + ‖B‖_p^p` (`rotfeld_rpow_tsum`, `schattenNorm_rpow_add_le_of_le_one`),
   plus trace-form `Re Tr(|A + B|^p) ≤ Re Tr(|A|^p) + Re Tr(|B|^p)` (`opTrace_absPowerOp_add_le`)
   and Carleman-ready logarithmic subadditivity
   `∑'_k log (1 + s_k(A + B)) ≤ ∑'_k log (1 + s_k(A)) + ∑'_k log (1 + s_k(B))`.
-/
import Foundations.LibOp.TraceClass
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

set_option autoImplicit false

namespace Foundations.LibOp

open ContinuousLinearMap InnerProductSpace Filter Topology
open scoped InnerProduct ENNReal

section RotfeldCore

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]

/-- Threshold index for an antitone sequence tending to `0`: for any `t > 0`, there exists `m : ℕ`
such that `t ≤ s k` for all `k < m` and `s k < t` for all `k ≥ m`. -/
private lemma exists_threshold_nat {s : ℕ → ℝ} (hanti : Antitone s)
    (hlim : Tendsto s atTop (𝓝 0)) {t : ℝ} (ht : 0 < t) :
    ∃ m : ℕ, (∀ k < m, t ≤ s k) ∧ (∀ k ≥ m, s k < t) := by
  have hev : ∃ N, s N < t := by
    rw [Metric.tendsto_atTop] at hlim
    obtain ⟨N, hN⟩ := hlim t ht
    have h1 := hN N le_rfl
    rw [Real.dist_eq, sub_zero] at h1
    exact ⟨N, lt_of_le_of_lt (le_abs_self _) h1⟩
  classical
  let m := Nat.find hev
  refine ⟨m, fun k hk => ?_, fun k hk => ?_⟩
  · exact not_lt.mp (Nat.find_min hev hk)
  · exact lt_of_le_of_lt (hanti hk) (Nat.find_spec hev)

/-- **Core Rotfel'd Truncation Subadditivity:**
For all compact `A, B : H₁ →L[ℂ] H₂` and all `t ≥ 0`,
`∑'_k ofReal (min (s_k(A + B)) t) ≤ ∑'_k ofReal (min (s_k(A)) t) + ∑'_k ofReal (min (s_k(B)) t)`. -/
theorem ennreal_tsum_min_singularValue_add_le {A B : H₁ →L[ℂ] H₂}
    (hA : IsCompactOperator A) (hB : IsCompactOperator B) {t : ℝ} (ht : 0 ≤ t) :
    ∑' k : ℕ, ENNReal.ofReal (min (singularValue (A + B) k) t) ≤
      (∑' k : ℕ, ENNReal.ofReal (min (singularValue A k) t)) +
        ∑' k : ℕ, ENNReal.ofReal (min (singularValue B k) t) := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · have h0 : ∀ T : H₁ →L[ℂ] H₂, ∀ k, min (singularValue T k) 0 = 0 := fun T k =>
      min_eq_right (singularValue_nonneg T k)
    simp [h0]
  · obtain ⟨m, hm_ge, hm_lt⟩ := exists_threshold_nat (antitone_singularValue hA)
      (tendsto_singularValue_zero hA) ht_pos
    obtain ⟨n, hn_ge, hn_lt⟩ := exists_threshold_nat (antitone_singularValue hB)
      (tendsto_singularValue_zero hB) ht_pos
    let Am := schmidtPartialSum A m
    let Rm := A - Am
    let Bn := schmidtPartialSum B n
    let Sn := B - Bn
    have hK_Rm : IsCompactOperator Rm := hA.sub (hasRankLe_schmidtPartialSum A m).isCompactOperator
    have hK_Sn : IsCompactOperator Sn := hB.sub (hasRankLe_schmidtPartialSum B n).isCompactOperator
    have hrank_AB : HasRankLe (Am + Bn) (m + n) :=
      (hasRankLe_schmidtPartialSum A m).add (hasRankLe_schmidtPartialSum B n)
    have hshift : ∀ j : ℕ, singularValue (A + B) (m + n + j) ≤ singularValue (Rm + Sn) j := fun j => by
      have heq : A + B = (Am + Bn) + (Rm + Sn) := by dsimp only [Rm, Sn]; abel
      calc singularValue (A + B) (m + n + j)
          = singularValue ((Am + Bn) + (Rm + Sn)) (m + n + j) := by rw [heq]
        _ ≤ singularValue (Am + Bn) (m + n) + singularValue (Rm + Sn) j :=
            singularValue_add_le hrank_AB.isCompactOperator (hK_Rm.add hK_Sn) (m + n) j
        _ = singularValue (Rm + Sn) j := by
            rw [singularValue_eq_zero_of_hasRankLe hrank_AB le_rfl, zero_add]
    have htail_maj : ∀ M : ℕ,
        ∑ j ∈ Finset.range M, singularValue (A + B) (m + n + j) ≤
          (∑ j ∈ Finset.range M, singularValue A (m + j)) +
            ∑ j ∈ Finset.range M, singularValue B (n + j) := fun M => by
      calc ∑ j ∈ Finset.range M, singularValue (A + B) (m + n + j)
          ≤ ∑ j ∈ Finset.range M, singularValue (Rm + Sn) j := Finset.sum_le_sum fun j _ => hshift j
        _ = kyFanNorm (Rm + Sn) M := rfl
        _ ≤ kyFanNorm Rm M + kyFanNorm Sn M := kyFanNorm_add_le hK_Rm hK_Sn M
        _ = (∑ j ∈ Finset.range M, singularValue A (m + j)) +
              ∑ j ∈ Finset.range M, singularValue B (n + j) := by
            unfold kyFanNorm
            congr 1
            · exact Finset.sum_congr rfl fun j _ => singularValue_sub_schmidtPartialSum hA m j
            · exact Finset.sum_congr rfl fun j _ => singularValue_sub_schmidtPartialSum hB n j
    have hpart : ∀ M : ℕ,
        ∑ k ∈ Finset.range (m + n + M), ENNReal.ofReal (min (singularValue (A + B) k) t) ≤
          (∑' k : ℕ, ENNReal.ofReal (min (singularValue A k) t)) +
            ∑' k : ℕ, ENNReal.ofReal (min (singularValue B k) t) := fun M => by
      have hLHS_real : ∑ k ∈ Finset.range (m + n + M), min (singularValue (A + B) k) t ≤
          (∑ k ∈ Finset.range (m + M), min (singularValue A k) t) +
            ∑ k ∈ Finset.range (n + M), min (singularValue B k) t := by
        rw [Finset.sum_range_add (f := fun k => min (singularValue (A + B) k) t) (m + n) M,
          Finset.sum_range_add (f := fun k => min (singularValue A k) t) m M,
          Finset.sum_range_add (f := fun k => min (singularValue B k) t) n M]
        have hhead : ∑ k ∈ Finset.range (m + n), min (singularValue (A + B) k) t ≤
            (m : ℝ) * t + (n : ℝ) * t := by
          calc ∑ k ∈ Finset.range (m + n), min (singularValue (A + B) k) t
              ≤ ∑ _k ∈ Finset.range (m + n), t := Finset.sum_le_sum fun k _ => min_le_right _ _
            _ = (m + n : ℕ) * t := by simp
            _ = (m : ℝ) * t + (n : ℝ) * t := by push_cast; ring
        have htail : ∑ j ∈ Finset.range M, min (singularValue (A + B) (m + n + j)) t ≤
            (∑ j ∈ Finset.range M, singularValue A (m + j)) +
              ∑ j ∈ Finset.range M, singularValue B (n + j) :=
          (Finset.sum_le_sum fun j _ => min_le_left _ _).trans (htail_maj M)
        have hA_head : ∑ k ∈ Finset.range m, min (singularValue A k) t = (m : ℝ) * t := by
          have heq : ∑ k ∈ Finset.range m, min (singularValue A k) t = ∑ _k ∈ Finset.range m, t :=
            Finset.sum_congr rfl fun k hk => min_eq_right (hm_ge k (Finset.mem_range.mp hk))
          rw [heq]; simp
        have hB_head : ∑ k ∈ Finset.range n, min (singularValue B k) t = (n : ℝ) * t := by
          have heq : ∑ k ∈ Finset.range n, min (singularValue B k) t = ∑ _k ∈ Finset.range n, t :=
            Finset.sum_congr rfl fun k hk => min_eq_right (hn_ge k (Finset.mem_range.mp hk))
          rw [heq]; simp
        have hA_tail : ∑ j ∈ Finset.range M, min (singularValue A (m + j)) t =
            ∑ j ∈ Finset.range M, singularValue A (m + j) :=
          Finset.sum_congr rfl fun j _ => min_eq_left (hm_lt (m + j) (Nat.le_add_right m j)).le
        have hB_tail : ∑ j ∈ Finset.range M, min (singularValue B (n + j)) t =
            ∑ j ∈ Finset.range M, singularValue B (n + j) :=
          Finset.sum_congr rfl fun j _ => min_eq_left (hn_lt (n + j) (Nat.le_add_right n j)).le
        rw [hA_head, hB_head, hA_tail, hB_tail]
        linarith
      have hnnA : 0 ≤ ∑ k ∈ Finset.range (m + M), min (singularValue A k) t :=
        Finset.sum_nonneg fun k _ => le_min (singularValue_nonneg A k) ht
      have hnnB : 0 ≤ ∑ k ∈ Finset.range (n + M), min (singularValue B k) t :=
        Finset.sum_nonneg fun k _ => le_min (singularValue_nonneg B k) ht
      calc ∑ k ∈ Finset.range (m + n + M), ENNReal.ofReal (min (singularValue (A + B) k) t)
          = ENNReal.ofReal (∑ k ∈ Finset.range (m + n + M), min (singularValue (A + B) k) t) :=
            (ENNReal.ofReal_sum_of_nonneg fun k _ => le_min (singularValue_nonneg _ k) ht).symm
        _ ≤ ENNReal.ofReal ((∑ k ∈ Finset.range (m + M), min (singularValue A k) t) +
              ∑ k ∈ Finset.range (n + M), min (singularValue B k) t) :=
            ENNReal.ofReal_le_ofReal hLHS_real
        _ = ENNReal.ofReal (∑ k ∈ Finset.range (m + M), min (singularValue A k) t) +
              ENNReal.ofReal (∑ k ∈ Finset.range (n + M), min (singularValue B k) t) :=
            ENNReal.ofReal_add hnnA hnnB
        _ = (∑ k ∈ Finset.range (m + M), ENNReal.ofReal (min (singularValue A k) t)) +
              ∑ k ∈ Finset.range (n + M), ENNReal.ofReal (min (singularValue B k) t) := by
            rw [ENNReal.ofReal_sum_of_nonneg fun k _ => le_min (singularValue_nonneg A k) ht,
              ENNReal.ofReal_sum_of_nonneg fun k _ => le_min (singularValue_nonneg B k) ht]
        _ ≤ (∑' k : ℕ, ENNReal.ofReal (min (singularValue A k) t)) +
              ∑' k : ℕ, ENNReal.ofReal (min (singularValue B k) t) :=
            add_le_add (sum_le_tsum _) (sum_le_tsum _)
    rw [ENNReal.tsum_eq_iSup_nat]
    refine iSup_le fun N => ?_
    calc ∑ k ∈ Finset.range N, ENNReal.ofReal (min (singularValue (A + B) k) t)
        ≤ ∑ k ∈ Finset.range (m + n + N), ENNReal.ofReal (min (singularValue (A + B) k) t) :=
          Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.le_add_left N (m + n)))
      _ ≤ (∑' k : ℕ, ENNReal.ofReal (min (singularValue A k) t)) +
            ∑' k : ℕ, ENNReal.ofReal (min (singularValue B k) t) := hpart N

/-! ### Piecewise-Linear Concave Envelope Representation -/

/-- For a concave nondecreasing function `f` on `[0, ∞)` with `f 0 = 0` and strictly increasing
nodes `0 = t 0 < t 1 < ⋯ < t K`, constructs nonnegative weights `c : Fin K → ℝ` such that
`g(x) := ∑ j, c j * min x (t j.succ)` interpolates `f` at every node `t r` and satisfies
`g(x) ≤ f(x)` for all `x ≥ 0`. -/
private lemma exists_min_envelope_of_concaveOn {f : ℝ → ℝ}
    (hconc : ConcaveOn ℝ (Set.Ici 0) f) (hmono : MonotoneOn f (Set.Ici 0)) (hf0 : f 0 = 0)
    {K : ℕ} {t : Fin (K + 1) → ℝ} (ht0 : t 0 = 0) (ht_mono : StrictMono t) :
    ∃ c : Fin K → ℝ,
      (∀ j, 0 ≤ c j) ∧
      (∀ r : Fin (K + 1), ∑ j : Fin K, c j * min (t r) (t j.succ) = f (t r)) ∧
      (∀ x ≥ 0, ∑ j : Fin K, c j * min x (t j.succ) ≤ f x) := by
  have ht_nn : ∀ r : Fin (K + 1), 0 ≤ t r := fun r => by
    rw [← ht0]; exact ht_mono.monotone (Fin.zero_le r)
  let d : Fin K → ℝ := fun j =>
    (f (t j.succ) - f (t j.castSucc)) / (t j.succ - t j.castSucc)
  have hd_nn : ∀ j : Fin K, 0 ≤ d j := fun j => by
    have hlt : t j.castSucc < t j.succ := ht_mono Fin.castSucc_lt_succ
    exact div_nonneg (sub_nonneg.mpr (hmono (ht_nn _) (ht_nn _) hlt.le)) (sub_pos.mpr hlt).le
  have hsec_anti : ∀ {a b c : ℝ}, 0 ≤ a → a < b → b < c →
      (f c - f b) / (c - b) ≤ (f c - f a) / (c - a) ∧
        (f c - f a) / (c - a) ≤ (f b - f a) / (b - a) := by
    intro a b c ha hab hbc
    have hac : 0 < c - a := by linarith
    have hab' : 0 < b - a := by linarith
    have hbc' : 0 < c - b := by linarith
    let lam : ℝ := (b - a) / (c - a)
    have hlam0 : 0 ≤ lam := div_nonneg hab'.le hac.le
    have hlam1 : 0 ≤ 1 - lam := sub_nonneg.mpr ((div_le_one hac).mpr (by linarith))
    have hsum1 : (1 - lam) + lam = 1 := by ring
    have hb_eq : (1 - lam) • a + lam • c = b := by
      simp only [smul_eq_mul, lam]; field_simp [hac.ne']; ring
    have hpt := hconc.2 ha (by linarith : 0 ≤ c) hlam1 hlam0 hsum1
    rw [hb_eq] at hpt
    simp only [smul_eq_mul, lam] at hpt
    have hkey : (c - b) * f a + (b - a) * f c ≤ (c - a) * f b := by
      have hmul := mul_le_mul_of_nonneg_left hpt hac.le
      have hlhs : (c - a) * ((1 - (b - a) / (c - a)) * f a + (b - a) / (c - a) * f c) =
          (c - b) * f a + (b - a) * f c := by field_simp [hac.ne']; ring
      linarith
    constructor
    · rw [div_le_div_iff₀ hbc' hac]; nlinarith
    · rw [div_le_div_iff₀ hac hab']; nlinarith
  have hd_anti : Antitone d := by
    intro i j hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · have h1 : t i.castSucc < t i.succ := ht_mono Fin.castSucc_lt_succ
      have h2 : t j.castSucc < t j.succ := ht_mono Fin.castSucc_lt_succ
      have hmid : t i.succ ≤ t j.castSucc := ht_mono.monotone (Fin.succ_le_castSucc_iff.mpr hlt)
      have hsec1 : (f (t j.castSucc) - f (t i.castSucc)) / (t j.castSucc - t i.castSucc) ≤
          (f (t i.succ) - f (t i.castSucc)) / (t i.succ - t i.castSucc) := by
        rcases eq_or_lt_of_le hmid with heq | hlt'
        · rw [heq]
        · exact (hsec_anti (ht_nn i.castSucc) h1 hlt').2
      have hsec2 : (f (t j.succ) - f (t j.castSucc)) / (t j.succ - t j.castSucc) ≤
          (f (t j.castSucc) - f (t i.castSucc)) / (t j.castSucc - t i.castSucc) := by
        have hlt_ij : t i.castSucc < t j.castSucc := lt_of_lt_of_le h1 hmid
        have h3 := hsec_anti (ht_nn i.castSucc) hlt_ij h2
        exact h3.1.trans h3.2
      exact hsec2.trans hsec1
  let c : Fin K → ℝ := fun j =>
    if h : j.1 + 1 < K then d j - d ⟨j.1 + 1, h⟩ else d j
  have hc_nn : ∀ j : Fin K, 0 ≤ c j := fun j => by
    dsimp only [c]
    split_ifs with h
    · exact sub_nonneg.mpr (hd_anti (show j ≤ ⟨j.1 + 1, h⟩ from Nat.le_succ j.1))
    · exact hd_nn j
  have htail_c : ∀ r : Fin K, ∑ j ∈ Finset.univ.filter (fun j : Fin K => r.1 ≤ j.1), c j = d r := by
    intro r
    have hrec : ∀ m : ℕ, (hm : m < K) →
        ∑ j ∈ Finset.univ.filter (fun j : Fin K => m ≤ j.1), c j = d ⟨m, hm⟩ := by
      intro m
      induction hdiff : K - 1 - m generalizing m with
      | zero =>
        intro hm
        have hm_last : m = K - 1 := by omega
        have hfilt : Finset.univ.filter (fun j : Fin K => m ≤ j.1) = {⟨m, hm⟩} := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
          omega
        rw [hfilt, Finset.sum_singleton]
        dsimp only [c]
        rw [dite_eq_right (by omega)]
      | succ k ih =>
        intro hm
        have hm1 : m + 1 < K := by omega
        have hfilt : Finset.univ.filter (fun j : Fin K => m ≤ j.1) =
            insert ⟨m, hm⟩ (Finset.univ.filter (fun j : Fin K => m + 1 ≤ j.1)) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
          omega
        have hnotmem : (⟨m, hm⟩ : Fin K) ∉ Finset.univ.filter (fun j : Fin K => m + 1 ≤ j.1) := by
          simp
        rw [hfilt, Finset.sum_insert hnotmem, ih (m + 1) (by omega) hm1]
        dsimp only [c]
        rw [dite_eq_left hm1]
        ring
    exact hrec r.1 r.2
  have hstep : ∀ (r : Fin K) {x y : ℝ}, t r.castSucc ≤ x → x ≤ t r.succ →
      t r.castSucc ≤ y → y ≤ t r.succ →
      (∑ j : Fin K, c j * min y (t j.succ)) - (∑ j : Fin K, c j * min x (t j.succ)) =
        d r * (y - x) := by
    intro r x y hxr1 hxr2 hyr1 hyr2
    rw [← Finset.sum_sub_distrib, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun j : Fin K => r.1 ≤ j.1)]
    have hlow : ∑ j ∈ Finset.univ.filter (fun j : Fin K => ¬ r.1 ≤ j.1),
        (c j * min y (t j.succ) - c j * min x (t j.succ)) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hjr : j.1 < r.1 := Nat.lt_of_not_ge (Finset.mem_filter.mp hj).2
      have hle : t j.succ ≤ t r.castSucc := ht_mono.monotone (Fin.succ_le_castSucc_iff.mpr hjr)
      rw [min_eq_right (hle.trans hyr1), min_eq_right (hle.trans hxr1), sub_self]
    have hhigh : ∑ j ∈ Finset.univ.filter (fun j : Fin K => r.1 ≤ j.1),
        (c j * min y (t j.succ) - c j * min x (t j.succ)) = d r * (y - x) := by
      have heq : ∑ j ∈ Finset.univ.filter (fun j : Fin K => r.1 ≤ j.1),
          (c j * min y (t j.succ) - c j * min x (t j.succ)) =
          (∑ j ∈ Finset.univ.filter (fun j : Fin K => r.1 ≤ j.1), c j) * (y - x) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hrj : r.1 ≤ j.1 := (Finset.mem_filter.mp hj).2
        have hle : t r.succ ≤ t j.succ := ht_mono.monotone (Fin.succ_le_succ_iff.mpr hrj)
        rw [min_eq_left (hyr2.trans hle), min_eq_left (hxr2.trans hle)]
        ring
      rw [heq, htail_c r]
    rw [hlow, add_zero, hhigh]
  have hinterp : ∀ r : Fin (K + 1), ∑ j : Fin K, c j * min (t r) (t j.succ) = f (t r) := by
    intro ⟨r, hr⟩
    induction r with
    | zero =>
      have h0 : (⟨0, hr⟩ : Fin (K + 1)) = 0 := rfl
      rw [h0, ht0, hf0]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [min_eq_left (ht_nn j.succ), mul_zero]
    | succ r ih =>
      let r' : Fin K := ⟨r, Nat.lt_of_succ_lt_succ hr⟩
      have h1 := hstep r' le_rfl (ht_mono Fin.castSucc_lt_succ).le
        (ht_mono Fin.castSucc_lt_succ).le le_rfl
      have hcast : t r'.castSucc = t ⟨r, Nat.lt_of_succ_lt hr⟩ := rfl
      have hsucc : t r'.succ = t ⟨r + 1, hr⟩ := rfl
      have hne : t r'.succ - t r'.castSucc ≠ 0 :=
        (sub_pos.mpr (ht_mono Fin.castSucc_lt_succ)).ne'
      have hd_mul : d r' * (t r'.succ - t r'.castSucc) = f (t r'.succ) - f (t r'.castSucc) :=
        div_mul_cancel₀ _ hne
      have hih := ih (Nat.lt_of_succ_lt hr)
      rw [← hcast] at hih
      rw [← hsucc]
      linarith [h1, hd_mul, hih]
  refine ⟨c, hc_nn, hinterp, fun x hx => ?_⟩
  by_cases htop : t (Fin.last K) ≤ x
  · have heq : ∑ j : Fin K, c j * min x (t j.succ) = ∑ j : Fin K, c j * min (t (Fin.last K)) (t j.succ) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      have hle : t j.succ ≤ t (Fin.last K) := ht_mono.monotone (Fin.le_last _)
      rw [min_eq_right (hle.trans htop), min_eq_right hle]
    rw [heq, hinterp (Fin.last K)]
    exact hmono (ht_nn (Fin.last K)) hx htop
  · push Not at htop
    have hex : ∃ r : Fin K, t r.castSucc ≤ x ∧ x ≤ t r.succ := by
      classical
      let S : Finset (Fin (K + 1)) := Finset.univ.filter (fun r => x < t r)
      have hSne : S.Nonempty := ⟨Fin.last K, Finset.mem_filter.mpr ⟨Finset.mem_univ _, htop⟩⟩
      let m := S.min' hSne
      have hm_mem : m ∈ S := Finset.min'_mem S hSne
      have hm_gt : x < t m := (Finset.mem_filter.mp hm_mem).2
      have hm_pos : 0 < m.1 := by
        by_contra h0
        have hm0 : m = 0 := Fin.ext (by change m.1 = 0; omega)
        rw [hm0, ht0] at hm_gt
        linarith
      let r : Fin K := ⟨m.1 - 1, by omega⟩
      have hr_succ : r.succ = m := Fin.ext (by dsimp only [r, Fin.succ]; omega)
      have hr_le : t r.castSucc ≤ x := by
        by_contra hlt
        push Not at hlt
        have hmem' : r.castSucc ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
        have hle' : m ≤ r.castSucc := Finset.min'_le S _ hmem'
        have : m.1 ≤ m.1 - 1 := hle'
        omega
      exact ⟨r, hr_le, hr_succ ▸ hm_gt.le⟩
    obtain ⟨r, hr1, hr2⟩ := hex
    have haff := hstep r le_rfl (ht_mono Fin.castSucc_lt_succ).le hr1 hr2
    rw [hinterp r.castSucc] at haff
    have hlt : t r.castSucc < t r.succ := ht_mono Fin.castSucc_lt_succ
    have hpos : 0 < t r.succ - t r.castSucc := sub_pos.mpr hlt
    let lam : ℝ := (x - t r.castSucc) / (t r.succ - t r.castSucc)
    have hlam0 : 0 ≤ lam := div_nonneg (sub_nonneg.mpr hr1) hpos.le
    have hlam1 : lam ≤ 1 := (div_le_one hpos).mpr (sub_le_sub_right hr2 _)
    have hsum1 : (1 - lam) + lam = 1 := by ring
    have hx_eq : (1 - lam) • t r.castSucc + lam • t r.succ = x := by
      simp only [smul_eq_mul, lam]
      field_simp [hpos.ne']
      ring
    have hconc_pt := hconc.2 (ht_nn r.castSucc) (ht_nn r.succ) (sub_nonneg.mpr hlam1) hlam0 hsum1
    rw [hx_eq] at hconc_pt
    have hg_eq : ∑ j : Fin K, c j * min x (t j.succ) =
        (1 - lam) • f (t r.castSucc) + lam • f (t r.succ) := by
      simp only [smul_eq_mul, lam, d] at haff ⊢
      have hne : t r.succ - t r.castSucc ≠ 0 := hpos.ne'
      have h1 : ∑ j : Fin K, c j * min x (t j.succ) =
          f (t r.castSucc) + (f (t r.succ) - f (t r.castSucc)) / (t r.succ - t r.castSucc) *
            (x - t r.castSucc) := by linarith
      rw [h1]
      field_simp [hne]
      ring
    rw [hg_eq]
    exact hconc_pt

/-! ### Full Concave Rotfel'd Subadditivity & Schatten `p`-Quasi-Triangle (`0 < p ≤ 1`) -/

/-- **General Concave Rotfel'd Subadditivity Theorem (`ℝ≥0∞` form):**
For all compact `A, B : H₁ →L[ℂ] H₂` and every nondecreasing concave `f : [0, ∞) → ℝ` with
`f 0 = 0`, `∑'_k ofReal (f (s_k(A + B))) ≤ ∑'_k ofReal (f (s_k(A))) + ∑'_k ofReal (f (s_k(B)))`. -/
theorem rotfeld_concave_ennreal {A B : H₁ →L[ℂ] H₂}
    (hA : IsCompactOperator A) (hB : IsCompactOperator B) {f : ℝ → ℝ}
    (hconc : ConcaveOn ℝ (Set.Ici 0) f) (hmono : MonotoneOn f (Set.Ici 0)) (hf0 : f 0 = 0) :
    ∑' k : ℕ, ENNReal.ofReal (f (singularValue (A + B) k)) ≤
      (∑' k : ℕ, ENNReal.ofReal (f (singularValue A k))) +
        ∑' k : ℕ, ENNReal.ofReal (f (singularValue B k)) := by
  have hf_nn : ∀ x ≥ 0, 0 ≤ f x := fun x hx => hf0 ▸ hmono (Set.mem_Ici.mpr le_rfl) hx hx
  rw [ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun N => ?_
  classical
  let vals : Finset ℝ := insert 0 ((Finset.range N).image (singularValue (A + B)))
  have h0_mem : (0 : ℝ) ∈ vals := Finset.mem_insert_self 0 _
  have hvals_nn : ∀ x ∈ vals, 0 ≤ x := fun x hx => by
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact le_rfl
    · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx'
      exact singularValue_nonneg (A + B) k
  have hcard_pos : 0 < vals.card := Finset.card_pos.mpr ⟨0, h0_mem⟩
  let K : ℕ := vals.card - 1
  have hK1 : K + 1 = vals.card := Nat.sub_add_cancel hcard_pos
  let e : Fin (K + 1) ≃o vals :=
    (Fin.castOrderIso hK1).trans (vals.orderIsoOfFin rfl)
  let t : Fin (K + 1) → ℝ := fun r => (e r).1
  have ht_mono : StrictMono t := fun a b hab => e.strictMono hab
  have ht0 : t 0 = 0 := by
    apply le_antisymm
    · have h0_le : (0 : Fin (K + 1)) ≤ e.symm ⟨0, h0_mem⟩ := Fin.zero_le _
      have h := ht_mono.monotone h0_le
      simpa [t] using h
    · exact hvals_nn (t 0) (e 0).2
  obtain ⟨c, hc_nn, hinterp, hle_f⟩ := exists_min_envelope_of_concaveOn hconc hmono hf0 ht0 ht_mono
  have ht_nn : ∀ j : Fin K, 0 ≤ t j.succ := fun j => hvals_nn _ (e j.succ).2
  have hLHS_eq : ∑ k ∈ Finset.range N, ENNReal.ofReal (f (singularValue (A + B) k)) =
      ∑ j : Fin K, ENNReal.ofReal (c j) *
        ∑ k ∈ Finset.range N, ENNReal.ofReal (min (singularValue (A + B) k) (t j.succ)) := by
    have hpt : ∀ k ∈ Finset.range N,
        ENNReal.ofReal (f (singularValue (A + B) k)) =
          ∑ j : Fin K, ENNReal.ofReal (c j) *
            ENNReal.ofReal (min (singularValue (A + B) k) (t j.succ)) := fun k hk => by
      have hmem : singularValue (A + B) k ∈ vals :=
        Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨k, hk, rfl⟩)
      let r : Fin (K + 1) := e.symm ⟨singularValue (A + B) k, hmem⟩
      have htr : t r = singularValue (A + B) k := by simp [t, r]
      rw [← htr, ← hinterp r, ENNReal.ofReal_sum_of_nonneg (fun j _ =>
        mul_nonneg (hc_nn j) (le_min (hvals_nn _ (e r).2) (ht_nn j)))]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [ENNReal.ofReal_mul (hc_nn j)]
    rw [Finset.sum_congr rfl hpt, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
  have hRHS_bound : ∀ T : H₁ →L[ℂ] H₂,
      ∑ j : Fin K, ENNReal.ofReal (c j) *
          (∑' k : ℕ, ENNReal.ofReal (min (singularValue T k) (t j.succ))) ≤
        ∑' k : ℕ, ENNReal.ofReal (f (singularValue T k)) := fun T => by
    have h1 : ∑ j : Fin K, ENNReal.ofReal (c j) *
          (∑' k : ℕ, ENNReal.ofReal (min (singularValue T k) (t j.succ))) =
        ∑' k : ℕ, ∑ j : Fin K, ENNReal.ofReal (c j) *
          ENNReal.ofReal (min (singularValue T k) (t j.succ)) := by
      simp_rw [← ENNReal.tsum_mul_left]
      exact (Summable.tsum_finsetSum (s := Finset.univ) fun _ _ => CompleteLattice.summable).symm
    rw [h1]
    refine Summable.tsum_le_tsum (fun k => ?_) CompleteLattice.summable CompleteLattice.summable
    have hsum_eq : ∑ j : Fin K, ENNReal.ofReal (c j) *
          ENNReal.ofReal (min (singularValue T k) (t j.succ)) =
        ENNReal.ofReal (∑ j : Fin K, c j * min (singularValue T k) (t j.succ)) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun j _ =>
        mul_nonneg (hc_nn j) (le_min (singularValue_nonneg T k) (ht_nn j))]
      refine Finset.sum_congr rfl fun j _ => (ENNReal.ofReal_mul (hc_nn j)).symm
    rw [hsum_eq]
    exact ENNReal.ofReal_le_ofReal (hle_f (singularValue T k) (singularValue_nonneg T k))
  calc ∑ k ∈ Finset.range N, ENNReal.ofReal (f (singularValue (A + B) k))
      = ∑ j : Fin K, ENNReal.ofReal (c j) *
          ∑ k ∈ Finset.range N, ENNReal.ofReal (min (singularValue (A + B) k) (t j.succ)) := hLHS_eq
    _ ≤ ∑ j : Fin K, ENNReal.ofReal (c j) *
          ∑' k : ℕ, ENNReal.ofReal (min (singularValue (A + B) k) (t j.succ)) :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (sum_le_tsum _) zero_le
    _ ≤ ∑ j : Fin K, ENNReal.ofReal (c j) *
          ((∑' k : ℕ, ENNReal.ofReal (min (singularValue A k) (t j.succ))) +
            ∑' k : ℕ, ENNReal.ofReal (min (singularValue B k) (t j.succ))) :=
        Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (ennreal_tsum_min_singularValue_add_le hA hB (ht_nn j)) zero_le
    _ = (∑ j : Fin K, ENNReal.ofReal (c j) *
            ∑' k : ℕ, ENNReal.ofReal (min (singularValue A k) (t j.succ))) +
          ∑ j : Fin K, ENNReal.ofReal (c j) *
            ∑' k : ℕ, ENNReal.ofReal (min (singularValue B k) (t j.succ)) := by
        simp_rw [mul_add, Finset.sum_add_distrib]
    _ ≤ (∑' k : ℕ, ENNReal.ofReal (f (singularValue A k))) +
          ∑' k : ℕ, ENNReal.ofReal (f (singularValue B k)) :=
        add_le_add (hRHS_bound A) (hRHS_bound B)

/-- **General Concave Rotfel'd Subadditivity Theorem (`ℝ` summable form):**
If `∑'_k f(s_k(A)) < ∞` and `∑'_k f(s_k(B)) < ∞`, then `∑'_k f(s_k(A + B)) < ∞` and
`∑'_k f(s_k(A + B)) ≤ ∑'_k f(s_k(A)) + ∑'_k f(s_k(B))`. -/
theorem rotfeld_concave_tsum {A B : H₁ →L[ℂ] H₂}
    (hA : IsCompactOperator A) (hB : IsCompactOperator B) {f : ℝ → ℝ}
    (hconc : ConcaveOn ℝ (Set.Ici 0) f) (hmono : MonotoneOn f (Set.Ici 0)) (hf0 : f 0 = 0)
    (hsumA : Summable (fun k : ℕ => f (singularValue A k)))
    (hsumB : Summable (fun k : ℕ => f (singularValue B k))) :
    Summable (fun k : ℕ => f (singularValue (A + B) k)) ∧
      ∑' k : ℕ, f (singularValue (A + B) k) ≤
        (∑' k : ℕ, f (singularValue A k)) + ∑' k : ℕ, f (singularValue B k) := by
  have hf_nn : ∀ x ≥ 0, 0 ≤ f x := fun x hx => hf0 ▸ hmono (Set.mem_Ici.mpr le_rfl) hx hx
  have henn := rotfeld_concave_ennreal hA hB hconc hmono hf0
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => hf_nn _ (singularValue_nonneg A k)) hsumA,
    ← ENNReal.ofReal_tsum_of_nonneg (fun k => hf_nn _ (singularValue_nonneg B k)) hsumB,
    ← ENNReal.ofReal_add (tsum_nonneg fun k => hf_nn _ (singularValue_nonneg A k))
      (tsum_nonneg fun k => hf_nn _ (singularValue_nonneg B k))] at henn
  have hfin : ∑' k : ℕ, ENNReal.ofReal (f (singularValue (A + B) k)) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top henn
  have hsumAB : Summable (fun k : ℕ => f (singularValue (A + B) k)) := by
    refine summable_of_sum_le
      (c := (∑' k : ℕ, f (singularValue A k)) + ∑' k : ℕ, f (singularValue B k))
      (fun k => hf_nn _ (singularValue_nonneg (A + B) k)) fun s => ?_
    have h1 : ENNReal.ofReal (∑ k ∈ s, f (singularValue (A + B) k)) ≤
        ENNReal.ofReal ((∑' k : ℕ, f (singularValue A k)) + ∑' k : ℕ, f (singularValue B k)) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun k _ => hf_nn _ (singularValue_nonneg (A + B) k)]
      exact (sum_le_tsum s).trans henn
    exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg
      (tsum_nonneg fun k => hf_nn _ (singularValue_nonneg A k))
      (tsum_nonneg fun k => hf_nn _ (singularValue_nonneg B k)))).mp h1
  refine ⟨hsumAB, ?_⟩
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => hf_nn _ (singularValue_nonneg (A + B) k)) hsumAB] at henn
  exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg
    (tsum_nonneg fun k => hf_nn _ (singularValue_nonneg A k))
    (tsum_nonneg fun k => hf_nn _ (singularValue_nonneg B k)))).mp henn

/-- **Rotfel'd `p`-Quasi-Triangle Inequality (`0 < p ≤ 1`):**
For `A, B ∈ S_p` with `0 < p ≤ 1`, `A + B ∈ S_p` and
`∑'_k s_k(A + B)^p ≤ ∑'_k s_k(A)^p + ∑'_k s_k(B)^p`. -/
theorem rotfeld_rpow_tsum {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    {A B : H₁ →L[ℂ] H₂} (hA : IsSchatten p A) (hB : IsSchatten p B) :
    IsSchatten p (A + B) ∧
      ∑' k : ℕ, singularValue (A + B) k ^ p ≤
        (∑' k : ℕ, singularValue A k ^ p) + ∑' k : ℕ, singularValue B k ^ p := by
  have hconc : ConcaveOn ℝ (Set.Ici 0) (fun x : ℝ => x ^ p) :=
    Real.concaveOn_rpow hp0.le hp1
  have hmono : MonotoneOn (fun x : ℝ => x ^ p) (Set.Ici 0) :=
    fun x hx y _ hxy => Real.rpow_le_rpow hx hxy hp0.le
  have hf0 : (0 : ℝ) ^ p = 0 := Real.zero_rpow hp0.ne'
  obtain ⟨hsumAB, hle⟩ := rotfeld_concave_tsum hA.1 hB.1 hconc hmono hf0 hA.2 hB.2
  exact ⟨⟨hA.1.add hB.1, hsumAB⟩, hle⟩

theorem IsSchatten.add_of_le_one {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    {A B : H₁ →L[ℂ] H₂} (hA : IsSchatten p A) (hB : IsSchatten p B) :
    IsSchatten p (A + B) :=
  (rotfeld_rpow_tsum hp0 hp1 hA hB).1

theorem schattenNorm_rpow_add_le_of_le_one {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    {A B : H₁ →L[ℂ] H₂} (hA : IsSchatten p A) (hB : IsSchatten p B) :
    schattenNorm p (A + B) ^ p ≤ schattenNorm p A ^ p + schattenNorm p B ^ p := by
  rw [schattenNorm_rpow hp0, schattenNorm_rpow hp0, schattenNorm_rpow hp0]
  exact (rotfeld_rpow_tsum hp0 hp1 hA hB).2

/-- **Trace-Form Rotfel'd Inequality on Positive Powers `|·|^p` (`0 < p ≤ 1`):**
For `A, B ∈ S_p` (`0 < p ≤ 1`), `Re Tr(|A + B|^p) ≤ Re Tr(|A|^p) + Re Tr(|B|^p)`. -/
theorem opTrace_absPowerOp_add_le {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    {A B : H₁ →L[ℂ] H₂} (hA : IsSchatten p A) (hB : IsSchatten p B) :
    (opTrace (absPowerOp (A + B) p)).re ≤
      (opTrace (absPowerOp A p)).re + (opTrace (absPowerOp B p)).re := by
  have htrace_eq : ∀ {T : H₁ →L[ℂ] H₂}, IsSchatten p T →
      (opTrace (absPowerOp T p)).re = ∑' k : ℕ, singularValue T k ^ p := fun {T} hT => by
    have htc : IsTraceClass (absPowerOp T p) := by
      refine ⟨isCompactOperator_absPowerOp hT.1 hp0, ?_⟩
      simpa only [Real.rpow_one, singularValue_absPowerOp hT.1 hp0] using hT.2
    rw [opTrace_of_isPositive (absPowerOp_isPositive hT.1 hp0) htc, Complex.ofReal_re,
      traceNorm_eq_tsum_singularValue]
    exact tsum_congr fun k => singularValue_absPowerOp hT.1 hp0 k
  have hAB := hA.add_of_le_one hp0 hp1 hB
  rw [htrace_eq hAB, htrace_eq hA, htrace_eq hB]
  exact (rotfeld_rpow_tsum hp0 hp1 hA hB).2

/-- **Logarithmic Rotfel'd Subadditivity (for Carleman determinants):**
`∑'_k log (1 + s_k(A + B)) ≤ ∑'_k log (1 + s_k(A)) + ∑'_k log (1 + s_k(B))` for `A, B ∈ S_1`. -/
theorem rotfeld_log_one_add {A B : H₁ →L[ℂ] H₂}
    (hA : IsTraceClass A) (hB : IsTraceClass B) :
    Summable (fun k : ℕ => Real.log (1 + singularValue (A + B) k)) ∧
      ∑' k : ℕ, Real.log (1 + singularValue (A + B) k) ≤
        (∑' k : ℕ, Real.log (1 + singularValue A k)) +
          ∑' k : ℕ, Real.log (1 + singularValue B k) := by
  have hconc : ConcaveOn ℝ (Set.Ici 0) (fun x : ℝ => Real.log (1 + x)) := by
    refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab => ?_⟩
    have hx' : (0 : ℝ) < 1 + x := by linarith [Set.mem_Ici.mp hx]
    have hy' : (0 : ℝ) < 1 + y := by linarith [Set.mem_Ici.mp hy]
    have hlog : a • Real.log (1 + x) + b • Real.log (1 + y) ≤
        Real.log (a • (1 + x) + b • (1 + y)) :=
      strictConcaveOn_log_Ioi.concaveOn.2 (Set.mem_Ioi.mpr hx') (Set.mem_Ioi.mpr hy') ha hb hab
    have hcomb : a • (1 + x) + b • (1 + y) = 1 + (a • x + b • y) := by
      simp only [smul_eq_mul]; nlinarith
    rw [hcomb] at hlog
    exact hlog
  have hmono : MonotoneOn (fun x : ℝ => Real.log (1 + x)) (Set.Ici 0) :=
    fun x hx _ _ hxy => Real.log_le_log (by linarith [Set.mem_Ici.mp hx]) (by linarith)
  have hf0 : Real.log (1 + 0) = 0 := by simp
  have hsum_log : ∀ {T : H₁ →L[ℂ] H₂}, IsTraceClass T →
      Summable (fun k : ℕ => Real.log (1 + singularValue T k)) := fun {T} hT => by
    refine Summable.of_nonneg_of_le (fun k => Real.log_nonneg (by linarith [singularValue_nonneg T k]))
      (fun k => ?_) (by simpa only [Real.rpow_one] using hT.2 : Summable (singularValue T))
    have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + singularValue T k by
      linarith [singularValue_nonneg T k])
    linarith
  exact rotfeld_concave_tsum hA.1 hB.1 hconc hmono hf0 (hsum_log hA) (hsum_log hB)

end RotfeldCore

/-! ### Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: on `ℂ`, Rotfel'd `p = 1/2` quasi-triangle inequality holds on `id + id`. -/
example :
    schattenNorm (1 / 2) (ContinuousLinearMap.id ℂ ℂ + ContinuousLinearMap.id ℂ ℂ) ^ (1 / 2 : ℝ) ≤
      schattenNorm (1 / 2) (ContinuousLinearMap.id ℂ ℂ) ^ (1 / 2 : ℝ) +
        schattenNorm (1 / 2) (ContinuousLinearMap.id ℂ ℂ) ^ (1 / 2 : ℝ) := by
  have hrank : HasRankLe (ContinuousLinearMap.id ℂ ℂ) 1 :=
    ⟨inferInstance, (Submodule.finrank_le _).trans (by simp)⟩
  have hS : IsSchatten (1 / 2) (ContinuousLinearMap.id ℂ ℂ) := hrank.isSchatten (by norm_num)
  exact schattenNorm_rpow_add_le_of_le_one (by norm_num) (by norm_num) hS hS

end Foundations.LibOp

