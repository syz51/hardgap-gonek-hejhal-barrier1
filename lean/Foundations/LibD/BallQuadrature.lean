/-
Copyright (c) 2026 hardgap-gonek-hejhal-barrier1 contributors.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import Foundations.LibD.BallTrig
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Verified In-Kernel 1D / 2D / 3D / 4D Adaptive Interval Quadrature & Tail Certifier (`Lib-D` M2)

Pure `ℤ`/`ℕ`-indexed 128-bit `QL.Interval.Ball` quadrature engine built atop `BallTrig.lean` and
Mathlib's `intervalIntegral` (zero `Rat.div`/`Nat.gcd` in kernel reduction, zero `native_decide`,
zero FLINT, zero `sorry`):
1. **Exact Fraction/Interval Ball Primitives:** `ballOfFrac`, `ballOfIccFrac`, `ballLeFrac`,
   `ballGeFrac` (instantaneous kernel reduction).
2. **1D Interval Riemann & Dyadic Adaptive Enclosure:** `intervalIntegral_mem_ball_of_bound`,
   `ballQuad1D_riemann` (via `Ball.iter`), `ballQuad1D_adaptive`.
3. **2D / 3D / 4D Hyperrectangle Quadrature:** `ballQuad2D_riemann`, `ballQuad3D_riemann`,
   `ballQuad4D_riemann` proved sound against iterated `intervalIntegral` on `∏ [aᵢ/dᵢ, bᵢ/dᵢ]`.
4. **Tail & Lower-Sum Certifiers:** `parseval_tail_upper_bound` and `riemann_lower_sum_le_integral`
   (high-order Peano Simpson / midpoint / trapezoid rules and `cosMoment` / `ballCosMoment` live in
   `BallQuadratureHighOrder.lean`).
-/

set_option autoImplicit false

namespace Foundations.LibD

open QL.Interval Finset MeasureTheory

/-! ## Section 1: Pure `ℤ`/`ℕ` Fraction & Interval-Ball Primitives -/

section FracPrimitives

/-- Pure `ℤ`/`ℕ` 128-bit `Ball` enclosure of `(num : ℝ) / (den : ℝ)` (no `Rat.div`). -/
def ballOfFrac (num : ℤ) (den : ℕ) : Ball :=
  Ball.quot (num.mul (.ofNat U)) den 0 1

theorem mem_ballOfFrac (num : ℤ) (den : ℕ) :
    ((num : ℝ) / (den : ℝ)) ∈ ballOfFrac num den := by
  refine Ball.mem_quot ?_
  have hcast : ((num.mul (.ofNat U) : ℤ) : ℝ) = (num : ℝ) * (U : ℝ) := by
    change (((num * (U : ℤ) : ℤ) : ℝ)) = _; push_cast; ring
  rw [hcast, div_mul_eq_mul_div, sub_self, abs_zero]
  simp

/-- Pure `ℤ`/`ℕ` upper-bound check `b ≤ num / den` (`0 < den`). -/
def ballLeFrac (b : Ball) (num : ℤ) (den : ℕ) : Bool :=
  match b with
  | .top => false
  | .mk m r => decide (((m.add (.ofNat r)).mul (.ofNat den)) ≤ num.mul (.ofNat U))

/-- Pure `ℤ`/`ℕ` lower-bound check `num / den ≤ b` (`0 < den`). -/
def ballGeFrac (b : Ball) (num : ℤ) (den : ℕ) : Bool :=
  match b with
  | .top => false
  | .mk m r => decide (num.mul (.ofNat U) ≤ ((m.sub (.ofNat r)).mul (.ofNat den)))

theorem le_frac_of_ballLeFrac {x : ℝ} {b : Ball} {num : ℤ} {den : ℕ} (hden : 0 < den)
    (hx : x ∈ b) (h : ballLeFrac b num den = true) : x ≤ (num : ℝ) / (den : ℝ) := by
  cases b with
  | top => cases h
  | mk m r =>
    simp only [ballLeFrac, decide_eq_true_eq] at h
    have hreal : (((m.add (.ofNat r)).mul (.ofNat den) : ℤ) : ℝ) ≤
        ((num.mul (.ofNat U) : ℤ) : ℝ) := by exact_mod_cast h
    have h1 : (((m.add (.ofNat r)).mul (.ofNat den) : ℤ) : ℝ) = ((m : ℝ) + (r : ℝ)) * (den : ℝ) := by
      change ((((m + (r : ℤ)) * (den : ℤ) : ℤ) : ℝ)) = _; push_cast; ring
    have h2 : ((num.mul (.ofNat U) : ℤ) : ℝ) = (num : ℝ) * (U : ℝ) := by
      change (((num * (U : ℤ) : ℤ) : ℝ)) = _; push_cast; ring
    rw [h1, h2] at hreal
    have hxU : x * (U : ℝ) ≤ (m : ℝ) + (r : ℝ) := by linarith [(abs_le.mp (Ball.mem_mk.mp hx)).2]
    have hdenR : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden
    have hU := U_pos
    rw [le_div_iff₀ hdenR]; nlinarith

theorem frac_le_of_ballGeFrac {x : ℝ} {b : Ball} {num : ℤ} {den : ℕ} (hden : 0 < den)
    (hx : x ∈ b) (h : ballGeFrac b num den = true) : (num : ℝ) / (den : ℝ) ≤ x := by
  have hle : ballLeFrac b.neg (-num) den = true := by
    cases b with
    | top => cases h
    | mk m r =>
      simp only [ballGeFrac, ballLeFrac, Ball.neg, Ball.on, Ball.force_eq, decide_eq_true_eq] at h ⊢
      change (-m + (r : ℤ)) * (den : ℤ) ≤ -num * (U : ℤ)
      have h' : num * (U : ℤ) ≤ (m - (r : ℤ)) * (den : ℤ) := h
      linarith
  have h1 := le_frac_of_ballLeFrac hden (Ball.mem_neg hx) hle
  push_cast at h1; rw [neg_div] at h1; linarith

/-- Pure `ℤ`/`ℕ` 128-bit `Ball` enclosing `[a / d, b / d]` (`a ≤ b`, `0 < d`). -/
def ballOfIccFrac (a b : ℤ) (d : ℕ) : Ball :=
  let mid := Ball.quot ((a.add b).mul (.ofNat U)) (d.mul 2) 0 1
  let rad := (((b.sub a).natAbs.mul U).div (d.mul 2)).add 1
  mid.widen rad

theorem mem_ballOfIccFrac {a b : ℤ} {d : ℕ} {t : ℝ} (hd : 0 < d)
    (ht : t ∈ Set.Icc ((a : ℝ) / (d : ℝ)) ((b : ℝ) / (d : ℝ))) :
    t ∈ ballOfIccFrac a b d := by
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hab : (a : ℝ) ≤ (b : ℝ) := (div_le_div_iff_of_pos_right hdR).mp (ht.1.trans ht.2)
  have hmid : (((a.add b : ℤ) : ℝ) / ((d.mul 2 : ℕ) : ℝ)) ∈
      Ball.quot ((a.add b).mul (.ofNat U)) (d.mul 2) 0 1 := mem_ballOfFrac (a.add b) (d.mul 2)
  refine Ball.mem_widen hmid ?_
  have hmid_eq : (((a.add b : ℤ) : ℝ) / ((d.mul 2 : ℕ) : ℝ)) =
      ((a : ℝ) / (d : ℝ) + (b : ℝ) / (d : ℝ)) / 2 := by
    change (((a + b : ℤ) : ℝ) / ((d * 2 : ℕ) : ℝ)) = _; push_cast; ring
  have hdist : |t - (((a.add b : ℤ) : ℝ) / ((d.mul 2 : ℕ) : ℝ))| ≤
      ((b : ℝ) - (a : ℝ)) / (2 * (d : ℝ)) := by
    rw [hmid_eq, abs_le]
    have hrew : ((b : ℝ) - (a : ℝ)) / (2 * (d : ℝ)) = ((b : ℝ) / (d : ℝ) - (a : ℝ) / (d : ℝ)) / 2 := by ring
    rw [hrew]; constructor <;> linarith [ht.1, ht.2]
  have hnatAbs : ((b.sub a).natAbs : ℝ) = (b : ℝ) - (a : ℝ) := by
    change (((b - a).natAbs : ℕ) : ℝ) = _
    rw [Nat.cast_natAbs, Int.cast_abs]; push_cast; exact abs_of_nonneg (by linarith)
  have hdiv : (((b.sub a).natAbs * U : ℕ) : ℝ) / ((d * 2 : ℕ) : ℝ) ≤
      ((((b.sub a).natAbs * U) / (d * 2) : ℕ) : ℝ) + 1 :=
    (Nat.cast_div_bounds ((b.sub a).natAbs * U) (d * 2)).2.le
  have hcast_rad : (((((b.sub a).natAbs.mul U).div (d.mul 2)).add 1 : ℕ) : ℝ) =
      ((((b.sub a).natAbs * U) / (d * 2) : ℕ) : ℝ) + 1 := by
    change (((((b.sub a).natAbs * U) / (d * 2) + 1 : ℕ) : ℝ)) = _; push_cast; rfl
  have hU := U_pos
  calc |t - (((a.add b : ℤ) : ℝ) / ((d.mul 2 : ℕ) : ℝ))| * (U : ℝ)
      ≤ (((b : ℝ) - (a : ℝ)) / (2 * (d : ℝ))) * (U : ℝ) := mul_le_mul_of_nonneg_right hdist hU.le
    _ = (((b.sub a).natAbs * U : ℕ) : ℝ) / ((d * 2 : ℕ) : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_mul, hnatAbs]; push_cast; ring
    _ ≤ (((((b.sub a).natAbs.mul U).div (d.mul 2)).add 1 : ℕ) : ℝ) := by rw [hcast_rad]; exact hdiv

end FracPrimitives

/-! ## Section 2: 1D Interval Riemann & Dyadic Adaptive Quadrature -/

section Quad1DRiemann

/-- **Fundamental 1D Panel Enclosure:** If `f` is integrable on `[a, b]` (`a ≤ b`) and `f t ∈ B`
for all `t ∈ [a, b]`, then `∫ t in a..b, f t ∈ B_len.mul B` whenever `b - a ∈ B_len`. -/
theorem intervalIntegral_mem_ball_of_bound {f : ℝ → ℝ} {a b : ℝ} {B_len B : Ball}
    (hab : a ≤ b) (hlen : b - a ∈ B_len)
    (hint : IntervalIntegrable f volume a b) (hf : ∀ t ∈ Set.Icc a b, f t ∈ B) :
    (∫ t in a..b, f t) ∈ B_len.mul B := by
  cases B with
  | top => cases B_len <;> trivial
  | mk m r =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · have h0 : (0 : ℝ) ∈ B_len := by simpa using hlen
      have hmid : ((m : ℝ) / (U : ℝ)) ∈ Ball.mk m r := by
        rw [Ball.mem_mk, div_mul_cancel₀ _ U_pos.ne', sub_self, abs_zero]; exact Nat.cast_nonneg r
      simpa using Ball.mem_mul h0 hmid
    · have hba : 0 < b - a := sub_pos.mpr hlt
      have hU := U_pos
      have hlo : ∀ t ∈ Set.Icc a b, ((m : ℝ) - (r : ℝ)) / (U : ℝ) ≤ f t := fun t ht => by
        rw [div_le_iff₀ hU]; linarith [(abs_le.mp (Ball.mem_mk.mp (hf t ht))).1]
      have hhi : ∀ t ∈ Set.Icc a b, f t ≤ ((m : ℝ) + (r : ℝ)) / (U : ℝ) := fun t ht => by
        rw [le_div_iff₀ hU]; linarith [(abs_le.mp (Ball.mem_mk.mp (hf t ht))).2]
      have hint_lo := intervalIntegral.integral_mono_on hab intervalIntegrable_const hint hlo
      have hint_hi := intervalIntegral.integral_mono_on hab hint intervalIntegrable_const hhi
      simp only [intervalIntegral.integral_const, smul_eq_mul] at hint_lo hint_hi
      set avg : ℝ := (∫ t in a..b, f t) / (b - a)
      have havg_mem : avg ∈ Ball.mk m r := by
        rw [Ball.mem_mk, abs_le]
        have h1 : ((m : ℝ) - (r : ℝ)) / (U : ℝ) ≤ avg := (le_div_iff₀ hba).mpr (by linarith)
        have h2 : avg ≤ ((m : ℝ) + (r : ℝ)) / (U : ℝ) := (div_le_iff₀ hba).mpr (by linarith)
        exact ⟨by linarith [(div_le_iff₀ hU).mp h1], by linarith [(le_div_iff₀ hU).mp h2]⟩
      refine Ball.mem_congr (Ball.mem_mul hlen havg_mem) ?_
      simp [avg, mul_div_cancel₀ _ hba.ne']

/-- Uniform `n`-panel 1D interval Riemann enclosure on `[a / d, b / d]` via `Ball.iter`. -/
def ballQuad1D_riemann (F_B : Ball → Ball) (a b : ℤ) (d n : ℕ) : Ball :=
  match n with
  | 0 => Ball.top
  | n' + 1 =>
    let n1 : ℕ := n' + 1
    let dn : ℕ := d.mul n1
    let step : ℤ := b.sub a
    let sumB : Ball := Ball.iter n1 (fun k acc =>
      let x₀ : ℤ := (a.mul (Int.ofNat n1)).add ((Int.ofNat k).mul step)
      acc.add (F_B (ballOfIccFrac x₀ (x₀.add step) dn))) Ball.zero
    (ballOfFrac step dn).mul sumB

/-- **Soundness of `ballQuad1D_riemann`:** Uniform `n`-panel Riemann enclosure for
`∫ t in (a / d)..(b / d), f t`. -/
theorem mem_ballQuad1D_riemann {f : ℝ → ℝ} {F_B : Ball → Ball} {a b : ℤ} {d n : ℕ}
    (hab : a ≤ b) (hd : 0 < d) (hn : 0 < n)
    (hsound : ∀ {x : ℝ} {B : Ball}, x ∈ B → f x ∈ F_B B)
    (hint : IntervalIntegrable f volume ((a : ℝ) / (d : ℝ)) ((b : ℝ) / (d : ℝ))) :
    (∫ t in ((a : ℝ) / (d : ℝ))..((b : ℝ) / (d : ℝ)), f t) ∈ ballQuad1D_riemann F_B a b d n := by
  cases n with
  | zero => exact absurd hn (Nat.lt_irrefl 0)
  | succ n' =>
    simp only [ballQuad1D_riemann]
    set n1 : ℕ := n' + 1
    set dn : ℕ := d.mul n1
    set step : ℤ := b.sub a
    have hdn : 0 < dn := Nat.mul_pos hd (Nat.succ_pos n')
    have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    have hnR : (0 : ℝ) < (n1 : ℝ) := by exact_mod_cast Nat.succ_pos n'
    have hstepR : (step : ℝ) = (b : ℝ) - (a : ℝ) := by change ((b - a : ℤ) : ℝ) = _; push_cast; ring
    have hdn_eq : (dn : ℝ) = (d : ℝ) * (n1 : ℝ) := by change ((d * n1 : ℕ) : ℝ) = _; push_cast; ring
    let pt : ℕ → ℝ := fun k => (((a.mul (Int.ofNat n1)).add ((Int.ofNat k).mul step) : ℤ) : ℝ) / (dn : ℝ)
    have hpt_eq : ∀ k : ℕ, pt k = (a : ℝ) / (d : ℝ) + (k : ℝ) * ((step : ℝ) / (dn : ℝ)) := by
      intro k
      have hnum : (((a.mul (Int.ofNat n1)).add ((Int.ofNat k).mul step) : ℤ) : ℝ) =
          (a : ℝ) * (n1 : ℝ) + (k : ℝ) * (step : ℝ) := by
        change (((a * (n1 : ℤ) + (k : ℤ) * step : ℤ) : ℝ)) = _; push_cast; ring
      simp only [pt, hnum, hdn_eq]; field_simp [hdR.ne', hnR.ne']
    have hpt0 : pt 0 = (a : ℝ) / (d : ℝ) := by simp [hpt_eq]
    have hptn : pt n1 = (b : ℝ) / (d : ℝ) := by
      rw [hpt_eq, hstepR, hdn_eq]; field_simp [hdR.ne', hnR.ne']; ring
    have hpt_bounds : ∀ k ≤ n1, (a : ℝ) / (d : ℝ) ≤ pt k ∧ pt k ≤ (b : ℝ) / (d : ℝ) := by
      intro k hk
      have hkn : (k : ℝ) ≤ (n1 : ℝ) := by exact_mod_cast hk
      have hba : (0 : ℝ) ≤ (b : ℝ) - (a : ℝ) :=
        sub_nonneg.mpr (by exact_mod_cast hab)
      rw [hpt_eq, hstepR, hdn_eq]
      refine ⟨by linarith [show 0 ≤ (k : ℝ) * (((b : ℝ) - (a : ℝ)) / ((d : ℝ) * (n1 : ℝ))) by positivity], ?_⟩
      have h1 : (k : ℝ) * (((b : ℝ) - (a : ℝ)) / ((d : ℝ) * (n1 : ℝ))) ≤ ((b : ℝ) - (a : ℝ)) / (d : ℝ) := by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        have hkn' : (k : ℝ) * (n1 : ℝ)⁻¹ ≤ 1 := by rw [← div_eq_mul_inv, div_le_one hnR]; exact hkn
        have hbd : (0 : ℝ) ≤ ((b : ℝ) - (a : ℝ)) * (d : ℝ)⁻¹ := by positivity
        calc (k : ℝ) * (((b : ℝ) - (a : ℝ)) * ((d : ℝ) * (n1 : ℝ))⁻¹)
            = ((k : ℝ) * (n1 : ℝ)⁻¹) * (((b : ℝ) - (a : ℝ)) * (d : ℝ)⁻¹) := by rw [mul_inv]; ring
          _ ≤ 1 * (((b : ℝ) - (a : ℝ)) * (d : ℝ)⁻¹) := mul_le_mul_of_nonneg_right hkn' hbd
          _ = ((b : ℝ) - (a : ℝ)) * (d : ℝ)⁻¹ := one_mul _
      have hsum : (a : ℝ) / (d : ℝ) + ((b : ℝ) - (a : ℝ)) / (d : ℝ) = (b : ℝ) / (d : ℝ) := by ring
      linarith
    have hpt_succ : ∀ k : ℕ,
        ((((a.mul (Int.ofNat n1)).add ((Int.ofNat k).mul step)).add step : ℤ) : ℝ) / (dn : ℝ) = pt (k + 1) := by
      intro k
      have hnum : ((((a.mul (Int.ofNat n1)).add ((Int.ofNat k).mul step)).add step : ℤ) : ℝ) =
          (((a.mul (Int.ofNat n1)).add ((Int.ofNat (k + 1)).mul step) : ℤ) : ℝ) := by
        change (((a * (n1 : ℤ) + (k : ℤ) * step + step : ℤ) : ℝ)) =
          (((a * (n1 : ℤ) + ((k + 1 : ℕ) : ℤ) * step : ℤ) : ℝ)); push_cast; ring
      simp only [pt, hnum]
    rcases eq_or_lt_of_le hab with rfl | hab_lt
    · have hstep0 : (step : ℝ) = 0 := by rw [hstepR, sub_self]
      have hiter : ((n1 : ℝ) * f ((a : ℝ) / (d : ℝ))) ∈ Ball.iter n1 (fun k acc =>
          acc.add (F_B (ballOfIccFrac ((a.mul (Int.ofNat n1)).add ((Int.ofNat k).mul step))
            (((a.mul (Int.ofNat n1)).add ((Int.ofNat k).mul step)).add step) dn))) Ball.zero := by
        have hmem := Ball.mem_iter (n := n1)
          (s := fun j => ((n1 - j : ℕ) : ℝ) * f ((a : ℝ) / (d : ℝ)))
          (fun j hj B hB => by
            have hfa : f ((a : ℝ) / (d : ℝ)) ∈ F_B (ballOfIccFrac
                ((a.mul (Int.ofNat n1)).add ((Int.ofNat j).mul step))
                (((a.mul (Int.ofNat n1)).add ((Int.ofNat j).mul step)).add step) dn) := by
              refine hsound (mem_ballOfIccFrac hdn ?_)
              have h1 : pt j = (a : ℝ) / (d : ℝ) := by rw [hpt_eq, hstep0, zero_div, mul_zero, add_zero]
              have h2 : pt (j + 1) = (a : ℝ) / (d : ℝ) := by rw [hpt_eq, hstep0, zero_div, mul_zero, add_zero]
              rw [hpt_succ]; exact ⟨by rw [← h1], by rw [← h2]⟩
            refine Ball.mem_congr (Ball.mem_add hB hfa) ?_
            have hsub : n1 - j = (n1 - (j + 1)) + 1 := by omega
            rw [hsub]; push_cast; ring)
          (by simpa using Ball.mem_zero)
        simpa using hmem
      refine Ball.mem_congr (Ball.mem_mul (mem_ballOfFrac step dn) hiter) ?_
      rw [hstep0, zero_div, zero_mul, intervalIntegral.integral_same]
    · have hstep_pos : (0 : ℝ) < (step : ℝ) / (dn : ℝ) := by
        rw [hstepR]
        have hlt : (a : ℝ) < (b : ℝ) := by exact_mod_cast hab_lt
        have hdnR : (0 : ℝ) < (dn : ℝ) := by exact_mod_cast hdn
        exact div_pos (sub_pos.mpr hlt) hdnR
      have hiter : ((∫ t in ((a : ℝ) / (d : ℝ))..((b : ℝ) / (d : ℝ)), f t) / ((step : ℝ) / (dn : ℝ))) ∈
          Ball.iter n1 (fun k acc =>
            acc.add (F_B (ballOfIccFrac ((a.mul (Int.ofNat n1)).add ((Int.ofNat k).mul step))
              (((a.mul (Int.ofNat n1)).add ((Int.ofNat k).mul step)).add step) dn))) Ball.zero := by
        have hmem := Ball.mem_iter (n := n1)
          (s := fun j => (∫ t in (pt j)..((b : ℝ) / (d : ℝ)), f t) / ((step : ℝ) / (dn : ℝ)))
          (fun j hj B hB => by
            have hdiff : pt (j + 1) - pt j = (step : ℝ) / (dn : ℝ) := by
              rw [hpt_eq, hpt_eq]; push_cast; ring
            have hle : pt j ≤ pt (j + 1) := by linarith
            have hI1 := hint.mono_set (Set.uIcc_subset_uIcc
              (Set.mem_uIcc_of_le (hpt_bounds j hj.le).1 (hpt_bounds j hj.le).2)
              (Set.mem_uIcc_of_le (hpt_bounds (j + 1) hj).1 (hpt_bounds (j + 1) hj).2))
            have hI2 := hint.mono_set (Set.uIcc_subset_uIcc
              (Set.mem_uIcc_of_le (hpt_bounds (j + 1) hj).1 (hpt_bounds (j + 1) hj).2)
              Set.right_mem_uIcc)
            have havg : (∫ t in (pt j)..(pt (j + 1)), f t) / ((step : ℝ) / (dn : ℝ)) ∈
                F_B (ballOfIccFrac ((a.mul (Int.ofNat n1)).add ((Int.ofNat j).mul step))
                  (((a.mul (Int.ofNat n1)).add ((Int.ofNat j).mul step)).add step) dn) := by
              cases hFB : F_B (ballOfIccFrac ((a.mul (Int.ofNat n1)).add ((Int.ofNat j).mul step))
                  (((a.mul (Int.ofNat n1)).add ((Int.ofNat j).mul step)).add step) dn) with
              | top => trivial
              | mk m r =>
                have hU := U_pos
                have hlo : ∀ t ∈ Set.Icc (pt j) (pt (j + 1)), ((m : ℝ) - (r : ℝ)) / (U : ℝ) ≤ f t := fun t ht => by
                  have ht' : t ∈ Set.Icc
                      ((((a.mul (Int.ofNat n1)).add ((Int.ofNat j).mul step) : ℤ) : ℝ) / (dn : ℝ))
                      (((((a.mul (Int.ofNat n1)).add ((Int.ofNat j).mul step)).add step : ℤ) : ℝ) / (dn : ℝ)) := by
                    rw [hpt_succ]; exact ht
                  have hfB : f t ∈ Ball.mk m r := hFB ▸ hsound (mem_ballOfIccFrac hdn ht')
                  rw [div_le_iff₀ hU]; linarith [(abs_le.mp (Ball.mem_mk.mp hfB)).1]
                have hhi : ∀ t ∈ Set.Icc (pt j) (pt (j + 1)), f t ≤ ((m : ℝ) + (r : ℝ)) / (U : ℝ) := fun t ht => by
                  have ht' : t ∈ Set.Icc
                      ((((a.mul (Int.ofNat n1)).add ((Int.ofNat j).mul step) : ℤ) : ℝ) / (dn : ℝ))
                      (((((a.mul (Int.ofNat n1)).add ((Int.ofNat j).mul step)).add step : ℤ) : ℝ) / (dn : ℝ)) := by
                    rw [hpt_succ]; exact ht
                  have hfB : f t ∈ Ball.mk m r := hFB ▸ hsound (mem_ballOfIccFrac hdn ht')
                  rw [le_div_iff₀ hU]; linarith [(abs_le.mp (Ball.mem_mk.mp hfB)).2]
                have hint_lo := intervalIntegral.integral_mono_on hle intervalIntegrable_const hI1 hlo
                have hint_hi := intervalIntegral.integral_mono_on hle hI1 intervalIntegrable_const hhi
                simp only [intervalIntegral.integral_const, smul_eq_mul, hdiff] at hint_lo hint_hi
                rw [Ball.mem_mk, abs_le]
                have h1 := (le_div_iff₀ hstep_pos).mpr (show ((m : ℝ) - (r : ℝ)) / (U : ℝ) *
                  ((step : ℝ) / (dn : ℝ)) ≤ ∫ t in (pt j)..(pt (j + 1)), f t by linarith)
                have h2 := (div_le_iff₀ hstep_pos).mpr (show ∫ t in (pt j)..(pt (j + 1)), f t ≤
                  ((m : ℝ) + (r : ℝ)) / (U : ℝ) * ((step : ℝ) / (dn : ℝ)) by linarith)
                exact ⟨by linarith [(div_le_iff₀ hU).mp h1], by linarith [(le_div_iff₀ hU).mp h2]⟩
            refine Ball.mem_congr (Ball.mem_add hB havg) ?_
            rw [← add_div, add_comm, intervalIntegral.integral_add_adjacent_intervals hI1 hI2])
          (by rw [hptn, intervalIntegral.integral_same, zero_div]; exact Ball.mem_zero)
        simpa [hpt0] using hmem
      refine Ball.mem_congr (Ball.mem_mul (mem_ballOfFrac step dn) hiter) ?_
      exact mul_div_cancel₀ _ hstep_pos.ne'

/-- Pure `ℤ`/`ℕ` adaptive dyadic 1D interval quadrature on `[a / d, b / d]`. -/
def ballQuad1D_adaptive (F_B : Ball → Ball) (tol : ℕ) : ℕ → ℤ → ℤ → ℕ → Ball
  | 0, a, b, d => (ballOfFrac (b.sub a) d).mul (F_B (ballOfIccFrac a b d))
  | depth + 1, a, b, d =>
    let panel := (ballOfFrac (b.sub a) d).mul (F_B (ballOfIccFrac a b d))
    match panel with
    | .mk _ r =>
      bif r.ble tol then panel
      else
        let mid := a.add b
        let d2 := d.mul 2
        (ballQuad1D_adaptive F_B tol depth (a.mul 2) mid d2).add
          (ballQuad1D_adaptive F_B tol depth mid (b.mul 2) d2)
    | .top =>
      let mid := a.add b
      let d2 := d.mul 2
      (ballQuad1D_adaptive F_B tol depth (a.mul 2) mid d2).add
        (ballQuad1D_adaptive F_B tol depth mid (b.mul 2) d2)

theorem mem_ballQuad1D_adaptive {f : ℝ → ℝ} {F_B : Ball → Ball} {tol : ℕ}
    (hsound : ∀ {x : ℝ} {B : Ball}, x ∈ B → f x ∈ F_B B) :
    ∀ (depth : ℕ) {a b : ℤ} {d : ℕ}, a ≤ b → 0 < d →
      IntervalIntegrable f volume ((a : ℝ) / (d : ℝ)) ((b : ℝ) / (d : ℝ)) →
      (∫ t in ((a : ℝ) / (d : ℝ))..((b : ℝ) / (d : ℝ)), f t) ∈
        ballQuad1D_adaptive F_B tol depth a b d := by
  intro depth
  induction depth with
  | zero =>
    intro a b d hab hd hint
    have habR : (a : ℝ) / (d : ℝ) ≤ (b : ℝ) / (d : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hab) (by positivity)
    have hlen : (b : ℝ) / (d : ℝ) - (a : ℝ) / (d : ℝ) ∈ ballOfFrac (b.sub a) d :=
      Ball.mem_congr (mem_ballOfFrac (b.sub a) d) (by change ((b - a : ℤ) : ℝ) / (d : ℝ) = _; push_cast; ring)
    exact intervalIntegral_mem_ball_of_bound habR hlen hint
      (fun t ht => hsound (mem_ballOfIccFrac hd ht))
  | succ depth ih =>
    intro a b d hab hd hint
    have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    have habR : (a : ℝ) / (d : ℝ) ≤ (b : ℝ) / (d : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hab) hdR.le
    have hlen : (b : ℝ) / (d : ℝ) - (a : ℝ) / (d : ℝ) ∈ ballOfFrac (b.sub a) d :=
      Ball.mem_congr (mem_ballOfFrac (b.sub a) d) (by change ((b - a : ℤ) : ℝ) / (d : ℝ) = _; push_cast; ring)
    have hpanel : (∫ t in ((a : ℝ) / (d : ℝ))..((b : ℝ) / (d : ℝ)), f t) ∈
        (ballOfFrac (b.sub a) d).mul (F_B (ballOfIccFrac a b d)) :=
      intervalIntegral_mem_ball_of_bound habR hlen hint
        (fun t ht => hsound (mem_ballOfIccFrac hd ht))
    have hd2 : 0 < d.mul 2 := Nat.mul_pos hd (by decide)
    have ha2 : ((a.mul 2 : ℤ) : ℝ) / ((d.mul 2 : ℕ) : ℝ) = (a : ℝ) / (d : ℝ) := by
      change ((a * 2 : ℤ) : ℝ) / ((d * 2 : ℕ) : ℝ) = _; push_cast; field_simp [hdR.ne']
    have hb2 : ((b.mul 2 : ℤ) : ℝ) / ((d.mul 2 : ℕ) : ℝ) = (b : ℝ) / (d : ℝ) := by
      change ((b * 2 : ℤ) : ℝ) / ((d * 2 : ℕ) : ℝ) = _; push_cast; field_simp [hdR.ne']
    have hsplit : (∫ t in ((a : ℝ) / (d : ℝ))..((b : ℝ) / (d : ℝ)), f t) ∈
        (ballQuad1D_adaptive F_B tol depth (a.mul 2) (a.add b) (d.mul 2)).add
          (ballQuad1D_adaptive F_B tol depth (a.add b) (b.mul 2) (d.mul 2)) := by
      have ham : a.mul 2 ≤ a.add b := by change a * 2 ≤ a + b; omega
      have hmb : a.add b ≤ b.mul 2 := by change a + b ≤ b * 2; omega
      have hamR : (a : ℝ) / (d : ℝ) ≤ ((a.add b : ℤ) : ℝ) / ((d.mul 2 : ℕ) : ℝ) := by
        rw [← ha2]; exact div_le_div_of_nonneg_right (by exact_mod_cast ham) (by positivity)
      have hmbR : ((a.add b : ℤ) : ℝ) / ((d.mul 2 : ℕ) : ℝ) ≤ (b : ℝ) / (d : ℝ) := by
        rw [← hb2]; exact div_le_div_of_nonneg_right (by exact_mod_cast hmb) (by positivity)
      have hI1 := hint.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc (Set.mem_uIcc_of_le hamR hmbR))
      have hI2 := hint.mono_set (Set.uIcc_subset_uIcc (Set.mem_uIcc_of_le hamR hmbR) Set.right_mem_uIcc)
      rw [← intervalIntegral.integral_add_adjacent_intervals hI1 hI2]
      exact Ball.mem_add (by rw [← ha2] at hI1 ⊢; exact ih ham hd2 hI1)
        (by rw [← hb2] at hI2 ⊢; exact ih hmb hd2 hI2)
    simp only [ballQuad1D_adaptive]
    cases hp : (ballOfFrac (b.sub a) d).mul (F_B (ballOfIccFrac a b d)) with
    | top => exact hsplit
    | mk m r =>
      cases hle : r.ble tol with
      | true => dsimp only; rw [hle]; simpa only [Bool.cond_true, hp] using hpanel
      | false => dsimp only; rw [hle]; simpa only [Bool.cond_false] using hsplit

end Quad1DRiemann

/-! ## Section 3: 2D / 3D / 4D Hyperrectangle Interval Quadrature -/

section QuadMultiD

/-- Uniform `(n₁ × n₂)` 2D hyperrectangle interval Riemann enclosure. -/
def ballQuad2D_riemann (F_B : Ball → Ball → Ball) (a₁ b₁ : ℤ) (d₁ n₁ : ℕ)
    (a₂ b₂ : ℤ) (d₂ n₂ : ℕ) : Ball :=
  ballQuad1D_riemann (fun bx => ballQuad1D_riemann (fun by_ => F_B bx by_) a₂ b₂ d₂ n₂) a₁ b₁ d₁ n₁

/-- Uniform `(n₁ × n₂ × n₃)` 3D hyperrectangle interval Riemann enclosure. -/
def ballQuad3D_riemann (F_B : Ball → Ball → Ball → Ball)
    (a₁ b₁ : ℤ) (d₁ n₁ : ℕ) (a₂ b₂ : ℤ) (d₂ n₂ : ℕ) (a₃ b₃ : ℤ) (d₃ n₃ : ℕ) : Ball :=
  ballQuad1D_riemann (fun bx => ballQuad2D_riemann (F_B bx) a₂ b₂ d₂ n₂ a₃ b₃ d₃ n₃) a₁ b₁ d₁ n₁

/-- Uniform `(n₁ × n₂ × n₃ × n₄)` 4D hyperrectangle interval Riemann enclosure. -/
def ballQuad4D_riemann (F_B : Ball → Ball → Ball → Ball → Ball)
    (a₁ b₁ : ℤ) (d₁ n₁ : ℕ) (a₂ b₂ : ℤ) (d₂ n₂ : ℕ)
    (a₃ b₃ : ℤ) (d₃ n₃ : ℕ) (a₄ b₄ : ℤ) (d₄ n₄ : ℕ) : Ball :=
  ballQuad1D_riemann (fun bw => ballQuad3D_riemann (F_B bw) a₂ b₂ d₂ n₂ a₃ b₃ d₃ n₃ a₄ b₄ d₄ n₄)
    a₁ b₁ d₁ n₁

theorem mem_ballQuad2D_riemann {f : ℝ → ℝ → ℝ} {F_B : Ball → Ball → Ball}
    {a₁ b₁ a₂ b₂ : ℤ} {d₁ n₁ d₂ n₂ : ℕ}
    (h1 : a₁ ≤ b₁) (h2 : a₂ ≤ b₂) (hd1 : 0 < d₁) (hd2 : 0 < d₂) (hn1 : 0 < n₁) (hn2 : 0 < n₂)
    (hsound : ∀ {x y : ℝ} {Bx By : Ball}, x ∈ Bx → y ∈ By → f x y ∈ F_B Bx By)
    (hint_y : ∀ x, IntervalIntegrable (fun y => f x y) volume ((a₂ : ℝ) / (d₂ : ℝ)) ((b₂ : ℝ) / (d₂ : ℝ)))
    (hint_x : IntervalIntegrable
      (fun x => ∫ y in ((a₂ : ℝ) / (d₂ : ℝ))..((b₂ : ℝ) / (d₂ : ℝ)), f x y) volume
      ((a₁ : ℝ) / (d₁ : ℝ)) ((b₁ : ℝ) / (d₁ : ℝ))) :
    (∫ x in ((a₁ : ℝ) / (d₁ : ℝ))..((b₁ : ℝ) / (d₁ : ℝ)),
      ∫ y in ((a₂ : ℝ) / (d₂ : ℝ))..((b₂ : ℝ) / (d₂ : ℝ)), f x y) ∈
      ballQuad2D_riemann F_B a₁ b₁ d₁ n₁ a₂ b₂ d₂ n₂ :=
  mem_ballQuad1D_riemann h1 hd1 hn1
    (fun {x} {_} hx => mem_ballQuad1D_riemann h2 hd2 hn2 (fun hy => hsound hx hy) (hint_y x)) hint_x

theorem mem_ballQuad3D_riemann {f : ℝ → ℝ → ℝ → ℝ} {F_B : Ball → Ball → Ball → Ball}
    {a₁ b₁ a₂ b₂ a₃ b₃ : ℤ} {d₁ n₁ d₂ n₂ d₃ n₃ : ℕ}
    (h1 : a₁ ≤ b₁) (h2 : a₂ ≤ b₂) (h3 : a₃ ≤ b₃)
    (hd1 : 0 < d₁) (hd2 : 0 < d₂) (hd3 : 0 < d₃)
    (hn1 : 0 < n₁) (hn2 : 0 < n₂) (hn3 : 0 < n₃)
    (hsound : ∀ {x y z : ℝ} {Bx By Bz : Ball}, x ∈ Bx → y ∈ By → z ∈ Bz → f x y z ∈ F_B Bx By Bz)
    (hint_z : ∀ x y, IntervalIntegrable (fun z => f x y z) volume ((a₃ : ℝ) / (d₃ : ℝ)) ((b₃ : ℝ) / (d₃ : ℝ)))
    (hint_y : ∀ x, IntervalIntegrable
      (fun y => ∫ z in ((a₃ : ℝ) / (d₃ : ℝ))..((b₃ : ℝ) / (d₃ : ℝ)), f x y z) volume
      ((a₂ : ℝ) / (d₂ : ℝ)) ((b₂ : ℝ) / (d₂ : ℝ)))
    (hint_x : IntervalIntegrable
      (fun x => ∫ y in ((a₂ : ℝ) / (d₂ : ℝ))..((b₂ : ℝ) / (d₂ : ℝ)),
        ∫ z in ((a₃ : ℝ) / (d₃ : ℝ))..((b₃ : ℝ) / (d₃ : ℝ)), f x y z) volume
      ((a₁ : ℝ) / (d₁ : ℝ)) ((b₁ : ℝ) / (d₁ : ℝ))) :
    (∫ x in ((a₁ : ℝ) / (d₁ : ℝ))..((b₁ : ℝ) / (d₁ : ℝ)),
      ∫ y in ((a₂ : ℝ) / (d₂ : ℝ))..((b₂ : ℝ) / (d₂ : ℝ)),
        ∫ z in ((a₃ : ℝ) / (d₃ : ℝ))..((b₃ : ℝ) / (d₃ : ℝ)), f x y z) ∈
      ballQuad3D_riemann F_B a₁ b₁ d₁ n₁ a₂ b₂ d₂ n₂ a₃ b₃ d₃ n₃ :=
  mem_ballQuad1D_riemann h1 hd1 hn1
    (fun {x} {_} hx => mem_ballQuad2D_riemann h2 h3 hd2 hd3 hn2 hn3
      (fun hy hz => hsound hx hy hz) (hint_z x) (hint_y x)) hint_x

theorem mem_ballQuad4D_riemann {f : ℝ → ℝ → ℝ → ℝ → ℝ} {F_B : Ball → Ball → Ball → Ball → Ball}
    {a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : ℤ} {d₁ n₁ d₂ n₂ d₃ n₃ d₄ n₄ : ℕ}
    (h1 : a₁ ≤ b₁) (h2 : a₂ ≤ b₂) (h3 : a₃ ≤ b₃) (h4 : a₄ ≤ b₄)
    (hd1 : 0 < d₁) (hd2 : 0 < d₂) (hd3 : 0 < d₃) (hd4 : 0 < d₄)
    (hn1 : 0 < n₁) (hn2 : 0 < n₂) (hn3 : 0 < n₃) (hn4 : 0 < n₄)
    (hsound : ∀ {w x y z : ℝ} {Bw Bx By Bz : Ball},
      w ∈ Bw → x ∈ Bx → y ∈ By → z ∈ Bz → f w x y z ∈ F_B Bw Bx By Bz)
    (hint_z : ∀ w x y, IntervalIntegrable (fun z => f w x y z) volume ((a₄ : ℝ) / (d₄ : ℝ)) ((b₄ : ℝ) / (d₄ : ℝ)))
    (hint_y : ∀ w x, IntervalIntegrable
      (fun y => ∫ z in ((a₄ : ℝ) / (d₄ : ℝ))..((b₄ : ℝ) / (d₄ : ℝ)), f w x y z) volume
      ((a₃ : ℝ) / (d₃ : ℝ)) ((b₃ : ℝ) / (d₃ : ℝ)))
    (hint_x : ∀ w, IntervalIntegrable
      (fun x => ∫ y in ((a₃ : ℝ) / (d₃ : ℝ))..((b₃ : ℝ) / (d₃ : ℝ)),
        ∫ z in ((a₄ : ℝ) / (d₄ : ℝ))..((b₄ : ℝ) / (d₄ : ℝ)), f w x y z) volume
      ((a₂ : ℝ) / (d₂ : ℝ)) ((b₂ : ℝ) / (d₂ : ℝ)))
    (hint_w : IntervalIntegrable
      (fun w => ∫ x in ((a₂ : ℝ) / (d₂ : ℝ))..((b₂ : ℝ) / (d₂ : ℝ)),
        ∫ y in ((a₃ : ℝ) / (d₃ : ℝ))..((b₃ : ℝ) / (d₃ : ℝ)),
          ∫ z in ((a₄ : ℝ) / (d₄ : ℝ))..((b₄ : ℝ) / (d₄ : ℝ)), f w x y z) volume
      ((a₁ : ℝ) / (d₁ : ℝ)) ((b₁ : ℝ) / (d₁ : ℝ))) :
    (∫ w in ((a₁ : ℝ) / (d₁ : ℝ))..((b₁ : ℝ) / (d₁ : ℝ)),
      ∫ x in ((a₂ : ℝ) / (d₂ : ℝ))..((b₂ : ℝ) / (d₂ : ℝ)),
        ∫ y in ((a₃ : ℝ) / (d₃ : ℝ))..((b₃ : ℝ) / (d₃ : ℝ)),
          ∫ z in ((a₄ : ℝ) / (d₄ : ℝ))..((b₄ : ℝ) / (d₄ : ℝ)), f w x y z) ∈
      ballQuad4D_riemann F_B a₁ b₁ d₁ n₁ a₂ b₂ d₂ n₂ a₃ b₃ d₃ n₃ a₄ b₄ d₄ n₄ :=
  mem_ballQuad1D_riemann h1 hd1 hn1
    (fun {w} {_} hw => mem_ballQuad3D_riemann h2 h3 h4 hd2 hd3 hd4 hn2 hn3 hn4
      (fun hx hy hz => hsound hw hx hy hz) (hint_z w) (hint_y w) (hint_x w)) hint_w

end QuadMultiD

/-! ## Section 4: Parseval Tail & Survival Lower-Sum Certifiers -/

section TailAndLowerSum

/-- **Parseval / Hadamard Tail Enclosure:** -/
theorem parseval_tail_upper_bound {I_total I_box I_tail M_total M_box M_tail C I_ub M_lb : ℝ}
    (hI : I_total = I_box + I_tail) (hM : M_total = M_box + M_tail)
    (hC : 0 ≤ C) (htail : |I_tail| ≤ C * M_tail)
    (hIub : I_box ≤ I_ub) (hMlb : M_lb ≤ M_box) :
    I_total ≤ I_ub + C * (M_total - M_lb) := by
  have h1 : I_tail ≤ C * M_tail := (abs_le.mp htail).2
  have h2 : M_tail ≤ M_total - M_lb := by linarith
  have h3 : C * M_tail ≤ C * (M_total - M_lb) := mul_le_mul_of_nonneg_left h2 hC
  linarith

/-- **Verified Riemann Lower Sum for Nonincreasing Survival Functions:** -/
theorem riemann_lower_sum_le_integral {K : ℕ} {g : ℝ → ℝ} {lam : ℕ → ℝ} {p : ℕ → ℝ}
    (h0 : lam 0 = 0) (hmono : ∀ k < K, lam k ≤ lam (k + 1))
    (hanti : AntitoneOn g (Set.Icc 0 (lam K)))
    (hint : IntervalIntegrable g volume 0 (lam K))
    (hp : ∀ k < K, p k ≤ g (lam (k + 1))) :
    ∑ k ∈ range K, (lam (k + 1) - lam k) * p k ≤ ∫ t in (0 : ℝ)..(lam K), g t := by
  have hlam_ge : ∀ m ≤ K, 0 ≤ lam m := by
    intro m hm; induction m with
    | zero => rw [h0]
    | succ m ih => exact (ih (Nat.le_of_succ_le hm)).trans (hmono m hm)
  have hlam_le : ∀ m ≤ K, lam m ≤ lam K := by
    intro m hm
    have : ∀ d : ℕ, m + d ≤ K → lam m ≤ lam (m + d) := by
      intro d; induction d with
      | zero => intro _; simp
      | succ d ih => intro hd; exact (ih (by omega)).trans (hmono (m + d) (by omega))
    simpa [Nat.add_sub_of_le hm] using this (K - m) (by omega)
  suffices ∀ m ≤ K, ∑ k ∈ range m, (lam (k + 1) - lam k) * p k ≤ ∫ t in (0 : ℝ)..(lam m), g t from
    this K le_rfl
  intro m hm
  induction m with
  | zero => simp [h0]
  | succ m ih =>
    have hm' : m ≤ K := Nat.le_of_succ_le hm
    rw [Finset.sum_range_succ]
    have hI1 := hint.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc
      (Set.mem_uIcc_of_le (hlam_ge m hm') (hlam_le m hm')))
    have hI2 := hint.mono_set (Set.uIcc_subset_uIcc
      (Set.mem_uIcc_of_le (hlam_ge m hm') (hlam_le m hm'))
      (Set.mem_uIcc_of_le (hlam_ge (m + 1) hm) (hlam_le (m + 1) hm)))
    rw [← intervalIntegral.integral_add_adjacent_intervals hI1 hI2]
    have hpanel : (lam (m + 1) - lam m) * p m ≤ ∫ t in (lam m)..(lam (m + 1)), g t := by
      have hconst := intervalIntegral.integral_mono_on (hmono m hm) intervalIntegrable_const hI2
        fun t ht => (hp m hm).trans (hanti ⟨(hlam_ge m hm').trans ht.1, ht.2.trans (hlam_le (m + 1) hm)⟩
          ⟨hlam_ge (m + 1) hm, hlam_le (m + 1) hm⟩ ht.2)
      simpa [intervalIntegral.integral_const, smul_eq_mul] using hconst
    linarith [ih hm']

end TailAndLowerSum

/-! ## Section 5: Concrete Non-Vacuity Witnesses (1D, 3D & 4D Oscillatory Quadrature) -/

/-- Witness 1: Verified 1D adaptive oscillatory quadrature of `∫₀¹ cos x dx = sin 1`. -/
example :
    (75 / 100 : ℝ) ≤ ∫ x in (0 : ℝ)..1, Real.cos x
      ∧ ∫ x in (0 : ℝ)..1, Real.cos x ≤ (95 / 100 : ℝ) := by
  have h1 : (∫ x in ((0 : ℤ) / (1 : ℕ) : ℝ)..((1 : ℤ) / (1 : ℕ) : ℝ), Real.cos x) ∈
      ballQuad1D_adaptive ballCos 0 2 0 1 1 :=
    mem_ballQuad1D_adaptive (fun hx => mem_ballCos hx) 2 (by omega) (by decide)
      (Real.continuous_cos.intervalIntegrable _ _)
  simp only [Int.cast_zero, Int.cast_one, Nat.cast_one, div_one] at h1
  exact ⟨by simpa using frac_le_of_ballGeFrac (by decide) h1 (num := 75) (den := 100) (by decide +kernel),
    by simpa using le_frac_of_ballLeFrac (by decide) h1 (num := 95) (den := 100) (by decide +kernel)⟩

/-- Witness 2: Verified 3D oscillatory hyperrectangle quadrature of
`∫₀¹ ∫₀¹ ∫₀¹ cos x cos y cos z dz dy dx = (sin 1)³ ≈ 0.5958` via `ballQuad3D_riemann`. -/
example :
    (25 / 100 : ℝ) ≤
        (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1,
          Real.cos x * Real.cos y * Real.cos z)
      ∧ (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1,
          Real.cos x * Real.cos y * Real.cos z) ≤ (95 / 100 : ℝ) := by
  have hmem :
      (∫ x in ((0 : ℤ) / (1 : ℕ) : ℝ)..((1 : ℤ) / (1 : ℕ) : ℝ),
        ∫ y in ((0 : ℤ) / (1 : ℕ) : ℝ)..((1 : ℤ) / (1 : ℕ) : ℝ),
          ∫ z in ((0 : ℤ) / (1 : ℕ) : ℝ)..((1 : ℤ) / (1 : ℕ) : ℝ),
            Real.cos x * Real.cos y * Real.cos z) ∈
        ballQuad3D_riemann (fun bx by_ bz => ((ballCos bx).mul (ballCos by_)).mul (ballCos bz))
          0 1 1 3 0 1 1 3 0 1 1 3 :=
    mem_ballQuad3D_riemann (by omega) (by omega) (by omega) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      (fun hx hy hz => Ball.mem_mul (Ball.mem_mul (mem_ballCos hx) (mem_ballCos hy)) (mem_ballCos hz))
      (fun x y => (by fun_prop : Continuous _).intervalIntegrable _ _)
      (fun x => by
        simp_rw [intervalIntegral.integral_const_mul]
        exact (by fun_prop : Continuous _).intervalIntegrable _ _)
      (by
        simp_rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const]
        exact (by fun_prop : Continuous _).intervalIntegrable _ _)
  simp only [Int.cast_zero, Int.cast_one, Nat.cast_one, div_one] at hmem
  exact ⟨by simpa using frac_le_of_ballGeFrac (by decide) hmem (num := 25) (den := 100) (by decide +kernel),
    by simpa using le_frac_of_ballLeFrac (by decide) hmem (num := 95) (den := 100) (by decide +kernel)⟩

/-- Witness 3: Verified 4D oscillatory hyperrectangle quadrature on `[0, 1/2]⁴` via `ballQuad4D_riemann`. -/
example :
    (1 / 100 : ℝ) ≤
      (∫ w in (0 : ℝ)..(1 / 2 : ℝ), ∫ x in (0 : ℝ)..(1 / 2 : ℝ),
        ∫ y in (0 : ℝ)..(1 / 2 : ℝ), ∫ z in (0 : ℝ)..(1 / 2 : ℝ),
          Real.cos (w + x) * Real.cos (y + z)) := by
  have hint_cos_shift : ∀ c : ℝ, ∫ t in (0 : ℝ)..((1 : ℤ) / (2 : ℕ) : ℝ), Real.cos (c + t) =
      Real.sin (c + ((1 : ℤ) / (2 : ℕ) : ℝ)) - Real.sin c := fun c => by
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) ((1 : ℤ) / (2 : ℕ) : ℝ),
        HasDerivAt (fun s => Real.sin (c + s)) (Real.cos (c + t)) t := fun t _ => by
      have h1 : HasDerivAt (Real.sin ∘ fun s => c + s) (Real.cos (c + t) * (0 + 1)) t :=
        HasDerivAt.comp t (Real.hasDerivAt_sin (c + t)) ((hasDerivAt_const t c).add (hasDerivAt_id t))
      exact h1.congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((by fun_prop : Continuous _).intervalIntegrable _ _)]
    simp
  have hmem :
      (∫ w in ((0 : ℤ) / (2 : ℕ) : ℝ)..((1 : ℤ) / (2 : ℕ) : ℝ),
        ∫ x in ((0 : ℤ) / (2 : ℕ) : ℝ)..((1 : ℤ) / (2 : ℕ) : ℝ),
          ∫ y in ((0 : ℤ) / (2 : ℕ) : ℝ)..((1 : ℤ) / (2 : ℕ) : ℝ),
            ∫ z in ((0 : ℤ) / (2 : ℕ) : ℝ)..((1 : ℤ) / (2 : ℕ) : ℝ),
              Real.cos (w + x) * Real.cos (y + z)) ∈
        ballQuad4D_riemann (fun bw bx by_ bz => (ballCos (bw.add bx)).mul (ballCos (by_.add bz)))
          0 1 2 2 0 1 2 2 0 1 2 2 0 1 2 2 :=
    mem_ballQuad4D_riemann (by omega) (by omega) (by omega) (by omega)
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      (fun hw hx hy hz => Ball.mem_mul (mem_ballCos (Ball.mem_add hw hx)) (mem_ballCos (Ball.mem_add hy hz)))
      (fun w x y => (by fun_prop : Continuous _).intervalIntegrable _ _)
      (fun w x => by
        simp only [Int.cast_zero, zero_div]
        simp_rw [intervalIntegral.integral_const_mul, hint_cos_shift]
        exact (by fun_prop : Continuous _).intervalIntegrable _ _)
      (fun w => by
        simp_rw [intervalIntegral.integral_const_mul]
        exact (by fun_prop : Continuous _).intervalIntegrable _ _)
      (by
        simp only [Int.cast_zero, zero_div]
        simp_rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const, hint_cos_shift]
        exact (by fun_prop : Continuous _).intervalIntegrable _ _)
  simp only [Int.cast_zero, Int.cast_one, Nat.cast_ofNat, zero_div] at hmem
  simpa using frac_le_of_ballGeFrac (by decide) hmem (num := 1) (den := 100) (by decide +kernel)

end Foundations.LibD
