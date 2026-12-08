/-
Copyright (c) 2026 hardgap-gonek-hejhal-barrier1 contributors.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import FormalMath.Num.Interval.Functions
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.MeanValue

/-!
# In-Kernel 128-Bit `Ball` Trigonometry (`BallTrig`, `Lib-D` M2)

Verified in-kernel 128-bit midpoint-radius ball enclosures for `Real.sin`, `Real.cos`,
`sincRad x = sin x / x`, and `normSinc x = sin (π x) / (π x)` atop `QL.Interval.Ball`
(zero `native_decide`, zero FLINT, zero `sorry`, standard axioms only):
1. Sharp Lagrange Taylor remainders (`abs_cos_sub_cosTaylor_le`, `abs_sin_sub_sinTaylor_le`,
   `abs_sincRad_sub_taylor_le`) proved for all `x : ℝ` via `Real.hasDerivAt_{sin,cos}`.
2. 17-term Horner enclosures on `|x| ≤ 1` (`ballCosSmall17`, `ballSinSmall17`, `ballSincRadSmall17`).
3. Full-range `ballSinCos`, `ballSin`, `ballCos`, `ballSincRad`, `ballNormSinc` via exact
   integer `π / 2` range reduction + fuel-bounded angle halving/doubling.
-/

set_option autoImplicit false

namespace Foundations.LibD

open QL.Interval Finset

/-! ## Section 1: Exact Lagrange Taylor Remainder Bounds for `Real.cos` and `Real.sin` -/

section RealTrigTaylor

/-- Degree-`2n - 2` Maclaurin polynomial of `Real.cos x`:
`∑_{k < n} (-1)^k x^{2k} / (2k)!`. -/
noncomputable def cosTaylor (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ range n, (-1 : ℝ) ^ k * x ^ (2 * k) / ((2 * k).factorial : ℝ)

/-- Degree-`2n - 1` Maclaurin polynomial of `Real.sin x`:
`∑_{k < n} (-1)^k x^{2k+1} / (2k+1)!`. -/
noncomputable def sinTaylor (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ range n, (-1 : ℝ) ^ k * x ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)

/-- Degree-`2n - 2` Maclaurin polynomial of `sincRad x = sin x / x`:
`∑_{k < n} (-1)^k x^{2k} / (2k+1)!`. -/
noncomputable def sincRadTaylor (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ range n, (-1 : ℝ) ^ k * x ^ (2 * k) / ((2 * k + 1).factorial : ℝ)

/-- Unnormalized cardinal sine `sin x / x` with removable singularity `1` at `0`. -/
noncomputable def sincRad (x : ℝ) : ℝ :=
  if x = 0 then 1 else Real.sin x / x

/-- Normalized cardinal sine `sin (π x) / (π x)` with removable singularity `1` at `0`. -/
noncomputable def normSinc (x : ℝ) : ℝ :=
  sincRad (Real.pi * x)

lemma sinTaylor_eq_mul_sincRadTaylor (n : ℕ) (x : ℝ) : sinTaylor n x = x * sincRadTaylor n x := by
  unfold sinTaylor sincRadTaylor; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [pow_succ]; ring

lemma cosTaylor_zero (x : ℝ) : cosTaylor 0 x = 0 := by simp [cosTaylor]
lemma cosTaylor_succ_at_zero (n : ℕ) : cosTaylor (n + 1) 0 = 1 := by
  unfold cosTaylor; rw [Finset.sum_range_succ']; simp
lemma sinTaylor_at_zero (n : ℕ) : sinTaylor n 0 = 0 :=
  Finset.sum_eq_zero fun _ _ => by simp

lemma hasDerivAt_sinTaylor (n : ℕ) (x : ℝ) : HasDerivAt (sinTaylor n) (cosTaylor n x) x := by
  unfold sinTaylor cosTaylor
  refine HasDerivAt.fun_sum fun k _ => ?_
  have hp : HasDerivAt (fun t : ℝ => t ^ (2 * k + 1)) ((2 * k + 1 : ℕ) * x ^ (2 * k)) x := by
    simpa using hasDerivAt_pow (2 * k + 1) x
  refine ((hp.const_mul ((-1 : ℝ) ^ k)).div_const _).congr_deriv ?_
  have hfac : ((2 * k + 1).factorial : ℝ) = ((2 * k + 1 : ℕ) : ℝ) * ((2 * k).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_succ (2 * k)
  have hnz : ((2 * k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [hfac]; field_simp [hnz]

lemma hasDerivAt_cosTaylor_succ (n : ℕ) (x : ℝ) :
    HasDerivAt (cosTaylor (n + 1)) (-sinTaylor n x) x := by
  have hrew : (fun t => cosTaylor (n + 1) t) =
      (fun t => (∑ k ∈ range n, (-1 : ℝ) ^ (k + 1) * t ^ (2 * (k + 1)) /
        ((2 * (k + 1)).factorial : ℝ)) + 1) := by
    funext t; unfold cosTaylor; rw [Finset.sum_range_succ']; simp
  change HasDerivAt (fun t => cosTaylor (n + 1) t) (-sinTaylor n x) x
  rw [hrew, show -sinTaylor n x =
      (∑ k ∈ range n, -((-1 : ℝ) ^ k * x ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ))) + 0 by
    simp [sinTaylor]]
  refine HasDerivAt.fun_add (HasDerivAt.fun_sum fun k _ => ?_) (hasDerivAt_const x (1 : ℝ))
  have hp : HasDerivAt (fun t : ℝ => t ^ (2 * (k + 1))) ((2 * k + 2 : ℕ) * x ^ (2 * k + 1)) x := by
    rw [show 2 * (k + 1) = 2 * k + 2 by omega]; simpa using hasDerivAt_pow (2 * k + 2) x
  refine ((hp.const_mul ((-1 : ℝ) ^ (k + 1))).div_const _).congr_deriv ?_
  have hfac : ((2 * (k + 1)).factorial : ℝ) = ((2 * k + 2 : ℕ) : ℝ) * ((2 * k + 1).factorial : ℝ) := by
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega]; exact_mod_cast Nat.factorial_succ (2 * k + 1)
  have hnz : ((2 * k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [hfac, pow_succ]; field_simp [hnz]

private lemma le_of_hasDerivAt_le_pow {f f' : ℝ → ℝ} {m : ℕ}
    (hf0 : f 0 = 0) (hfd : ∀ t, HasDerivAt f (f' t) t)
    (hfb : ∀ t, 0 ≤ t → f' t ≤ t ^ m / (m.factorial : ℝ)) {y : ℝ} (hy : 0 ≤ y) :
    f y ≤ y ^ (m + 1) / ((m + 1).factorial : ℝ) := by
  have hp_deriv : ∀ t, HasDerivAt (fun s : ℝ => s ^ (m + 1) / ((m + 1).factorial : ℝ))
      (t ^ m / (m.factorial : ℝ)) t := fun t => by
    refine ((hasDerivAt_pow (m + 1) t).div_const _).congr_deriv ?_
    have hfac : ((m + 1).factorial : ℝ) = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_succ m
    have hnz1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hnz2 : (m.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
    rw [hfac]; field_simp [hnz1, hnz2]; push_cast; ring
  have hmono : MonotoneOn (fun s => s ^ (m + 1) / ((m + 1).factorial : ℝ) - f s) (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (((continuous_pow (m + 1)).div_const _).continuousOn.sub fun t _ => (hfd t).continuousAt.continuousWithinAt)
      (fun t _ => ((hp_deriv t).sub (hfd t)).differentiableAt.differentiableWithinAt) fun t ht => by
        rw [((hp_deriv t).fun_sub (hfd t)).deriv]
        exact sub_nonneg.mpr (hfb t (le_of_lt (by simpa [interior_Ici] using ht)))
  have h1 := hmono (Set.mem_Ici.mpr le_rfl) hy hy
  simp only [zero_pow (Nat.succ_ne_zero m), zero_div, hf0, sub_zero] at h1
  exact sub_nonneg.mp h1

private lemma abs_le_pow_div_factorial_of_hasDerivAt {g g' : ℝ → ℝ} {m : ℕ}
    (hg0 : g 0 = 0) (hd : ∀ t, HasDerivAt g (g' t) t)
    (hb : ∀ t, |g' t| ≤ |t| ^ m / (m.factorial : ℝ)) (x : ℝ) :
    |g x| ≤ |x| ^ (m + 1) / ((m + 1).factorial : ℝ) := by
  have hpos : ∀ {f f' : ℝ → ℝ}, f 0 = 0 → (∀ t, HasDerivAt f (f' t) t) →
      (∀ t, |f' t| ≤ |t| ^ m / (m.factorial : ℝ)) → ∀ y : ℝ, 0 ≤ y →
        |f y| ≤ y ^ (m + 1) / ((m + 1).factorial : ℝ) := by
    intro f f' hf0 hfd hfb y hy
    refine abs_le.mpr ⟨?_, le_of_hasDerivAt_le_pow hf0 hfd
      (fun t ht => by have := (abs_le.mp (hfb t)).2; rwa [abs_of_nonneg ht] at this) hy⟩
    have hneg := le_of_hasDerivAt_le_pow (f := fun s => -f s) (f' := fun t => -f' t)
      (by simp [hf0]) (fun t => (hfd t).neg)
      (fun t ht => by have := (abs_le.mp (hfb t)).1; rw [abs_of_nonneg ht] at this; exact neg_le.mp this) hy
    exact neg_le.mp hneg
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]; exact hpos hg0 hd hb x hx
  · have hcomp : ∀ t, HasDerivAt (fun s => g (-s)) (-g' (-t)) t := fun t =>
      (HasDerivAt.comp t (hd (-t)) (hasDerivAt_neg t) :
        HasDerivAt (g ∘ fun s => -s) (g' (-t) * -1) t).congr_deriv (by ring)
    have hcomp_b : ∀ t, |-g' (-t)| ≤ |t| ^ m / (m.factorial : ℝ) := fun t => by
      rw [abs_neg]; simpa [abs_neg] using hb (-t)
    simpa [abs_of_nonpos hx] using hpos (by simpa using hg0) hcomp hcomp_b (-x) (by linarith)

/-- **Exact Lagrange Remainder Bounds for `Real.cos` and `Real.sin` (all `n : ℕ`, all `x : ℝ`):**
- `|Real.cos x - cosTaylor n x| ≤ |x|^(2n) / (2n)!`
- `|Real.sin x - sinTaylor n x| ≤ |x|^(2n+1) / (2n+1)!` -/
theorem abs_cos_and_sin_sub_taylor_le (n : ℕ) :
    (∀ x : ℝ, |Real.cos x - cosTaylor n x| ≤ |x| ^ (2 * n) / ((2 * n).factorial : ℝ)) ∧
    (∀ x : ℝ, |Real.sin x - sinTaylor n x| ≤ |x| ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ)) := by
  induction n with
  | zero =>
    refine ⟨fun x => ?_, fun x => ?_⟩
    · simp only [cosTaylor_zero, sub_zero, Nat.mul_zero, pow_zero, Nat.factorial_zero,
        Nat.cast_one, div_one]
      exact Real.abs_cos_le_one x
    · simp only [sinTaylor, range_zero, sum_empty, sub_zero, Nat.mul_zero, zero_add, pow_one,
        Nat.factorial_one, Nat.cast_one, div_one]
      exact Real.abs_sin_le_abs
  | succ n ih =>
    have hcos : ∀ x : ℝ, |Real.cos x - cosTaylor (n + 1) x| ≤
        |x| ^ (2 * (n + 1)) / ((2 * (n + 1)).factorial : ℝ) := by
      intro x
      have heq : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
      rw [heq]
      refine abs_le_pow_div_factorial_of_hasDerivAt (m := 2 * n + 1)
        (g := fun t => Real.cos t - cosTaylor (n + 1) t)
        (g' := fun t => -(Real.sin t - sinTaylor n t)) ?_ ?_ ?_ x
      · simp [cosTaylor_succ_at_zero]
      · intro t
        have h1 := (Real.hasDerivAt_cos t).sub (hasDerivAt_cosTaylor_succ n t)
        exact h1.congr_deriv (by ring)
      · intro t
        rw [abs_neg]
        exact ih.2 t
    have hsin : ∀ x : ℝ, |Real.sin x - sinTaylor (n + 1) x| ≤
        |x| ^ (2 * (n + 1) + 1) / ((2 * (n + 1) + 1).factorial : ℝ) := by
      intro x
      refine abs_le_pow_div_factorial_of_hasDerivAt (m := 2 * (n + 1))
        (g := fun t => Real.sin t - sinTaylor (n + 1) t)
        (g' := fun t => Real.cos t - cosTaylor (n + 1) t) ?_ ?_ ?_ x
      · simp [sinTaylor_at_zero]
      · intro t
        exact (Real.hasDerivAt_sin t).sub (hasDerivAt_sinTaylor (n + 1) t)
      · exact hcos
    exact ⟨hcos, hsin⟩

theorem abs_cos_sub_cosTaylor_le (n : ℕ) (x : ℝ) :
    |Real.cos x - cosTaylor n x| ≤ |x| ^ (2 * n) / ((2 * n).factorial : ℝ) :=
  (abs_cos_and_sin_sub_taylor_le n).1 x

theorem abs_sin_sub_sinTaylor_le (n : ℕ) (x : ℝ) :
    |Real.sin x - sinTaylor n x| ≤ |x| ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ) :=
  (abs_cos_and_sin_sub_taylor_le n).2 x

/-- **Exact Lagrange Remainder Bound for `sincRad x = sin x / x` (including `x = 0`):**
`|sincRad x - sincRadTaylor n x| ≤ |x|^(2n) / (2n+1)!`. -/
theorem abs_sincRad_sub_taylor_le (n : ℕ) (x : ℝ) :
    |sincRad x - sincRadTaylor n x| ≤ |x| ^ (2 * n) / ((2 * n + 1).factorial : ℝ) := by
  by_cases hx : x = 0
  · subst hx
    cases n with
    | zero =>
      simp [sincRad, sincRadTaylor]
    | succ m =>
      have h1 : sincRadTaylor (m + 1) 0 = 1 := by
        unfold sincRadTaylor
        rw [Finset.sum_range_succ']
        simp
      simp [sincRad, h1]
  · have hax : 0 < |x| := abs_pos.mpr hx
    have hst := abs_sin_sub_sinTaylor_le n x
    rw [sinTaylor_eq_mul_sincRadTaylor] at hst
    have hrew : sincRad x - sincRadTaylor n x = (Real.sin x - x * sincRadTaylor n x) / x := by
      simp only [sincRad, hx, ↓reduceIte]
      field_simp [hx]
    rw [hrew, abs_div, div_le_iff₀ hax]
    calc |Real.sin x - x * sincRadTaylor n x|
        ≤ |x| ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ) := hst
      _ = |x| ^ (2 * n) / ((2 * n + 1).factorial : ℝ) * |x| := by rw [pow_succ]; ring

end RealTrigTaylor

/-! ## Section 2: In-Kernel 128-Bit `Ball` Helpers & Small-Argument Trig Enclosures -/

section BallTrigSmall

/-- Product of a `Ball` by an integer `q : ℤ`. -/
def ballMulInt (a : Ball) (q : ℤ) : Ball :=
  match q with
  | .ofNat n => a.mulNat n
  | .negSucc n => (a.mulNat (n + 1)).neg

theorem mem_ballMulInt {x : ℝ} {a : Ball} (ha : x ∈ a) (q : ℤ) :
    x * (q : ℝ) ∈ ballMulInt a q := by
  cases q with
  | ofNat n =>
    simpa [ballMulInt] using Ball.mem_mulNat ha n
  | negSucc n =>
    have h := Ball.mem_neg (Ball.mem_mulNat ha (n + 1))
    refine Ball.mem_congr h ?_
    push_cast
    ring

/-- 128-bit `Ball` enclosure of `π / 2`. -/
def ballHalfPi : Ball := Ball.pi.divNat 2

theorem mem_ballHalfPi : Real.pi / 2 ∈ ballHalfPi := by
  simpa [ballHalfPi] using Ball.mem_divNat Ball.mem_pi 2

/-- Integer midpoint of `π / 2` in units of `1 / U` (`534514292032483373947748387541964415303`). -/
def halfPiMidNat : ℕ := 534514292032483373947748387541964415303

lemma prod_even_fact (k : ℕ) :
    ∏ i ∈ range k, ((2 * i + 1) * (2 * i + 2) : ℝ) = ((2 * k).factorial : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ih]
    have h1 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [h1, Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    ring

private lemma prod_odd_fact (k : ℕ) :
    ∏ i ∈ range k, ((2 * i + 2) * (2 * i + 3) : ℝ) = ((2 * k + 1).factorial : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ih]
    have h1 : (2 * (k + 1) + 1).factorial = (2 * k + 3) * (2 * k + 2) * (2 * k + 1).factorial := by
      have ha : 2 * (k + 1) + 1 = (2 * k + 2) + 1 := by omega
      have hb : 2 * k + 2 = (2 * k + 1) + 1 := by omega
      rw [ha, Nat.factorial_succ, hb, Nat.factorial_succ, Nat.mul_assoc]
    rw [h1]
    push_cast
    ring

/-- 17-term Horner enclosure of `Real.cos x` for `|x| ≤ 1` (`1/34! * U < 2`). -/
def ballCosSmall17 (a : Ball) : Ball :=
  (Ball.horner 17 (a.mul a).neg (fun _ => Ball.one)
    (fun i => (i.mul 2).succ.mul (i.mul 2).succ.succ)).widen 2

/-- 17-term Horner enclosure of `sincRad x = sin x / x` for `|x| ≤ 1` (`1/35! * U < 1`). -/
def ballSincRadSmall17 (a : Ball) : Ball :=
  (Ball.horner 17 (a.mul a).neg (fun _ => Ball.one)
    (fun i => (i.mul 2).succ.succ.mul (i.mul 2).succ.succ.succ)).widen 1

/-- 17-term Horner enclosure of `Real.sin x = x * sincRad x` for `|x| ≤ 1`. -/
def ballSinSmall17 (a : Ball) : Ball :=
  a.mul (ballSincRadSmall17 a)

theorem mem_ballCosSmall17 {x : ℝ} {a : Ball} (ha : x ∈ a) (hx : |x| ≤ 1) :
    Real.cos x ∈ ballCosSmall17 a := by
  have hneg : -(x * x) ∈ (a.mul a).neg := Ball.mem_neg (Ball.mem_mul ha ha)
  have hhorner := Ball.mem_horner (n := 17) (t := fun _ => (1 : ℝ))
    (d := fun i => (i.mul 2).succ.mul (i.mul 2).succ.succ) hneg (fun _ _ => Ball.mem_one)
  have hsum : (∑ k ∈ range 17, (1 : ℝ) * (-(x * x)) ^ k /
      ∏ i ∈ range k, (((i.mul 2).succ.mul (i.mul 2).succ.succ : ℕ) : ℝ)) = cosTaylor 17 x := by
    unfold cosTaylor
    refine Finset.sum_congr rfl fun k _ => ?_
    have hprod : (∏ i ∈ range k, (((i.mul 2).succ.mul (i.mul 2).succ.succ : ℕ) : ℝ)) =
        ((2 * k).factorial : ℝ) := by
      have : (fun i : ℕ => (((i.mul 2).succ.mul (i.mul 2).succ.succ : ℕ) : ℝ)) =
          (fun i : ℕ => ((2 * i + 1) * (2 * i + 2) : ℝ)) := by
        funext i; simp only [Nat.mul_eq, Nat.succ_eq_add_one]; push_cast; ring
      rw [this, prod_even_fact]
    rw [hprod, one_mul, ← sq, neg_eq_neg_one_mul, mul_pow, ← pow_mul]
  refine Ball.mem_widen (Ball.mem_congr hhorner hsum) ?_
  have hrem := abs_cos_sub_cosTaylor_le 17 x
  have hpow : |x| ^ 34 ≤ 1 := by
    calc |x| ^ 34 ≤ (1 : ℝ) ^ 34 := pow_le_pow_left₀ (abs_nonneg x) hx 34
      _ = 1 := one_pow 34
  have hU := U_pos
  calc |Real.cos x - cosTaylor 17 x| * (U : ℝ)
      ≤ (|x| ^ 34 / ((34).factorial : ℝ)) * (U : ℝ) := by gcongr
    _ ≤ (1 / ((34).factorial : ℝ)) * (U : ℝ) := by gcongr
    _ ≤ (2 : ℕ) := by norm_num [U, Nat.factorial]

theorem mem_ballSincRadSmall17 {x : ℝ} {a : Ball} (ha : x ∈ a) (hx : |x| ≤ 1) :
    sincRad x ∈ ballSincRadSmall17 a := by
  have hneg : -(x * x) ∈ (a.mul a).neg := Ball.mem_neg (Ball.mem_mul ha ha)
  have hhorner := Ball.mem_horner (n := 17) (t := fun _ => (1 : ℝ))
    (d := fun i => (i.mul 2).succ.succ.mul (i.mul 2).succ.succ.succ) hneg (fun _ _ => Ball.mem_one)
  have hsum : (∑ k ∈ range 17, (1 : ℝ) * (-(x * x)) ^ k /
      ∏ i ∈ range k, (((i.mul 2).succ.succ.mul (i.mul 2).succ.succ.succ : ℕ) : ℝ)) =
      sincRadTaylor 17 x := by
    unfold sincRadTaylor
    refine Finset.sum_congr rfl fun k _ => ?_
    have hprod : (∏ i ∈ range k, (((i.mul 2).succ.succ.mul (i.mul 2).succ.succ.succ : ℕ) : ℝ)) =
        ((2 * k + 1).factorial : ℝ) := by
      have : (fun i : ℕ => (((i.mul 2).succ.succ.mul (i.mul 2).succ.succ.succ : ℕ) : ℝ)) =
          (fun i : ℕ => ((2 * i + 2) * (2 * i + 3) : ℝ)) := by
        funext i; simp only [Nat.mul_eq, Nat.succ_eq_add_one]; push_cast; ring
      rw [this, prod_odd_fact]
    rw [hprod, one_mul, ← sq, neg_eq_neg_one_mul, mul_pow, ← pow_mul]
  refine Ball.mem_widen (Ball.mem_congr hhorner hsum) ?_
  have hrem := abs_sincRad_sub_taylor_le 17 x
  have hpow : |x| ^ 34 ≤ 1 := by
    calc |x| ^ 34 ≤ (1 : ℝ) ^ 34 := pow_le_pow_left₀ (abs_nonneg x) hx 34
      _ = 1 := one_pow 34
  have hU := U_pos
  calc |sincRad x - sincRadTaylor 17 x| * (U : ℝ)
      ≤ (|x| ^ 34 / ((35).factorial : ℝ)) * (U : ℝ) := by gcongr
    _ ≤ (1 / ((35).factorial : ℝ)) * (U : ℝ) := by gcongr
    _ ≤ (1 : ℕ) := by norm_num [U, Nat.factorial]

theorem mem_ballSinSmall17 {x : ℝ} {a : Ball} (ha : x ∈ a) (hx : |x| ≤ 1) :
    Real.sin x ∈ ballSinSmall17 a := by
  have h := Ball.mem_mul ha (mem_ballSincRadSmall17 ha hx)
  refine Ball.mem_congr h ?_
  by_cases h0 : x = 0
  · simp [h0, sincRad]
  · simp [sincRad, h0, mul_div_cancel₀]

end BallTrigSmall

/-! ## Section 3: Full-Range `ballSinCos`, `ballSin`, `ballCos`, `ballSincRad`, `ballNormSinc` -/

section BallTrigFull

/-- Fuel-bounded recursive angle-halving + double-angle enclosure of `(Real.sin x, Real.cos x)`.
For `|x| ≤ 1` uses `ballSinSmall17` / `ballCosSmall17` directly (zero recursion); for wider balls
halves `x / 2` and reconstructs via `sin(2θ) = 2 sin θ cos θ`, `cos(2θ) = 2 cos² θ - 1`; falls back
to the sound unit enclosure `[-1, 1]` (`mk 0 U`) when fuel is exhausted. -/
def ballSinCosAux : ℕ → Ball → Ball × Ball
  | 0, _ => (Ball.mk 0 U, Ball.mk 0 U)
  | fuel + 1, b =>
    match b with
    | .top => (Ball.mk 0 U, Ball.mk 0 U)
    | .mk m r =>
      bif (m.natAbs.add r).ble U then
        (ballSinSmall17 (Ball.mk m r), ballCosSmall17 (Ball.mk m r))
      else
        let p := ballSinCosAux fuel ((Ball.mk m r).divNat 2)
        ((p.1.mul p.2).mulNat 2, ((p.2.mul p.2).mulNat 2).sub Ball.one)

private lemma unit_ball_mem_of_abs_le_one {x : ℝ} (h : |x| ≤ 1) : x ∈ Ball.mk 0 U := by
  simp only [Ball.mem_mk, Int.cast_zero, sub_zero]
  rw [abs_mul, abs_of_pos U_pos]
  simpa using mul_le_mul_of_nonneg_right h U_pos.le

theorem mem_ballSinCosAux (fuel : ℕ) {x : ℝ} {b : Ball} (hb : x ∈ b) :
    Real.sin x ∈ (ballSinCosAux fuel b).1 ∧ Real.cos x ∈ (ballSinCosAux fuel b).2 := by
  induction fuel generalizing x b with
  | zero =>
    exact ⟨unit_ball_mem_of_abs_le_one (Real.abs_sin_le_one x),
      unit_ball_mem_of_abs_le_one (Real.abs_cos_le_one x)⟩
  | succ fuel ih =>
    cases b with
    | top =>
      exact ⟨unit_ball_mem_of_abs_le_one (Real.abs_sin_le_one x),
        unit_ball_mem_of_abs_le_one (Real.abs_cos_le_one x)⟩
    | mk m r =>
      simp only [ballSinCosAux]
      cases htest : (m.natAbs.add r).ble U with
      | true =>
        simp only [Bool.cond_true]
        have hxU : |x| * (U : ℝ) ≤ (U : ℝ) := Ball.abs_mul_le_of_ble hb htest
        have hx1 : |x| ≤ 1 := by nlinarith [U_pos]
        exact ⟨mem_ballSinSmall17 hb hx1, mem_ballCosSmall17 hb hx1⟩
      | false =>
        simp only [Bool.cond_false]
        have hhalf : x / 2 ∈ (Ball.mk m r).divNat 2 := by simpa using Ball.mem_divNat hb 2
        have ⟨hs, hc⟩ := ih hhalf
        refine ⟨Ball.mem_congr (Ball.mem_mulNat (Ball.mem_mul hs hc) 2) ?_,
          Ball.mem_congr (Ball.mem_sub (Ball.mem_mulNat (Ball.mem_mul hc hc) 2) Ball.mem_one) ?_⟩
        · have h2 := Real.sin_two_mul (x / 2)
          rw [show 2 * (x / 2) = x by ring] at h2; push_cast; linarith
        · have h2 := Real.cos_two_mul (x / 2)
          rw [show 2 * (x / 2) = x by ring] at h2; push_cast; linarith

/-- Quarter-turn rotation of `(sin r, cos r)` by `q * (π / 2)` according to `q % 4`. -/
def rotateQuad (q : ℤ) (sc : Ball × Ball) : Ball × Ball :=
  match q.emod 4 with
  | 0 => sc
  | 1 => (sc.2, sc.1.neg)
  | 2 => (sc.1.neg, sc.2.neg)
  | _ => (sc.2.neg, sc.1)

/-- Full-range in-kernel 128-bit `Ball` enclosure of `(Real.sin x, Real.cos x)`.
Uses exact integer range reduction `x = q * (π/2) + r` (`q = round(x / (π/2))`) followed by
`ballSinCosAux 10 r` and quarter-turn rotation. -/
def ballSinCos (a : Ball) : Ball × Ball :=
  match a with
  | .top => (Ball.mk 0 U, Ball.mk 0 U)
  | .mk m r =>
    let q : ℤ := ((m.mul 2).add (.ofNat halfPiMidNat)).ediv (.ofNat (halfPiMidNat.mul 2))
    let rem : Ball := (Ball.mk m r).sub (ballMulInt ballHalfPi q)
    rotateQuad q (ballSinCosAux 10 rem)

/-- Full-range in-kernel 128-bit `Ball` enclosure of `Real.sin x`. -/
def ballSin (a : Ball) : Ball := (ballSinCos a).1

/-- Full-range in-kernel 128-bit `Ball` enclosure of `Real.cos x`. -/
def ballCos (a : Ball) : Ball := (ballSinCos a).2

private lemma sin_cos_add_int_mul_half_pi (r : ℝ) (q : ℤ) :
    (q.emod 4 = 0 → Real.sin (r + (q : ℝ) * (Real.pi / 2)) = Real.sin r ∧
      Real.cos (r + (q : ℝ) * (Real.pi / 2)) = Real.cos r) ∧
    (q.emod 4 = 1 → Real.sin (r + (q : ℝ) * (Real.pi / 2)) = Real.cos r ∧
      Real.cos (r + (q : ℝ) * (Real.pi / 2)) = -Real.sin r) ∧
    (q.emod 4 = 2 → Real.sin (r + (q : ℝ) * (Real.pi / 2)) = -Real.sin r ∧
      Real.cos (r + (q : ℝ) * (Real.pi / 2)) = -Real.cos r) ∧
    (q.emod 4 = 3 → Real.sin (r + (q : ℝ) * (Real.pi / 2)) = -Real.cos r ∧
      Real.cos (r + (q : ℝ) * (Real.pi / 2)) = Real.sin r) := by
  have hdiv : q = 4 * (q / 4) + q % 4 := by omega
  have hcast : (q : ℝ) = 4 * ((q / 4 : ℤ) : ℝ) + ((q % 4 : ℤ) : ℝ) := by exact_mod_cast hdiv
  have hshift : ∀ rem : ℝ,
      r + (4 * ((q / 4 : ℤ) : ℝ) + rem) * (Real.pi / 2) =
        (r + rem * (Real.pi / 2)) + ((q / 4 : ℤ) : ℝ) * (2 * Real.pi) := by
    intro rem; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h0
    have h0' : (q % 4 : ℤ) = 0 := h0
    rw [hcast, h0', Int.cast_zero, hshift 0, Real.sin_add_int_mul_two_pi,
      Real.cos_add_int_mul_two_pi]
    simp
  · intro h1
    have h1' : (q % 4 : ℤ) = 1 := h1
    rw [hcast, h1', Int.cast_one, hshift 1, Real.sin_add_int_mul_two_pi,
      Real.cos_add_int_mul_two_pi, one_mul, Real.sin_add_pi_div_two, Real.cos_add_pi_div_two]
    exact ⟨rfl, rfl⟩
  · intro h2
    have h2' : (q % 4 : ℤ) = 2 := h2
    rw [hcast, h2', Int.cast_ofNat, hshift 2, Real.sin_add_int_mul_two_pi,
      Real.cos_add_int_mul_two_pi]
    have hp : (2 : ℝ) * (Real.pi / 2) = Real.pi := by ring
    rw [hp, Real.sin_add_pi, Real.cos_add_pi]
    exact ⟨rfl, rfl⟩
  · intro h3
    have h3' : (q % 4 : ℤ) = 3 := h3
    rw [hcast, h3', Int.cast_ofNat, hshift 3, Real.sin_add_int_mul_two_pi,
      Real.cos_add_int_mul_two_pi]
    have hp : r + 3 * (Real.pi / 2) = (r + Real.pi / 2) + Real.pi := by ring
    rw [hp, Real.sin_add_pi, Real.cos_add_pi, Real.sin_add_pi_div_two, Real.cos_add_pi_div_two,
      neg_neg]
    exact ⟨rfl, rfl⟩

/-- **Main Soundness Theorem for `ballSinCos`:**
For any real `x ∈ a`, `Real.sin x ∈ (ballSinCos a).1` and `Real.cos x ∈ (ballSinCos a).2`. -/
theorem mem_ballSinCos {x : ℝ} {a : Ball} (ha : x ∈ a) :
    Real.sin x ∈ (ballSinCos a).1 ∧ Real.cos x ∈ (ballSinCos a).2 := by
  cases a with
  | top =>
    exact ⟨unit_ball_mem_of_abs_le_one (Real.abs_sin_le_one x),
      unit_ball_mem_of_abs_le_one (Real.abs_cos_le_one x)⟩
  | mk m r =>
    simp only [ballSinCos]
    set q : ℤ := ((m.mul 2).add (.ofNat halfPiMidNat)).ediv (.ofNat (halfPiMidNat.mul 2))
    set rv : ℝ := x - (Real.pi / 2) * (q : ℝ)
    have hrem : rv ∈ (Ball.mk m r).sub (ballMulInt ballHalfPi q) :=
      Ball.mem_sub ha (mem_ballMulInt mem_ballHalfPi q)
    have ⟨hs, hc⟩ := mem_ballSinCosAux 10 hrem
    have hx_eq : x = rv + (q : ℝ) * (Real.pi / 2) := by simp only [rv]; ring
    have hquad := sin_cos_add_int_mul_half_pi rv q
    have hmod_ge : 0 ≤ q.emod 4 := Int.emod_nonneg q (by decide)
    have hmod_lt : q.emod 4 < 4 := Int.emod_lt_of_pos q (by decide)
    rw [hx_eq]
    have hcases : q.emod 4 = 0 ∨ q.emod 4 = 1 ∨ q.emod 4 = 2 ∨ q.emod 4 = 3 := by omega
    rcases hcases with h0 | h1 | h2 | h3
    · simp only [rotateQuad, h0]
      rw [(hquad.1 h0).1, (hquad.1 h0).2]
      exact ⟨hs, hc⟩
    · simp only [rotateQuad, h1]
      rw [(hquad.2.1 h1).1, (hquad.2.1 h1).2]
      exact ⟨hc, Ball.mem_neg hs⟩
    · simp only [rotateQuad, h2]
      rw [(hquad.2.2.1 h2).1, (hquad.2.2.1 h2).2]
      exact ⟨Ball.mem_neg hs, Ball.mem_neg hc⟩
    · simp only [rotateQuad, h3]
      rw [(hquad.2.2.2 h3).1, (hquad.2.2.2 h3).2]
      exact ⟨Ball.mem_neg hc, hs⟩

theorem mem_ballSin {x : ℝ} {a : Ball} (ha : x ∈ a) : Real.sin x ∈ ballSin a :=
  (mem_ballSinCos ha).1

theorem mem_ballCos {x : ℝ} {a : Ball} (ha : x ∈ a) : Real.cos x ∈ ballCos a :=
  (mem_ballSinCos ha).2

/-- Full-range in-kernel 128-bit `Ball` enclosure of `sincRad x = sin x / x`
(removable-singularity Taylor series on `|x| ≤ 1`, direct `ballSin a / a` away from `0`). -/
def ballSincRad (a : Ball) : Ball :=
  match a with
  | .top => Ball.mk 0 U
  | .mk m r =>
    bif (m.natAbs.add r).ble U then
      ballSincRadSmall17 (Ball.mk m r)
    else if (Ball.zero.lt (Ball.mk m r)) then
      (ballSin (Ball.mk m r)).div (Ball.mk m r)
    else if ((Ball.mk m r).lt Ball.zero) then
      ((ballSin (Ball.mk m r)).div (Ball.mk m r).neg).neg
    else
      Ball.mk 0 U

/-- Full-range in-kernel 128-bit `Ball` enclosure of `normSinc x = sin (π x) / (π x)`. -/
def ballNormSinc (a : Ball) : Ball :=
  ballSincRad (Ball.pi.mul a)

private lemma abs_sincRad_le_one (x : ℝ) : |sincRad x| ≤ 1 := by
  by_cases h0 : x = 0
  · simp [sincRad, h0]
  · simp only [sincRad, h0, ↓reduceIte, abs_div]
    exact (div_le_one (abs_pos.mpr h0)).mpr Real.abs_sin_le_abs

theorem mem_ballSincRad {x : ℝ} {a : Ball} (ha : x ∈ a) : sincRad x ∈ ballSincRad a := by
  have hfallback : sincRad x ∈ Ball.mk 0 U := unit_ball_mem_of_abs_le_one (abs_sincRad_le_one x)
  cases a with
  | top => exact hfallback
  | mk m r =>
    simp only [ballSincRad]
    cases htest : (m.natAbs.add r).ble U with
    | true =>
      simp only [Bool.cond_true]
      have hxU : |x| * (U : ℝ) ≤ (U : ℝ) := Ball.abs_mul_le_of_ble ha htest
      have hx1 : |x| ≤ 1 := by nlinarith [U_pos]
      exact mem_ballSincRadSmall17 ha hx1
    | false =>
      simp only [Bool.cond_false]
      split_ifs with hpos hneg
      · have hxpos : 0 < x := Ball.lt_of_lt Ball.mem_zero ha hpos
        have hne : x ≠ 0 := hxpos.ne'
        simpa [sincRad, hne] using Ball.mem_div (mem_ballSin ha) ha
      · have hxneg : x < 0 := Ball.lt_of_lt ha Ball.mem_zero hneg
        have hne : x ≠ 0 := hxneg.ne
        refine Ball.mem_congr (Ball.mem_neg (Ball.mem_div (mem_ballSin ha) (Ball.mem_neg ha))) ?_
        simp only [sincRad, hne, ↓reduceIte]
        ring
      · exact hfallback

theorem mem_ballNormSinc {x : ℝ} {a : Ball} (ha : x ∈ a) : normSinc x ∈ ballNormSinc a :=
  mem_ballSincRad (Ball.mem_mul Ball.mem_pi ha)

/-- Convenience helper: certify `x ≤ q` from `x ∈ b` and a decidable `Ball` upper-bound check. -/
def ballLeRat (b : Ball) (q : ℚ) : Bool :=
  match b with
  | .top => false
  | .mk m r => decide (((m.add (.ofNat r)).mul (.ofNat q.den)) ≤ q.num.mul (.ofNat U))

/-- Convenience helper: certify `q ≤ x` from `x ∈ b` and a decidable `Ball` lower-bound check. -/
def ballGeRat (b : Ball) (q : ℚ) : Bool :=
  match b with
  | .top => false
  | .mk m r => decide (q.num.mul (.ofNat U) ≤ ((m.sub (.ofNat r)).mul (.ofNat q.den)))

theorem le_rat_of_ballLeRat {x : ℝ} {b : Ball} {q : ℚ} (hx : x ∈ b)
    (h : ballLeRat b q = true) : x ≤ (q : ℝ) := by
  cases b with
  | top => cases h
  | mk m r =>
    simp only [ballLeRat, decide_eq_true_eq] at h
    have hreal : (((m.add (.ofNat r)).mul (.ofNat q.den) : ℤ) : ℝ) ≤
        ((q.num.mul (.ofNat U) : ℤ) : ℝ) := by exact_mod_cast h
    have hcast1 : (((m.add (.ofNat r)).mul (.ofNat q.den) : ℤ) : ℝ) =
        ((m : ℝ) + (r : ℝ)) * (q.den : ℝ) := by
      change ((((m + (r : ℤ)) * (q.den : ℤ) : ℤ) : ℝ)) = _; push_cast; ring
    have hcast2 : ((q.num.mul (.ofNat U) : ℤ) : ℝ) = (q.num : ℝ) * (U : ℝ) := by
      change (((q.num * (U : ℤ) : ℤ) : ℝ)) = _; push_cast; ring
    rw [hcast1, hcast2] at hreal
    have hxU : x * (U : ℝ) ≤ (m : ℝ) + (r : ℝ) := by linarith [(abs_le.mp (Ball.mem_mk.mp hx)).2]
    have hden : (0 : ℝ) < (q.den : ℝ) := by exact_mod_cast q.pos
    have hU := U_pos
    have hmul : x * (U : ℝ) * (q.den : ℝ) ≤ (q.num : ℝ) * (U : ℝ) := by nlinarith
    have hxq : x * (q.den : ℝ) ≤ (q.num : ℝ) := by nlinarith
    rw [Rat.cast_def, le_div_iff₀ hden]
    exact hxq

theorem rat_le_of_ballGeRat {x : ℝ} {b : Ball} {q : ℚ} (hx : x ∈ b)
    (h : ballGeRat b q = true) : (q : ℝ) ≤ x := by
  have hle : ballLeRat b.neg (-q) = true := by
    cases b with
    | top => cases h
    | mk m r =>
      simp only [ballGeRat, ballLeRat, Ball.neg, Ball.on, Ball.force_eq, decide_eq_true_eq] at h ⊢
      have hnum : (-q).num = -q.num := Rat.neg_num q
      have hden : (-q).den = q.den := Rat.neg_den q
      rw [hnum, hden]
      change (-m + (r : ℤ)) * (q.den : ℤ) ≤ -q.num * (U : ℤ)
      have h' : q.num * (U : ℤ) ≤ (m - (r : ℤ)) * (q.den : ℤ) := h
      linarith
  have h1 := le_rat_of_ballLeRat (Ball.mem_neg hx) hle
  push_cast at h1
  linarith

end BallTrigFull

/-! ## Section 4: Concrete Non-Vacuity Witnesses (High-Precision In-Kernel `sin`/`cos`/`sinc`) -/

/-- Witness 1: High-precision in-kernel 128-bit enclosures of `Real.sin (1/4)`, `Real.cos (1/4)`,
`Real.sin 1`, and `Real.cos 1` certified purely via `decide +kernel`. -/
example :
    (247403959254 / 1000000000000 : ℝ) ≤ Real.sin (1 / 4)
      ∧ Real.sin (1 / 4) ≤ (247403959255 / 1000000000000 : ℝ)
      ∧ (968912421710 / 1000000000000 : ℝ) ≤ Real.cos (1 / 4)
      ∧ Real.cos (1 / 4) ≤ (968912421711 / 1000000000000 : ℝ)
      ∧ (841470984807 / 1000000000000 : ℝ) ≤ Real.sin 1
      ∧ Real.sin 1 ≤ (841470984808 / 1000000000000 : ℝ)
      ∧ (540302305868 / 1000000000000 : ℝ) ≤ Real.cos 1
      ∧ Real.cos 1 ≤ (540302305869 / 1000000000000 : ℝ) := by
  have hq : (1 / 4 : ℝ) ∈ Ball.ofRat (1 / 4) := by
    simpa [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using Ball.mem_ofRat (1 / 4)
  exact ⟨by simpa [Rat.cast_div, Rat.cast_ofNat] using
      rat_le_of_ballGeRat (mem_ballSin hq) (q := 247403959254 / 1000000000000) (by decide +kernel),
    by simpa [Rat.cast_div, Rat.cast_ofNat] using
      le_rat_of_ballLeRat (mem_ballSin hq) (q := 247403959255 / 1000000000000) (by decide +kernel),
    by simpa [Rat.cast_div, Rat.cast_ofNat] using
      rat_le_of_ballGeRat (mem_ballCos hq) (q := 968912421710 / 1000000000000) (by decide +kernel),
    by simpa [Rat.cast_div, Rat.cast_ofNat] using
      le_rat_of_ballLeRat (mem_ballCos hq) (q := 968912421711 / 1000000000000) (by decide +kernel),
    by simpa [Rat.cast_div, Rat.cast_ofNat] using
      rat_le_of_ballGeRat (mem_ballSin Ball.mem_one) (q := 841470984807 / 1000000000000) (by decide +kernel),
    by simpa [Rat.cast_div, Rat.cast_ofNat] using
      le_rat_of_ballLeRat (mem_ballSin Ball.mem_one) (q := 841470984808 / 1000000000000) (by decide +kernel),
    by simpa [Rat.cast_div, Rat.cast_ofNat] using
      rat_le_of_ballGeRat (mem_ballCos Ball.mem_one) (q := 540302305868 / 1000000000000) (by decide +kernel),
    by simpa [Rat.cast_div, Rat.cast_ofNat] using
      le_rat_of_ballLeRat (mem_ballCos Ball.mem_one) (q := 540302305869 / 1000000000000) (by decide +kernel)⟩

/-- Witness 2: Full-range reduction (`Real.sin 10`, `Real.cos 10`) and removable-singularity
`normSinc` enclosures at `0`, `1/2`, and `-3/2` certified in-kernel. -/
example :
    (-544021110890 / 1000000000000 : ℝ) ≤ Real.sin 10
      ∧ Real.sin 10 ≤ (-544021110888 / 1000000000000 : ℝ)
      ∧ (-839071529077 / 1000000000000 : ℝ) ≤ Real.cos 10
      ∧ Real.cos 10 ≤ (-839071529076 / 1000000000000 : ℝ)
      ∧ (999999999999 / 1000000000000 : ℝ) ≤ normSinc 0
      ∧ (636619772367 / 1000000000000 : ℝ) ≤ normSinc (1 / 2)
      ∧ normSinc (1 / 2) ≤ (636619772368 / 1000000000000 : ℝ)
      ∧ (-212206590790 / 1000000000000 : ℝ) ≤ normSinc (-3 / 2)
      ∧ normSinc (-3 / 2) ≤ (-212206590789 / 1000000000000 : ℝ) := by
  have h10 : (10 : ℝ) ∈ Ball.ofNat 10 := by simpa using Ball.mem_ofNat 10
  have hhalf : (1 / 2 : ℝ) ∈ Ball.ofRat (1 / 2) := by
    simpa [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using Ball.mem_ofRat (1 / 2)
  have hm32 : (-3 / 2 : ℝ) ∈ Ball.ofRat (-3 / 2) := by
    simpa [Rat.cast_div, Rat.cast_neg, Rat.cast_ofNat] using Ball.mem_ofRat (-3 / 2)
  exact ⟨by simpa [Rat.cast_div, Rat.cast_neg, Rat.cast_ofNat] using
      rat_le_of_ballGeRat (mem_ballSin h10) (q := -544021110890 / 1000000000000) (by decide +kernel),
    by simpa [Rat.cast_div, Rat.cast_neg, Rat.cast_ofNat] using
      le_rat_of_ballLeRat (mem_ballSin h10) (q := -544021110888 / 1000000000000) (by decide +kernel),
    by simpa [Rat.cast_div, Rat.cast_neg, Rat.cast_ofNat] using
      rat_le_of_ballGeRat (mem_ballCos h10) (q := -839071529077 / 1000000000000) (by decide +kernel),
    by simpa [Rat.cast_div, Rat.cast_neg, Rat.cast_ofNat] using
      le_rat_of_ballLeRat (mem_ballCos h10) (q := -839071529076 / 1000000000000) (by decide +kernel),
    by simpa [Rat.cast_div, Rat.cast_ofNat] using
      rat_le_of_ballGeRat (mem_ballNormSinc Ball.mem_zero) (q := 999999999999 / 1000000000000) (by decide +kernel),
    by simpa [Rat.cast_div, Rat.cast_ofNat] using
      rat_le_of_ballGeRat (mem_ballNormSinc hhalf) (q := 636619772367 / 1000000000000) (by decide +kernel),
    by simpa [Rat.cast_div, Rat.cast_ofNat] using
      le_rat_of_ballLeRat (mem_ballNormSinc hhalf) (q := 636619772368 / 1000000000000) (by decide +kernel),
    by simpa [Rat.cast_div, Rat.cast_neg, Rat.cast_ofNat] using
      rat_le_of_ballGeRat (mem_ballNormSinc hm32) (q := -212206590790 / 1000000000000) (by decide +kernel),
    by simpa [Rat.cast_div, Rat.cast_neg, Rat.cast_ofNat] using
      le_rat_of_ballLeRat (mem_ballNormSinc hm32) (q := -212206590789 / 1000000000000) (by decide +kernel)⟩

end Foundations.LibD
