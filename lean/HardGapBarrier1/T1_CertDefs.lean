/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import HardGapBarrier1.T1_Defs

/-!
# Rational LP and Subharmonic-Disk Exponent Core Definitions (`T1_CertDefs`)

Proof-free definitions for the `λ = 1` Subharmonic Disk rational LP, the bounded Hölder
exponent `diskHolderP`, and the discrete `L¹([0, 1])` block-phase rational LP models.
-/

set_option autoImplicit false

open scoped BigOperators

namespace HardGapBarrier1

/-- Exact rational LP constraints for the Subharmonic Disk exponent at `λ = 1`
on the 6-point rational grid `p ∈ {1, 5/4, 7/5, 17/12, 3/2, 2}`. -/
def SubharmonicDiskLam1Feasible (z th : ℚ) : Prop :=
  0 ≤ th ∧ th ≤ 1 ∧
  z ≤ 0 ∧
  z - (1 / 40 : ℚ) * th ≤ -(1 / 10 : ℚ) ∧
  z - (2 / 35 : ℚ) * th ≤ -(1 / 7 : ℚ) ∧
  z - (25 / 408 : ℚ) * th ≤ -(5 / 34 : ℚ) ∧
  z - (1 / 12 : ℚ) * th ≤ -(1 / 6 : ℚ) ∧
  z - (1 / 4 : ℚ) * th ≤ -(1 / 4 : ℚ)

noncomputable section

/-- Optimal bounded Hölder exponent `p(λ) = min(2, √(1 + λ)) ∈ (1, 2]` for `λ > 0`. -/
def diskHolderP (lam : ℝ) : ℝ :=
  min 2 (Real.sqrt (1 + lam))

end

/-- Exact 3-decimal rational cosine table `round(1000 * cos(π r / 8)) / 1000` (periodic mod 16). -/
def cos8Rat (r : ℕ) : ℚ :=
  match r % 16 with
  | 0 => 1
  | 1 | 15 => 924 / 1000
  | 2 | 14 => 707 / 1000
  | 3 | 13 => 383 / 1000
  | 4 | 12 => 0
  | 5 | 11 => -(383 / 1000)
  | 6 | 10 => -(707 / 1000)
  | 7 | 9 => -(924 / 1000)
  | _ => -1

/-- Trapezoidal cosine-transform weights `wt_k = [1, 2, 2, 2, 2, 2, 2, 2, 1]`. -/
def wtK (k : Fin 9) : ℚ :=
  if k.1 = 0 ∨ k.1 = 8 then 1 else 2

/-- Trapezoidal `L¹([0, 1])` quadrature weights `wt_int = [1/8, ..., 1/8, 1/16]`. -/
def wtInt (m : Fin 8) : ℚ :=
  if m.1 = 7 then 1 / 16 else 1 / 8

/-- Fejér ramp `min(k / (2 M), 1)` at `M = 2`. -/
def fejerFrac2 (k : Fin 9) : ℚ :=
  min ((k.1 : ℚ) / 4) 1

/-- Discrete `L¹` operator matrix row `rowY(v, m, k) = wtK(k) * cos8Rat((m+1)*k) * (1 - v_m * fr_k)`. -/
def rowY (v : Fin 8 → ℚ) (m : Fin 8) (k : Fin 9) : ℚ :=
  cos8Rat ((m.1 + 1) * k.1) * wtK k * (1 - v m * fejerFrac2 k)

/-- Primal feasibility for the `n_lat = 8, M = 2` discrete `L¹` LP. -/
def DiscreteL1LPFeasible (v : Fin 8 → ℚ) (p : Fin 9 → ℚ) (e : Fin 8 → ℚ) : Prop :=
  1 ≤ p 0 ∧
  (∀ k : Fin 9, 0 ≤ p k) ∧
  (∀ m : Fin 8, 0 ≤ e m) ∧
  (∑ k : Fin 9, wtK k * p k = 8) ∧
  (∀ m : Fin 8, (∑ k : Fin 9, rowY v m k * p k) - (((m.1 + 1 : ℕ) : ℚ) / 8) ≤ e m)

/-- Two-point `BH(0.25)` variance profile `round(1000 * sin²(π m / 32)) / 1000`. -/
def bh025Profile : Fin 8 → ℚ
  | ⟨0, _⟩ => 1 / 100
  | ⟨1, _⟩ => 19 / 500
  | ⟨2, _⟩ => 21 / 250
  | ⟨3, _⟩ => 73 / 500
  | ⟨4, _⟩ => 111 / 500
  | ⟨5, _⟩ => 309 / 1000
  | ⟨6, _⟩ => 201 / 500
  | ⟨7, _⟩ => 1 / 2

/-- Three-point `Sym3(0.50)` variance profile `round(1000 * (1 - (1/2 + (1/2) cos(π m / 16))²)) / 1000`. -/
def sym3050Profile : Fin 8 → ℚ
  | ⟨0, _⟩ => 19 / 1000
  | ⟨1, _⟩ => 3 / 40
  | ⟨2, _⟩ => 161 / 1000
  | ⟨3, _⟩ => 271 / 1000
  | ⟨4, _⟩ => 79 / 200
  | ⟨5, _⟩ => 261 / 500
  | ⟨6, _⟩ => 643 / 1000
  | ⟨7, _⟩ => 3 / 4

end HardGapBarrier1
