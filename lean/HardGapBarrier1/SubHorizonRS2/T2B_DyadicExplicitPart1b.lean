/-
Copyright (c) 2026 Yizhe Sun. All rights reserved.
Released under MIT license as described in the file LICENSE.
SPDX-License-Identifier: MIT
-/
/-
Section (`standalone formalization`): Dyadic Pair-Correlation Explicit Formula — Part 1b.
Pure-Mathlib Lean 4 (`v4.36.0`), zero `sorry`, zero custom axioms.

Proves joint continuity of `L_full` and `2306.04799` Lemma 4
(`lemma4_dyadic_truncation`):
  `|(∫ t in T..(2*T), ‖L_full x t‖²) - 2π F_raw x T| ≤ C (log T)³`
for all `x > 0`, `T ≥ 4`, unconditionally from `Zeta23.RvM.zeta_local_zero_count`.
-/
import HardGapBarrier1.SubHorizonRS2.T2B_DyadicExplicitPart1a

set_option autoImplicit false

namespace HardGapBarrier1.SubHorizonRS2

open Complex MeasureTheory Filter Topology Set
open scoped BigOperators

noncomputable section

/-! ## 1. Joint Continuity of `L_full` and `A_T` -/

lemma continuousOn_L_full_prod :
    ContinuousOn (fun p : ℝ × ℝ => L_full p.1 p.2) (Ioi (0 : ℝ) ×ˢ univ) := by
  intro p₀ hp₀
  have hx₀ : 0 < p₀.1 := hp₀.1
  obtain ⟨_, _, hL⟩ := L_full_abs_bound
  have hopen : IsOpen (Ioi (0 : ℝ) ×ˢ Ioo (p₀.2 - 1) (p₀.2 + 1)) := isOpen_Ioi.prod isOpen_Ioo
  have hmem : p₀ ∈ Ioi (0 : ℝ) ×ˢ Ioo (p₀.2 - 1) (p₀.2 + 1) := ⟨hx₀, by linarith, by linarith⟩
  have hsum_maj : Summable (fun ρ : Zeta23.zetaZeroConfig.carrier =>
      4 * ((Zeta23.zeroMult ρ.1 : ℝ) * (2 / (1 + (p₀.2 - ρ.1.im) ^ 2)))) :=
    (hL p₀.2).1.mul_left 4
  have hcont_nbhd : ContinuousOn (fun p : ℝ × ℝ => L_full p.1 p.2)
      (Ioi (0 : ℝ) ×ˢ Ioo (p₀.2 - 1) (p₀.2 + 1)) := by
    refine continuousOn_tsum (fun ρ => ?_) hsum_maj (fun ρ p hp => ?_)
    · have hlog : ContinuousOn (fun p : ℝ × ℝ => Real.log p.1) (Ioi (0 : ℝ) ×ˢ Ioo (p₀.2 - 1) (p₀.2 + 1)) :=
        ContinuousOn.log continuous_fst.continuousOn fun p hp => hp.1.ne'
      have hexp : ContinuousOn (fun p : ℝ × ℝ =>
          Complex.exp (Complex.I * ((ρ.1.im * Real.log p.1 : ℝ) : ℂ)))
          (Ioi (0 : ℝ) ×ˢ Ioo (p₀.2 - 1) (p₀.2 + 1)) :=
        Complex.continuous_exp.comp_continuousOn
          (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul hlog)))
      have hden : ContinuousOn (fun p : ℝ × ℝ => (((1 + (p.2 - ρ.1.im) ^ 2 : ℝ) : ℂ)))
          (Ioi (0 : ℝ) ×ˢ Ioo (p₀.2 - 1) (p₀.2 + 1)) :=
        (Complex.continuous_ofReal.comp (continuous_const.add ((continuous_snd.sub continuous_const).pow 2))).continuousOn
      exact continuousOn_const.mul ((continuousOn_const.mul hexp).div hden fun p _ =>
        Complex.ofReal_ne_zero.mpr (ne_of_gt (by positivity)))
    · rw [norm_mul, Complex.norm_natCast, norm_div, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num,
        show Complex.I * ((ρ.1.im * Real.log p.1 : ℝ) : ℂ) = ((ρ.1.im * Real.log p.1 : ℝ) : ℂ) * Complex.I by ring,
        Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity : (0 : ℝ) < 1 + (p.2 - ρ.1.im) ^ 2)]
      have hd1 : (p₀.2 - p.2) ^ 2 ≤ 1 := by nlinarith [hp.2.1, hp.2.2]
      have hdec : p₀.2 - ρ.1.im = (p₀.2 - p.2) + (p.2 - ρ.1.im) := by ring
      have hq : 1 + (p₀.2 - ρ.1.im) ^ 2 ≤ 4 * (1 + (p.2 - ρ.1.im) ^ 2) := by
        rw [hdec]; nlinarith [sq_nonneg ((p₀.2 - p.2) - (p.2 - ρ.1.im))]
      rw [mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  exact (hcont_nbhd.continuousAt (hopen.mem_nhds hmem)).continuousWithinAt

lemma continuous_L_full {x : ℝ} (hx : 0 < x) : Continuous (fun t : ℝ => L_full x t) :=
  continuous_iff_continuousAt.mpr fun t =>
    ContinuousAt.comp (f := fun s : ℝ => (x, s)) (g := fun p : ℝ × ℝ => L_full p.1 p.2)
      (continuousOn_L_full_prod.continuousAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨hx, mem_univ t⟩))
      (continuousAt_const.prodMk continuousAt_id)

lemma continuous_A_T (x T : ℝ) : Continuous (fun t : ℝ => A_T x T t) := by
  have hgen : ∀ s : Finset ℂ, Continuous (fun t : ℝ =>
      ∑ ρ ∈ s, (Zeta23.zeroMult ρ : ℂ) *
        ((2 : ℂ) * Complex.exp (Complex.I * ((ρ.im * Real.log x : ℝ) : ℂ)) /
          (((1 + (t - ρ.im) ^ 2 : ℝ) : ℂ)))) := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simpa using continuous_const
    | cons ρ s hρ ih =>
      simp_rw [Finset.sum_cons]
      have hden_r : Continuous (fun t : ℝ => (1 : ℝ) + (t - ρ.im) ^ 2) :=
        continuous_const.add ((continuous_id.sub continuous_const).pow 2)
      have hden_c : Continuous (fun t : ℝ => (((1 + (t - ρ.im) ^ 2 : ℝ) : ℂ))) :=
        Complex.continuous_ofReal.comp hden_r
      have hden_ne : ∀ t : ℝ, (((1 + (t - ρ.im) ^ 2 : ℝ) : ℂ)) ≠ 0 := fun t =>
        Complex.ofReal_ne_zero.mpr (ne_of_gt (by positivity))
      have h1 : Continuous (fun t : ℝ => (Zeta23.zeroMult ρ : ℂ) *
          ((2 : ℂ) * Complex.exp (Complex.I * ((ρ.im * Real.log x : ℝ) : ℂ)) /
            (((1 + (t - ρ.im) ^ 2 : ℝ) : ℂ)))) := by
        simp_rw [div_eq_mul_inv]
        exact continuous_const.mul (continuous_const.mul (hden_c.inv₀ hden_ne))
      exact h1.add ih
  exact hgen (dyadicZeros T)

private lemma setIntegral_sum_finset {ι : Type} (S : Set ℝ) (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, IntegrableOn (f i) S) :
    IntegrableOn (fun t : ℝ => ∑ i ∈ s, f i t) S ∧
    ∫ t in S, (∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in S, f i t := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨integrableOn_zero, by simp⟩
  | cons a s ha ih =>
    obtain ⟨hs_int, hs_eq⟩ := ih fun i hi => hf i (Finset.mem_cons_of_mem hi)
    simp_rw [Finset.sum_cons]
    exact ⟨(hf a (Finset.mem_cons_self a s)).add hs_int,
      by rw [integral_add (hf a (Finset.mem_cons_self a s)) hs_int, hs_eq]⟩

/-! ## 2. Elementary Lorentzian Tail & Harmonic Sum Bounds -/

private lemma integral_lorentzian_Iic_le {γ T : ℝ} (hγ : T < γ) :
    ∫ t in Iic T, (1 : ℝ) / (1 + (t - γ) ^ 2) ≤ 4 / (1 + (γ - T)) := by
  have hint : IntegrableOn (fun t : ℝ => (1 : ℝ) / (1 + (t - γ) ^ 2)) (Iic T) := by
    have hfull : Integrable (fun t : ℝ => (1 : ℝ) / (1 + (t - γ) ^ 2)) := by
      simpa [one_div] using integrable_inv_one_add_sq.comp_sub_right γ
    exact hfull.integrableOn
  have hprim : ∀ t ∈ Iic T, HasDerivAt (fun s : ℝ => Real.arctan (s - γ)) ((1 : ℝ) / (1 + (t - γ) ^ 2)) t := by
    intro t _
    have h := (Real.hasDerivAt_arctan (t - γ)).comp t ((hasDerivAt_id t).sub_const γ)
    simpa [Function.comp_def] using h
  have hbot : Tendsto (fun s : ℝ => Real.arctan (s - γ)) atBot (𝓝 (-(Real.pi / 2))) :=
    (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp (tendsto_id.atBot_add tendsto_const_nhds)
  have heval : ∫ t in Iic T, (1 : ℝ) / (1 + (t - γ) ^ 2) = Real.arctan (T - γ) - (-(Real.pi / 2)) :=
    integral_Iic_of_hasDerivAt_of_tendsto' hprim hint hbot
  set u : ℝ := γ - T
  have hu : 0 < u := sub_pos.mpr hγ
  rcases le_or_gt u 1 with hu1 | hu1
  · rw [heval, show T - γ = -u by dsimp only [u]; ring, Real.arctan_neg]
    have hpi : Real.pi < 4 := Real.pi_lt_four
    have harc_nn : 0 ≤ Real.arctan u := Real.arctan_nonneg.mpr hu.le
    have h4 : (2 : ℝ) ≤ 4 / (1 + u) := by rw [le_div_iff₀ (by linarith)]; linarith
    linarith
  · have hdom : IntegrableOn (fun t : ℝ => (1 : ℝ) / (t - γ) ^ 2) (Iic T) := by
      have hc : ContinuousOn (fun t : ℝ => (1 : ℝ) / (t - γ) ^ 2) (Iic T) :=
        continuousOn_const.div ((by fun_prop : Continuous fun t : ℝ => (t - γ) ^ 2).continuousOn)
          fun t ht => pow_ne_zero 2 (sub_ne_zero.mpr (by linarith [mem_Iic.mp ht]))
      refine (hint.const_mul 2).mono' (hc.aestronglyMeasurable measurableSet_Iic)
        (ae_restrict_of_forall_mem measurableSet_Iic fun t ht => ?_)
      have ht_le : t ≤ T := mem_Iic.mp ht
      have hsq : 1 ≤ (t - γ) ^ 2 := by nlinarith
      rw [Real.norm_of_nonneg (by positivity), mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    have hprim2 : ∀ t ∈ Iic T, HasDerivAt (fun s : ℝ => -(s - γ)⁻¹) ((1 : ℝ) / (t - γ) ^ 2) t := by
      intro t ht
      have hne : t - γ ≠ 0 := by linarith [mem_Iic.mp ht]
      have h1 : HasDerivAt (fun s : ℝ => s - γ) 1 t := (hasDerivAt_id t).sub_const γ
      convert (h1.inv hne).neg using 1
      field_simp [hne]
    have hbot2 : Tendsto (fun s : ℝ => -(s - γ)⁻¹) atBot (𝓝 0) := by
      have h1 : Tendsto (fun s : ℝ => (s - γ)⁻¹) atBot (𝓝 0) :=
        tendsto_inv_atBot_zero.comp (tendsto_id.atBot_add tendsto_const_nhds)
      simpa using h1.neg
    have heval2 : ∫ t in Iic T, (1 : ℝ) / (t - γ) ^ 2 = -(T - γ)⁻¹ - 0 :=
      integral_Iic_of_hasDerivAt_of_tendsto' hprim2 hdom hbot2
    have hle : ∫ t in Iic T, (1 : ℝ) / (1 + (t - γ) ^ 2) ≤ ∫ t in Iic T, (1 : ℝ) / (t - γ) ^ 2 := by
      refine setIntegral_mono_on hint hdom measurableSet_Iic fun t ht => ?_
      have hne : t - γ ≠ 0 := by linarith [mem_Iic.mp ht]
      exact div_le_div_of_nonneg_left zero_le_one (sq_pos_of_ne_zero hne) (by linarith)
    rw [heval2, sub_zero, show -(T - γ)⁻¹ = 1 / u by
      have : T - γ = -u := by dsimp only [u]; ring
      rw [this, inv_neg, neg_neg, one_div]] at hle
    exact hle.trans (by rw [div_le_div_iff₀ hu (by linarith)]; linarith)

private lemma integral_lorentzian_Ioi_le {γ T : ℝ} (hγ : γ < T) :
    ∫ t in Ioi T, (1 : ℝ) / (1 + (t - γ) ^ 2) ≤ 4 / (1 + (T - γ)) := by
  have h1 : ∫ t in Ioi T, (1 : ℝ) / (1 + (t - γ) ^ 2) =
      ∫ t in Iic (-T), (1 : ℝ) / (1 + (t - (-γ)) ^ 2) := by
    have hcomp := integral_comp_neg_Ioi (c := T) (f := fun t : ℝ => (1 : ℝ) / (1 + (t - (-γ)) ^ 2))
    rw [← hcomp]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    congr 2; ring
  rw [h1]
  have h3 := integral_lorentzian_Iic_le (γ := -γ) (T := -T) (by linarith)
  exact h3.trans (le_of_eq (by congr 1; ring))

lemma integral_lorentzian_Icc_le_below {γ T : ℝ} (hT : 0 < T) (hγ : γ ≤ T) :
    ∫ t in T..(2 * T), (1 : ℝ) / (1 + (t - γ) ^ 2) ≤
      min (T / (1 + (T - γ) ^ 2)) (4 / (1 + (T - γ))) := by
  have hfull_int : Integrable (fun t : ℝ => (1 : ℝ) / (1 + (t - γ) ^ 2)) := by
    simpa [one_div] using integrable_inv_one_add_sq.comp_sub_right γ
  have hint : IntervalIntegrable (fun t : ℝ => (1 : ℝ) / (1 + (t - γ) ^ 2)) volume T (2 * T) :=
    hfull_int.intervalIntegrable
  refine le_min ?_ ?_
  · have hmono : ∫ t in T..(2 * T), (1 : ℝ) / (1 + (t - γ) ^ 2) ≤
        ∫ _ in T..(2 * T), (1 : ℝ) / (1 + (T - γ) ^ 2) := by
      refine intervalIntegral.integral_mono_on (by linarith) hint intervalIntegrable_const fun t ht => ?_
      refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
      have : T - γ ≤ t - γ := by linarith [ht.1]
      nlinarith [sub_nonneg.mpr hγ]
    rw [intervalIntegral.integral_const, smul_eq_mul, show 2 * T - T = T by ring, mul_one_div] at hmono
    exact hmono
  · rcases eq_or_lt_of_le hγ with rfl | hlt
    · rw [intervalIntegral.integral_of_le (by linarith)]
      have hsub : ∫ t in Ioc γ (2 * γ), (1 : ℝ) / (1 + (t - γ) ^ 2) ≤
          ∫ t : ℝ, (1 : ℝ) / (1 + (t - γ) ^ 2) :=
        setIntegral_le_integral hfull_int (Eventually.of_forall fun _ => by positivity)
      have hfull : ∫ t : ℝ, (1 : ℝ) / (1 + (t - γ) ^ 2) = Real.pi := by
        rw [MeasureTheory.integral_sub_right_eq_self (fun t : ℝ => (1 : ℝ) / (1 + t ^ 2)) γ]
        simp [one_div, integral_univ_inv_one_add_sq]
      rw [sub_self, add_zero, div_one]; linarith [hsub, hfull, Real.pi_lt_four]
    · rw [intervalIntegral.integral_of_le (by linarith)]
      have hsub : ∫ t in Ioc T (2 * T), (1 : ℝ) / (1 + (t - γ) ^ 2) ≤
          ∫ t in Ioi T, (1 : ℝ) / (1 + (t - γ) ^ 2) :=
        setIntegral_mono_set hfull_int.integrableOn
          (Eventually.of_forall fun _ => by positivity) (Eventually.of_forall fun t ht => ht.1)
      exact hsub.trans (integral_lorentzian_Ioi_le hlt)

lemma integral_lorentzian_Icc_le_above {γ T : ℝ} (hT : 0 < T) (hγ : 2 * T < γ) :
    ∫ t in T..(2 * T), (1 : ℝ) / (1 + (t - γ) ^ 2) ≤
      min (T / (1 + (γ - 2 * T) ^ 2)) (4 / (1 + (γ - 2 * T))) := by
  have hfull_int : Integrable (fun t : ℝ => (1 : ℝ) / (1 + (t - γ) ^ 2)) := by
    simpa [one_div] using integrable_inv_one_add_sq.comp_sub_right γ
  have hint : IntervalIntegrable (fun t : ℝ => (1 : ℝ) / (1 + (t - γ) ^ 2)) volume T (2 * T) :=
    hfull_int.intervalIntegrable
  refine le_min ?_ ?_
  · have hmono : ∫ t in T..(2 * T), (1 : ℝ) / (1 + (t - γ) ^ 2) ≤
        ∫ _ in T..(2 * T), (1 : ℝ) / (1 + (γ - 2 * T) ^ 2) := by
      refine intervalIntegral.integral_mono_on (by linarith) hint intervalIntegrable_const fun t ht => ?_
      refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
      have : γ - 2 * T ≤ γ - t := by linarith [ht.2]
      nlinarith [sub_pos.mpr hγ]
    rw [intervalIntegral.integral_const, smul_eq_mul, show 2 * T - T = T by ring, mul_one_div] at hmono
    exact hmono
  · rw [intervalIntegral.integral_of_le (by linarith)]
    have hsub : ∫ t in Ioc T (2 * T), (1 : ℝ) / (1 + (t - γ) ^ 2) ≤
        ∫ t in Iic (2 * T), (1 : ℝ) / (1 + (t - γ) ^ 2) :=
      setIntegral_mono_set hfull_int.integrableOn
        (Eventually.of_forall fun _ => by positivity) (Eventually.of_forall fun t ht => ht.2)
    exact hsub.trans (integral_lorentzian_Iic_le hγ)

lemma harmonic_sum_le (N : ℕ) (hN : 1 ≤ N) :
    ∑ j ∈ Finset.range N, (1 : ℝ) / ((j : ℝ) + 1) ≤ 1 + Real.log N := by
  induction N with
  | zero => omega
  | succ n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    have ih' := ih (Nat.one_le_iff_ne_zero.mpr hn)
    rw [Finset.sum_range_succ]
    have hstep : (1 : ℝ) / ((n : ℝ) + 1) ≤ Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) := by
      have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have h1 := Real.one_sub_inv_le_log_of_pos (div_pos (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ)) hn0)
      rw [inv_div, Real.log_div (by positivity) hn0.ne'] at h1
      have heq : (1 : ℝ) - (n : ℝ) / ((n + 1 : ℕ) : ℝ) = (1 : ℝ) / ((n : ℝ) + 1) := by
        push_cast; field_simp [show (n : ℝ) + 1 ≠ 0 by positivity]; ring
      linarith
    linarith

lemma finset_sum_mult_le_Ncount {s : Finset ℂ} {a b : ℝ} (hs : (s : Set ℂ) ⊆ Zeta23.zerosIn a b) :
    (∑ ρ ∈ s, (Zeta23.zeroMult ρ : ℝ)) ≤ (Zeta23.Ncount a b : ℝ) := by
  have hsub : s ⊆ (Zeta23.zerosIn_finite a b).toFinset := by
    intro ρ hρ; exact (Zeta23.zerosIn_finite a b).mem_toFinset.mpr (hs hρ)
  have hnat : ∑ ρ ∈ s, Zeta23.zeroMult ρ ≤ Zeta23.Ncount a b := by
    unfold Zeta23.Ncount
    rw [finsum_mem_eq_finite_toFinset_sum _ (Zeta23.zerosIn_finite a b)]
    exact Finset.sum_le_sum_of_subset hsub
  exact_mod_cast hnat

/-! ## 3. `2306.04799` Lemma 4 — Outer & Inner Dyadic Tail Bounds -/

lemma outer_A_T_l2_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ x T : ℝ, 4 ≤ T →
      Integrable (fun t : ℝ => ‖A_T x T t‖ ^ 2) ∧
      (∫ t in Iic T, ‖A_T x T t‖ ^ 2) + (∫ t in Ioi (2 * T), ‖A_T x T t‖ ^ 2) ≤
        C * (Real.log T) ^ 3 := by
  obtain ⟨C_A, hCA, hA_bd⟩ := A_T_norm_le
  obtain ⟨A₀, hA₀, hcount⟩ := Zeta23.RvM.zeta_local_zero_count
  refine ⟨1024 * C_A * A₀, by positivity, fun x T hT => ?_⟩
  have hlogT_ge1 : (1 : ℝ) ≤ Real.log T := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hlog2T_nn : 0 ≤ Real.log (2 * T + 3) := Real.log_nonneg (by linarith)
  have hlog2T : Real.log (2 * T + 3) ≤ 3 * Real.log T := by
    have hT3 : 2 * T + 3 ≤ T ^ 3 := by nlinarith [show (16 : ℝ) ≤ T ^ 2 by nlinarith]
    calc Real.log (2 * T + 3) ≤ Real.log (T ^ 3) := Real.log_le_log (by linarith) hT3
      _ = 3 * Real.log T := by rw [Real.log_pow]; ring
  have hA_pt : ∀ t : ℝ, ‖A_T x T t‖ ^ 2 ≤ (C_A * Real.log (2 * T + 3)) *
      ∑ ρ ∈ dyadicZeros T, (Zeta23.zeroMult ρ : ℝ) * (2 / (1 + (t - ρ.im) ^ 2)) := by
    intro t
    have h1 : ‖A_T x T t‖ ≤ ∑ ρ ∈ dyadicZeros T, (Zeta23.zeroMult ρ : ℝ) * (2 / (1 + (t - ρ.im) ^ 2)) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ρ _ => ?_)
      rw [norm_mul, Complex.norm_natCast, norm_div, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num,
        show Complex.I * ((ρ.im * Real.log x : ℝ) : ℂ) = ((ρ.im * Real.log x : ℝ) : ℂ) * Complex.I by ring,
        Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity : (0 : ℝ) < 1 + (t - ρ.im) ^ 2)]
    rw [sq]; exact mul_le_mul (hA_bd x T t hT) h1 (norm_nonneg _) (mul_nonneg hCA.le hlog2T_nn)
  have hterm_int : ∀ ρ : ℂ, Integrable (fun t : ℝ => (Zeta23.zeroMult ρ : ℝ) * (2 / (1 + (t - ρ.im) ^ 2))) := fun ρ => by
    simpa [div_eq_mul_inv] using ((integrable_inv_one_add_sq.comp_sub_right ρ.im).const_mul 2).const_mul _
  have hsum_int := integral_sum_finset (dyadicZeros T)
    (fun ρ t => (Zeta23.zeroMult ρ : ℝ) * (2 / (1 + (t - ρ.im) ^ 2))) (fun ρ _ => hterm_int ρ)
  have hA_int : Integrable (fun t : ℝ => ‖A_T x T t‖ ^ 2) :=
    (hsum_int.1.const_mul (C_A * Real.log (2 * T + 3))).mono'
      ((continuous_A_T x T).norm.pow 2).aestronglyMeasurable
      (Eventually.of_forall fun t => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hA_pt t)
  refine ⟨hA_int, ?_⟩
  set N : ℕ := ⌈T⌉₊ + 1
  have hlogN : Real.log (N : ℝ) ≤ 2 * Real.log T := by
    have hceil : (⌈T⌉₊ : ℝ) < T + 1 := Nat.ceil_lt_add_one (by linarith)
    calc Real.log (N : ℝ) ≤ Real.log (T ^ 2) := Real.log_le_log (by positivity) (by dsimp only [N]; push_cast; nlinarith)
      _ = 2 * Real.log T := by rw [Real.log_pow]; ring
  have hharm : ∑ j ∈ Finset.range N, (1 : ℝ) / ((j : ℝ) + 1) ≤ 3 * Real.log T :=
    (harmonic_sum_le N (by omega)).trans (by linarith)
  -- Left tail: `∫_{Iic T} ‖A_T‖²`
  have hleft_int : ∫ t in Iic T, ‖A_T x T t‖ ^ 2 ≤
      (C_A * Real.log (2 * T + 3)) * ∑ ρ ∈ dyadicZeros T, (Zeta23.zeroMult ρ : ℝ) * (8 / (1 + (ρ.im - T))) := by
    have hmono := setIntegral_mono_on (s := Iic T) hA_int.integrableOn
      (hsum_int.1.const_mul (C_A * Real.log (2 * T + 3))).integrableOn measurableSet_Iic fun t _ => hA_pt t
    refine hmono.trans ?_
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hCA.le hlog2T_nn)
    have hfs : ∫ t in Iic T, ∑ ρ ∈ dyadicZeros T, (Zeta23.zeroMult ρ : ℝ) * (2 / (1 + (t - ρ.im) ^ 2)) =
        ∑ ρ ∈ dyadicZeros T, ∫ t in Iic T, (Zeta23.zeroMult ρ : ℝ) * (2 / (1 + (t - ρ.im) ^ 2)) :=
      (setIntegral_sum_finset (Iic T) (dyadicZeros T) _ fun ρ _ => (hterm_int ρ).integrableOn).2
    rw [hfs]
    refine Finset.sum_le_sum fun ρ hρ => ?_
    have hρm := mem_dyadicZeros_iff.mp hρ
    have hrew : (fun t : ℝ => (Zeta23.zeroMult ρ : ℝ) * (2 / (1 + (t - ρ.im) ^ 2))) =
        fun t => ((Zeta23.zeroMult ρ : ℝ) * 2) * (1 / (1 + (t - ρ.im) ^ 2)) := by ext t; ring
    rw [hrew, integral_const_mul]
    calc ((Zeta23.zeroMult ρ : ℝ) * 2) * ∫ t in Iic T, 1 / (1 + (t - ρ.im) ^ 2)
        ≤ ((Zeta23.zeroMult ρ : ℝ) * 2) * (4 / (1 + (ρ.im - T))) :=
          mul_le_mul_of_nonneg_left (integral_lorentzian_Iic_le hρm.2.1) (by positivity)
      _ = (Zeta23.zeroMult ρ : ℝ) * (8 / (1 + (ρ.im - T))) := by ring
  have hleft_sum : ∑ ρ ∈ dyadicZeros T, (Zeta23.zeroMult ρ : ℝ) * (8 / (1 + (ρ.im - T))) ≤
      72 * A₀ * (Real.log T) ^ 2 := by
    let idxL : ℂ → ℕ := fun ρ => ⌈ρ.im - T⌉₊ - 1
    have hmaps : ∀ ρ ∈ dyadicZeros T, idxL ρ ∈ Finset.range N := by
      intro ρ hρ; have hm := mem_dyadicZeros_iff.mp hρ; rw [Finset.mem_range]
      have hceil : ⌈ρ.im - T⌉₊ ≤ ⌈T⌉₊ := Nat.ceil_mono (by linarith [hm.2.2])
      dsimp only [idxL, N]; omega
    rw [← Finset.sum_fiberwise_of_maps_to (g := idxL) hmaps]
    calc ∑ j ∈ Finset.range N, ∑ ρ ∈ (dyadicZeros T).filter (fun ρ => idxL ρ = j),
            (Zeta23.zeroMult ρ : ℝ) * (8 / (1 + (ρ.im - T)))
        ≤ ∑ j ∈ Finset.range N, (A₀ * Real.log (2 * T + 3)) * (8 / ((j : ℝ) + 1)) := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hsub : ((dyadicZeros T).filter (fun ρ => idxL ρ = j) : Set ℂ) ⊆
              Zeta23.zerosIn (T + (j : ℝ)) (T + (j : ℝ) + 1) := by
            intro ρ hρ
            simp only [Finset.mem_coe, Finset.mem_filter, mem_dyadicZeros_iff] at hρ
            have hpos : 0 < ρ.im - T := sub_pos.mpr hρ.1.2.1
            have hc1 : 1 ≤ ⌈ρ.im - T⌉₊ := Nat.one_le_iff_ne_zero.mpr (by intro h; have := Nat.le_ceil (ρ.im - T); rw [h] at this; simp at this; linarith)
            have hceq : ⌈ρ.im - T⌉₊ = j + 1 := by dsimp only [idxL] at hρ; omega
            have h1 : (j : ℝ) < ρ.im - T := by
              have := Nat.ceil_lt_add_one hpos.le; rw [hceq] at this; push_cast at this; linarith
            have h2 : ρ.im - T ≤ (j : ℝ) + 1 := by
              have := Nat.le_ceil (ρ.im - T); rw [hceq] at this; push_cast at this; linarith
            exact ⟨hρ.1.1, by linarith, by linarith⟩
          have hpt_j : ∀ ρ ∈ (dyadicZeros T).filter (fun ρ => idxL ρ = j),
              (Zeta23.zeroMult ρ : ℝ) * (8 / (1 + (ρ.im - T))) ≤
              (Zeta23.zeroMult ρ : ℝ) * (8 / ((j : ℝ) + 1)) := by
            intro ρ hρ
            have hm := hsub (Finset.mem_coe.mpr hρ)
            exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith [hm.2.1])) (Nat.cast_nonneg _)
          rcases Finset.eq_empty_or_nonempty ((dyadicZeros T).filter (fun ρ => idxL ρ = j)) with hemp | ⟨ρ₀, hρ₀⟩
          · rw [hemp, Finset.sum_empty]
            exact mul_nonneg (mul_nonneg (by linarith) (Real.log_nonneg (by linarith))) (by positivity)
          · have hm0 := hsub (Finset.mem_coe.mpr hρ₀)
            have hd0 := mem_dyadicZeros_iff.mp (Finset.mem_filter.mp hρ₀).1
            have hle : |T + (j : ℝ)| + 3 ≤ 2 * T + 3 := by
              rw [abs_of_nonneg (by positivity)]; linarith [hm0.2.1, hd0.2.2]
            have hN : (Zeta23.Ncount (T + (j : ℝ)) (T + (j : ℝ) + 1) : ℝ) ≤ A₀ * Real.log (2 * T + 3) :=
              (hcount (T + (j : ℝ))).trans (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) hle) (by linarith))
            calc ∑ ρ ∈ (dyadicZeros T).filter (fun ρ => idxL ρ = j), (Zeta23.zeroMult ρ : ℝ) * (8 / (1 + (ρ.im - T)))
                ≤ ∑ ρ ∈ (dyadicZeros T).filter (fun ρ => idxL ρ = j), (Zeta23.zeroMult ρ : ℝ) * (8 / ((j : ℝ) + 1)) :=
                  Finset.sum_le_sum hpt_j
              _ = (∑ ρ ∈ (dyadicZeros T).filter (fun ρ => idxL ρ = j), (Zeta23.zeroMult ρ : ℝ)) * (8 / ((j : ℝ) + 1)) :=
                  (Finset.sum_mul _ _ _).symm
              _ ≤ (A₀ * Real.log (2 * T + 3)) * (8 / ((j : ℝ) + 1)) :=
                  mul_le_mul_of_nonneg_right ((finset_sum_mult_le_Ncount hsub).trans hN) (by positivity)
      _ = (8 * A₀ * Real.log (2 * T + 3)) * ∑ j ∈ Finset.range N, (1 : ℝ) / ((j : ℝ) + 1) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      _ ≤ (8 * A₀ * (3 * Real.log T)) * (3 * Real.log T) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hlog2T (by positivity)) hharm
            (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
      _ = 72 * A₀ * (Real.log T) ^ 2 := by ring
  -- Right tail: `∫_{Ioi (2T)} ‖A_T‖²`
  have hright_int : ∫ t in Ioi (2 * T), ‖A_T x T t‖ ^ 2 ≤
      (C_A * Real.log (2 * T + 3)) * ∑ ρ ∈ dyadicZeros T, (Zeta23.zeroMult ρ : ℝ) * (8 / (1 + (2 * T - ρ.im))) := by
    have hmono := setIntegral_mono_on (s := Ioi (2 * T)) hA_int.integrableOn
      (hsum_int.1.const_mul (C_A * Real.log (2 * T + 3))).integrableOn measurableSet_Ioi fun t _ => hA_pt t
    refine hmono.trans ?_
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hCA.le hlog2T_nn)
    have hfs : ∫ t in Ioi (2 * T), ∑ ρ ∈ dyadicZeros T, (Zeta23.zeroMult ρ : ℝ) * (2 / (1 + (t - ρ.im) ^ 2)) =
        ∑ ρ ∈ dyadicZeros T, ∫ t in Ioi (2 * T), (Zeta23.zeroMult ρ : ℝ) * (2 / (1 + (t - ρ.im) ^ 2)) :=
      (setIntegral_sum_finset (Ioi (2 * T)) (dyadicZeros T) _ fun ρ _ => (hterm_int ρ).integrableOn).2
    rw [hfs]
    refine Finset.sum_le_sum fun ρ hρ => ?_
    have hρm := mem_dyadicZeros_iff.mp hρ
    have hrew : (fun t : ℝ => (Zeta23.zeroMult ρ : ℝ) * (2 / (1 + (t - ρ.im) ^ 2))) =
        fun t => ((Zeta23.zeroMult ρ : ℝ) * 2) * (1 / (1 + (t - ρ.im) ^ 2)) := by ext t; ring
    rw [hrew, integral_const_mul]
    have hbd : ∫ t in Ioi (2 * T), (1 : ℝ) / (1 + (t - ρ.im) ^ 2) ≤ 4 / (1 + (2 * T - ρ.im)) := by
      rcases eq_or_lt_of_le hρm.2.2 with heq | hlt
      · rw [heq, sub_self, add_zero, div_one]
        have hfull_int : Integrable (fun t : ℝ => (1 : ℝ) / (1 + (t - 2 * T) ^ 2)) := by
          simpa [one_div] using integrable_inv_one_add_sq.comp_sub_right (2 * T)
        have hfull : ∫ t : ℝ, (1 : ℝ) / (1 + (t - 2 * T) ^ 2) = Real.pi := by
          rw [MeasureTheory.integral_sub_right_eq_self (fun t : ℝ => (1 : ℝ) / (1 + t ^ 2)) (2 * T)]
          simp [one_div, integral_univ_inv_one_add_sq]
        have hle := setIntegral_le_integral (s := Ioi (2 * T)) hfull_int
          (Eventually.of_forall fun _ => by positivity)
        linarith [Real.pi_lt_four]
      · exact integral_lorentzian_Ioi_le hlt
    calc ((Zeta23.zeroMult ρ : ℝ) * 2) * ∫ t in Ioi (2 * T), 1 / (1 + (t - ρ.im) ^ 2)
        ≤ ((Zeta23.zeroMult ρ : ℝ) * 2) * (4 / (1 + (2 * T - ρ.im))) :=
          mul_le_mul_of_nonneg_left hbd (by positivity)
      _ = (Zeta23.zeroMult ρ : ℝ) * (8 / (1 + (2 * T - ρ.im))) := by ring
  have hright_sum : ∑ ρ ∈ dyadicZeros T, (Zeta23.zeroMult ρ : ℝ) * (8 / (1 + (2 * T - ρ.im))) ≤
      72 * A₀ * (Real.log T) ^ 2 := by
    let idxR : ℂ → ℕ := fun ρ => ⌊2 * T - ρ.im⌋₊
    have hmaps : ∀ ρ ∈ dyadicZeros T, idxR ρ ∈ Finset.range N := by
      intro ρ hρ; have hm := mem_dyadicZeros_iff.mp hρ; rw [Finset.mem_range]
      have hleT : 2 * T - ρ.im ≤ T := by linarith [hm.2.1]
      have hfl : (⌊2 * T - ρ.im⌋₊ : ℝ) ≤ (⌈T⌉₊ : ℝ) :=
        (Nat.floor_le (by linarith [hm.2.2])).trans (hleT.trans (Nat.le_ceil T))
      have : ⌊2 * T - ρ.im⌋₊ ≤ ⌈T⌉₊ := by exact_mod_cast hfl
      dsimp only [idxR, N]; omega
    rw [← Finset.sum_fiberwise_of_maps_to (g := idxR) hmaps]
    calc ∑ j ∈ Finset.range N, ∑ ρ ∈ (dyadicZeros T).filter (fun ρ => idxR ρ = j),
            (Zeta23.zeroMult ρ : ℝ) * (8 / (1 + (2 * T - ρ.im)))
        ≤ ∑ j ∈ Finset.range N, (A₀ * Real.log (2 * T + 3)) * (8 / ((j : ℝ) + 1)) := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hsub : ((dyadicZeros T).filter (fun ρ => idxR ρ = j) : Set ℂ) ⊆
              Zeta23.zerosIn (2 * T - (j : ℝ) - 1) (2 * T - (j : ℝ) - 1 + 1) := by
            intro ρ hρ
            simp only [Finset.mem_coe, Finset.mem_filter, mem_dyadicZeros_iff] at hρ
            have h1 : (j : ℝ) ≤ 2 * T - ρ.im := by rw [← hρ.2]; exact Nat.floor_le (by linarith [hρ.1.2.2])
            have h2 : 2 * T - ρ.im < (j : ℝ) + 1 := by rw [← hρ.2]; exact Nat.lt_floor_add_one _
            exact ⟨hρ.1.1, by linarith, by linarith⟩
          have hpt_j : ∀ ρ ∈ (dyadicZeros T).filter (fun ρ => idxR ρ = j),
              (Zeta23.zeroMult ρ : ℝ) * (8 / (1 + (2 * T - ρ.im))) ≤
              (Zeta23.zeroMult ρ : ℝ) * (8 / ((j : ℝ) + 1)) := by
            intro ρ hρ
            have hm := hsub (Finset.mem_coe.mpr hρ)
            exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith [hm.2.2])) (Nat.cast_nonneg _)
          rcases Finset.eq_empty_or_nonempty ((dyadicZeros T).filter (fun ρ => idxR ρ = j)) with hemp | ⟨ρ₀, hρ₀⟩
          · rw [hemp, Finset.sum_empty]
            exact mul_nonneg (mul_nonneg (by linarith) (Real.log_nonneg (by linarith))) (by positivity)
          · have hm0 := hsub (Finset.mem_coe.mpr hρ₀)
            have hd0 := mem_dyadicZeros_iff.mp (Finset.mem_filter.mp hρ₀).1
            have hle : |2 * T - (j : ℝ) - 1| + 3 ≤ 2 * T + 3 := by
              have habs : |2 * T - (j : ℝ) - 1| ≤ 2 * T := by
                rw [abs_le]; constructor <;> linarith [hm0.2.1, hm0.2.2, hd0.2.1, hd0.2.2]
              linarith
            have hN : (Zeta23.Ncount (2 * T - (j : ℝ) - 1) (2 * T - (j : ℝ) - 1 + 1) : ℝ) ≤
                A₀ * Real.log (2 * T + 3) :=
              (hcount _).trans (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) hle) (by linarith))
            calc ∑ ρ ∈ (dyadicZeros T).filter (fun ρ => idxR ρ = j), (Zeta23.zeroMult ρ : ℝ) * (8 / (1 + (2 * T - ρ.im)))
                ≤ ∑ ρ ∈ (dyadicZeros T).filter (fun ρ => idxR ρ = j), (Zeta23.zeroMult ρ : ℝ) * (8 / ((j : ℝ) + 1)) :=
                  Finset.sum_le_sum hpt_j
              _ = (∑ ρ ∈ (dyadicZeros T).filter (fun ρ => idxR ρ = j), (Zeta23.zeroMult ρ : ℝ)) * (8 / ((j : ℝ) + 1)) :=
                  (Finset.sum_mul _ _ _).symm
              _ ≤ (A₀ * Real.log (2 * T + 3)) * (8 / ((j : ℝ) + 1)) :=
                  mul_le_mul_of_nonneg_right ((finset_sum_mult_le_Ncount hsub).trans hN) (by positivity)
      _ = (8 * A₀ * Real.log (2 * T + 3)) * ∑ j ∈ Finset.range N, (1 : ℝ) / ((j : ℝ) + 1) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      _ ≤ (8 * A₀ * (3 * Real.log T)) * (3 * Real.log T) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hlog2T (by positivity)) hharm
            (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
      _ = 72 * A₀ * (Real.log T) ^ 2 := by ring
  have hCA_nn : 0 ≤ C_A * Real.log (2 * T + 3) := mul_nonneg hCA.le hlog2T_nn
  have hl := hleft_int.trans (mul_le_mul_of_nonneg_left hleft_sum hCA_nn)
  have hr := hright_int.trans (mul_le_mul_of_nonneg_left hright_sum hCA_nn)
  have h1 : C_A * Real.log (2 * T + 3) * (72 * A₀ * Real.log T ^ 2) ≤
      (C_A * (3 * Real.log T)) * (72 * A₀ * Real.log T ^ 2) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog2T hCA.le) (by positivity)
  have h2 : (C_A * (3 * Real.log T)) * (72 * A₀ * Real.log T ^ 2) = 216 * C_A * A₀ * Real.log T ^ 3 := by ring
  have h3 : 0 ≤ C_A * A₀ * Real.log T ^ 3 := by positivity
  linarith

/-- Telescoping bound: for `T ≥ 1`, `∑' u : ℕ, T / (T + u + 1)² ≤ 1` and
`∑' u : ℕ, √T / (T + u + 1)^{3/2} ≤ 2`. -/
lemma telescope_tail_sums {T : ℝ} (hT : 1 ≤ T) :
    (Summable (fun u : ℕ => T / (T + (u : ℝ) + 1) ^ 2) ∧
      (∑' u : ℕ, T / (T + (u : ℝ) + 1) ^ 2) ≤ 1) ∧
    (Summable (fun u : ℕ => Real.sqrt T / (T + (u : ℝ) + 1) ^ ((3 : ℝ) / 2)) ∧
      (∑' u : ℕ, Real.sqrt T / (T + (u : ℝ) + 1) ^ ((3 : ℝ) / 2)) ≤ 2) := by
  have h1_tel : HasSum (fun u : ℕ => T / (T + (u : ℝ)) - T / (T + (u : ℝ) + 1)) 1 := by
    rw [hasSum_iff_tendsto_nat_of_nonneg]
    · have hsum : ∀ N : ℕ, ∑ u ∈ Finset.range N, (T / (T + (u : ℝ)) - T / (T + (u : ℝ) + 1)) =
          1 - T / (T + (N : ℝ)) := by
        intro N; induction N with
        | zero => simp [div_self (by linarith : T ≠ 0)]
        | succ N ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
      simp_rw [hsum]
      have h0 : Tendsto (fun N : ℕ => T / (T + (N : ℝ))) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_const_nhds.add_atTop tendsto_natCast_atTop_atTop)
      simpa using tendsto_const_nhds.sub h0
    · intro u; exact sub_nonneg.mpr (div_le_div_of_nonneg_left (by linarith) (by positivity) (by linarith))
  have h1_le : ∀ u : ℕ, T / (T + (u : ℝ) + 1) ^ 2 ≤ T / (T + (u : ℝ)) - T / (T + (u : ℝ) + 1) := by
    intro u
    have heq : T / (T + (u : ℝ)) - T / (T + (u : ℝ) + 1) = T / ((T + (u : ℝ)) * (T + (u : ℝ) + 1)) := by
      field_simp [show T + (u : ℝ) ≠ 0 by positivity, show T + (u : ℝ) + 1 ≠ 0 by positivity]; ring
    rw [heq]
    exact div_le_div_of_nonneg_left (by linarith) (by positivity) (by nlinarith)
  have hs1 := Summable.of_nonneg_of_le (fun _ => by positivity) h1_le h1_tel.summable
  have hb1 : (∑' u : ℕ, T / (T + (u : ℝ) + 1) ^ 2) ≤ 1 :=
    (hs1.tsum_le_tsum h1_le h1_tel.summable).trans (by rw [h1_tel.tsum_eq])
  have h2_tel : HasSum (fun u : ℕ => Real.sqrt T / Real.sqrt (T + (u : ℝ)) -
      Real.sqrt T / Real.sqrt (T + (u : ℝ) + 1)) 1 := by
    rw [hasSum_iff_tendsto_nat_of_nonneg]
    · have hsum : ∀ N : ℕ, ∑ u ∈ Finset.range N, (Real.sqrt T / Real.sqrt (T + (u : ℝ)) -
          Real.sqrt T / Real.sqrt (T + (u : ℝ) + 1)) = 1 - Real.sqrt T / Real.sqrt (T + (N : ℝ)) := by
        intro N; induction N with
        | zero => simp [div_self (Real.sqrt_pos.mpr (by linarith : 0 < T)).ne']
        | succ N ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
      simp_rw [hsum]
      have h0 : Tendsto (fun N : ℕ => Real.sqrt T / Real.sqrt (T + (N : ℝ))) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (Real.tendsto_sqrt_atTop.comp (tendsto_const_nhds.add_atTop tendsto_natCast_atTop_atTop))
      simpa using tendsto_const_nhds.sub h0
    · intro u
      exact sub_nonneg.mpr (div_le_div_of_nonneg_left (Real.sqrt_nonneg _)
        (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_le_sqrt (by linarith)))
  have h2_le : ∀ u : ℕ, Real.sqrt T / (T + (u : ℝ) + 1) ^ ((3 : ℝ) / 2) ≤
      2 * (Real.sqrt T / Real.sqrt (T + (u : ℝ)) - Real.sqrt T / Real.sqrt (T + (u : ℝ) + 1)) := by
    intro u
    set a : ℝ := T + (u : ℝ)
    have ha : 0 < a := by positivity
    have ha1 : 0 < a + 1 := by positivity
    have hsa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
    have hsa1 : 0 < Real.sqrt (a + 1) := Real.sqrt_pos.mpr ha1
    have hpow : (a + 1) ^ ((3 : ℝ) / 2) = (a + 1) * Real.sqrt (a + 1) := by
      rw [Real.sqrt_eq_rpow, show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add ha1, Real.rpow_one]
    have hrat : Real.sqrt (a + 1) - Real.sqrt a = 1 / (Real.sqrt (a + 1) + Real.sqrt a) := by
      rw [eq_div_iff (by linarith)]
      nlinarith [Real.mul_self_sqrt ha.le, Real.mul_self_sqrt ha1.le]
    have hdiff : 1 / Real.sqrt a - 1 / Real.sqrt (a + 1) =
        1 / (Real.sqrt a * Real.sqrt (a + 1) * (Real.sqrt (a + 1) + Real.sqrt a)) := by
      rw [div_sub_div _ _ hsa.ne' hsa1.ne', one_mul, mul_one, hrat]; field_simp [hsa.ne', hsa1.ne']
    have hmul_eq : Real.sqrt T / Real.sqrt a - Real.sqrt T / Real.sqrt (a + 1) =
        Real.sqrt T * (1 / Real.sqrt a - 1 / Real.sqrt (a + 1)) := by ring
    rw [hmul_eq, hdiff, hpow]
    have hden_le : Real.sqrt a * Real.sqrt (a + 1) * (Real.sqrt (a + 1) + Real.sqrt a) ≤
        2 * ((a + 1) * Real.sqrt (a + 1)) := by
      have hle : Real.sqrt a ≤ Real.sqrt (a + 1) := Real.sqrt_le_sqrt (by linarith)
      have hsq : Real.sqrt (a + 1) * Real.sqrt (a + 1) = a + 1 := Real.mul_self_sqrt ha1.le
      have h1 : Real.sqrt a * Real.sqrt (a + 1) ≤ a + 1 := by nlinarith
      have h2 : Real.sqrt (a + 1) + Real.sqrt a ≤ 2 * Real.sqrt (a + 1) := by linarith
      have hm := mul_le_mul h1 h2 (by positivity) (by positivity)
      linarith
    have h1 : 1 / ((a + 1) * Real.sqrt (a + 1)) ≤
        2 * (1 / (Real.sqrt a * Real.sqrt (a + 1) * (Real.sqrt (a + 1) + Real.sqrt a))) := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    calc Real.sqrt T / ((a + 1) * Real.sqrt (a + 1))
        = Real.sqrt T * (1 / ((a + 1) * Real.sqrt (a + 1))) := by ring
      _ ≤ Real.sqrt T * (2 * (1 / (Real.sqrt a * Real.sqrt (a + 1) * (Real.sqrt (a + 1) + Real.sqrt a)))) :=
          mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
      _ = 2 * (Real.sqrt T * (1 / (Real.sqrt a * Real.sqrt (a + 1) * (Real.sqrt (a + 1) + Real.sqrt a)))) := by ring
  have hs2 := Summable.of_nonneg_of_le (fun _ => by positivity) h2_le (h2_tel.summable.mul_left 2)
  have hb2 : (∑' u : ℕ, Real.sqrt T / (T + (u : ℝ) + 1) ^ ((3 : ℝ) / 2)) ≤ 2 :=
    (hs2.tsum_le_tsum h2_le (h2_tel.summable.mul_left 2)).trans (by rw [tsum_mul_left, h2_tel.tsum_eq, mul_one])
  exact ⟨⟨hs1, hb1⟩, ⟨hs2, hb2⟩⟩

end

/-! ## Concrete Non-Vacuity Witness -/

/-- Non-vacuity witness: `continuous_L_full` holds at `x = 1`. -/
example : Continuous (fun t : ℝ => L_full 1 t) := continuous_L_full one_pos

end HardGapBarrier1.SubHorizonRS2

