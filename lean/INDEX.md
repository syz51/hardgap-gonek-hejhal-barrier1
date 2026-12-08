# Manuscript-to-Lean 4 Theorem Index (`lean/INDEX.md`)

One-to-one mapping between every numbered result in [`paper/hardgap-gonek-hejhal-barrier1.pdf`](../paper/hardgap-gonek-hejhal-barrier1.pdf) and its comparator-checked Lean 4 declaration in `lean/Statement*.lean` / `lean/Solution*.lean` and `lean/Headline.lean`.

## 1. Main Theorems (Comparator-Checked Shards)

| Manuscript Ref | Mathematical Claim | Shard Config | Lean 4 Declaration (`HardGapBarrier1.Paper.*`) | Underlying Proof Module |
| :--- | :--- | :--- | :--- | :--- |
| **Theorem 1.5(1)** | RH-only sub-horizon $L^1([0,1])$ pair-correlation bound ($C = 16.5$) | `comparator-rs2.json` | `HardGapBarrier1.Paper.thm1_rh_subhorizon_rs2_l1` | `HardGapBarrier1/SubHorizonRS2/T2B_RS2L1.lean` |
| **Theorem 1.5(2), Lemma 2.1** | Dyadic unfolding ratio $1 \le \beta(T_0, t)$ and $1 - \beta^{-2} \le (2\log 2)/\log(T_0/\pi)$ | `comparator-rs2.json` | `HardGapBarrier1.Paper.thm1_unfolding_beta_bound` | `HardGapBarrier1/SubHorizonRS2/T2B_RS2L1.lean` |
| **Theorem 1.5(3)** | Formalized `MVDiag 13` budget $< 18$ | `comparator-rs2.json` | `HardGapBarrier1.Paper.thm1_mvdiag13_budget` | `HardGapBarrier1/T1_CertsAndSeam.lean` |
| **Theorem 1.5(3)** | Unfolded $L^1([0,1])$ ceiling $18/\log T_0$ under RH | `comparator-rs2.json` | `HardGapBarrier1.Paper.thm1_rs2_unfolded_bound` | `HardGapBarrier1/SubHorizonRS2/T2B_RS2L1.lean` |
| **Theorem 1.7(1)** | Universal adjoint-conservation $L^1$ lower bound $\ge v_1/(750 M)$ for $M \ge M_{0,\mathrm{margin}}(v_{\max})$ | `comparator-adjoint.json` | `HardGapBarrier1.Paper.thm2_adjoint_l1_lower_above_M0` | `HardGapBarrier1/AdjointConservation/T2C_AdjointDischarge.lean` |
| **Theorem 1.7(2)** | All $M \ge 1$ small-variance $L^1$ lower bound ($20 v_{\max}/(1 - v_{\max})^2 \le 1/500$) | `comparator-adjoint.json` | `HardGapBarrier1.Paper.thm2_adjoint_l1_lower_allM_small_vmax` | `HardGapBarrier1/AdjointConservation/T2C_AdjointDischarge.lean` |
| **Theorem 1.7(3)** | Uniform $L^\infty$ weak-derivative ceiling $\lVert D\psi^*\rVert_\infty \le 63 v_1 / (1 - v_{\max})^2$ | `comparator-adjoint.json` | `HardGapBarrier1.Paper.thm2_weak_deriv_psiStar_largeM` | `HardGapBarrier1/AdjointConservation/T2C_UniformH1.lean` |
| **Theorem 1.7(4)** | Exact 3-line regularized-dual operator identity valid at $v_{\max} = 1$ | `comparator-adjoint.json` | `HardGapBarrier1.Paper.thm2_sym4_three_line_identity` | `HardGapBarrier1/AdjointConservation/T2C_S09Sym4Bonus.lean` |
| **Theorem 1.7(4)** | Explicit singular-boundary two-point ($v_1(\alpha) = \sin^2(\pi\alpha/2)$, $v_{\max} = 1$) CUE pairing margin $\ge 1/(100 M)$ and $\psi_M^{\mathrm{sb}} \in [1/2, 1]$ for all $M \ge 1$ | `comparator-adjoint.json` | `HardGapBarrier1.Paper.thm2_sym4_margin_allM` | `HardGapBarrier1/AdjointConservation/T2C_S09Sym4Bonus.lean` |
| **Proposition 3.2(1)** | Universal phase-jump variance bound $\le 8 v_1(\nu; 1)$ | `comparator-adjoint.json` | `HardGapBarrier1.Paper.thm2_jump_variance_le_eight_v1` | `HardGapBarrier1/T1_CertsAndSeam.lean` |
| **Proposition 3.2(2)** | Exact rational-LP dual bound for `BH(0.25)` ($c_{L^1} \ge 277491/12500000 > 0.022$) | `comparator-adjoint.json` | `HardGapBarrier1.Paper.thm2_bh025_rational_lp_bound` | `HardGapBarrier1/T1_CertsAndSeam.lean` |
| **Proposition 3.2(2)** | Exact rational-LP dual bound for `Sym3(0.50)` ($c_{L^1} \ge 16669/625000 > 0.026$) | `comparator-adjoint.json` | `HardGapBarrier1.Paper.thm2_sym3050_rational_lp_bound` | `HardGapBarrier1/T1_CertsAndSeam.lean` |
| **Theorem 1.8(1)** | Exact right derivative $`w'_\lambda(0^+) = \log(e^{-\lambda}/(1 - e^{-\lambda})^2)`$ and vanishing slope $`w'_{\lambda_{\mathrm{unit}}}(0^+) = 0`$ at $`\lambda_{\mathrm{unit}} = 2\log\varphi`$ | `comparator-gonek-disk.json` | `HardGapBarrier1.Paper.thm3_w_deriv_zero_golden` | `HardGapBarrier1/HadamardBFH/T2A_GoldenCompact.lean` |
| **Theorem 1.8(1)** | Exact crossing $\lambda_*(\delta_{\mathrm{gap}}) = 2\log\varphi \iff \delta_{\mathrm{gap}} = 1/\sqrt{5}$ | `comparator-gonek-disk.json` | `HardGapBarrier1.Paper.thm3_lambda_star_eq_golden_iff` | `HardGapBarrier1/T1_GoldenUnitarity.lean` |
| **Theorem 1.8(1)** | Exact closed form $C_2(2\log\varphi; \delta_{\mathrm{gap}}) = (\log\varphi)/\delta_{\mathrm{gap}}$ | `comparator-gonek-disk.json` | `HardGapBarrier1.Paper.thm3_C2_golden_closed_form` | `HardGapBarrier1/T1_GoldenUnitarity.lean` |
| **Theorem 1.8(1)** | Strict bound $C_2(\log 3; 1/2) < 1$ | `comparator-gonek-disk.json` | `HardGapBarrier1.Paper.thm3_C2_log3_half_lt_one` | `HardGapBarrier1/T1_GoldenUnitarity.lean` |
| **Theorem 1.8(1), Lemma 4.1** | Global golden-ratio weight-unitarity $e^{Au} w_{A + 2\log\varphi}(u) \le 1$ | `comparator-gonek-disk.json` | `HardGapBarrier1.Paper.thm3_global_weight_unitarity_golden` | `HardGapBarrier1/HadamardBFH/T2A_GoldenCompact.lean` |
| **Theorem 1.8(1), Lemma 4.1** | Global weight-unitarity $e^{Au} w_{A + \log 3}(u) \le 1$ | `comparator-gonek-disk.json` | `HardGapBarrier1.Paper.thm3_global_weight_unitarity_log3` | `HardGapBarrier1/T1_GoldenUnitarity.lean` |
| **Theorem 1.8(2)** | Sharp hard-gap continuous negative moment $I_{-k}(\alpha, T_0) \ll \min(\log T_0, \alpha^{-1})^{k^2}$ (all $k > 0$) | `comparator-gonek-disk.json` | `HardGapBarrier1.Paper.thm3_hardgap_I_neg_bound` | `HardGapBarrier1/HarperComb/T3B_HarperDecomp.lean` |
| **Theorem 1.8(2)** | Uniform hard-gap continuous negative moment on $k \in [1, 2]$ | `comparator-gonek-disk.json` | `HardGapBarrier1.Paper.thm3_hardgap_I_neg_bound_uniform` | `HardGapBarrier1/S4_UniformHarperDisk.lean` |
| **Theorem 1.8(3)** | Sharp hard-gap discrete Gonek–Hejhal moment $J_{-k}(T_0) \ll T_0 (\log T_0)^{(k-1)^2}$ (all $k > 0$) | `comparator-gonek-disk.json` | `HardGapBarrier1.Paper.thm3_hardgap_J_neg_bound` | `HardGapBarrier1/HarperComb/T3B_HarperDecomp.lean` |
| **Theorem 1.9(1)** | Geometry-free subharmonic-disk adversarial-boundary inequality (under RH and hard-gap) | `comparator-gonek-disk.json` | `HardGapBarrier1.Paper.thm4_subharmonic_disk_adversarial_bound` | `HardGapBarrier1/S4_UniformHarperDisk.lean` |
| **Theorem 1.9(2)** | Subharmonic-disk boundary-energy cap for fixed $\lambda > 0$ | `comparator-gonek-disk.json` | `HardGapBarrier1.Paper.thm4_subharmonic_disk_bdy_cap_fixed_lambda` | `HardGapBarrier1/S4_UniformHarperDisk.lean` |
| **Theorem 1.9(3)** | Uniform subharmonic-disk cap down to $M \ge (\log T_0)\exp(4\sqrt{\log_2 T_0 \log_3 T_0})$ | `comparator-gonek-disk.json` | `HardGapBarrier1.Paper.thm4_subharmonic_disk_bdy_cap_uniform` | `HardGapBarrier1/S4_UniformHarperDisk.lean` |
| **Lemma 5.1(2)** | Exact rational LP at $\lambda = 1$ ($z_{\mathrm{opt}} = -35/408 < 0$, zero duality gap) | `comparator-gonek-disk.json` | `HardGapBarrier1.Paper.thm4_subharmonic_disk_lam1_lp` | `HardGapBarrier1/T1_CertsAndSeam.lean` |
| **Lemma 5.1(1)** | Exact bounded $p$ Hölder decay exponents for $0 < \lambda \le 3$ and $\lambda > 3$ | `comparator-gonek-disk.json` | `HardGapBarrier1.Paper.thm4_subharmonic_disk_holder_exponents` | `HardGapBarrier1/T1_CertsAndSeam.lean` |
| **Theorem 1.10(1)** | Tao (2016) Cor. 1.5 logarithmic two-point Chowla cancellation for $\mu$ (formalized from Mathlib under RH) | `comparator-shell.json` | `HardGapBarrier1.Paper.thm4_tao15_log_chowla_mu_rh` | `HardGapBarrier1/ShellLowerBound/T3D_EntropyDecrement.lean` |
| **Theorem 1.10(2)** | Haar-averaged smooth Möbius shell energy floor ($\ge 1/9$) under RH | `comparator-shell.json` | `HardGapBarrier1.Paper.thm4_haar_shell_energy_lower_bound_rh` | `HardGapBarrier1/ShellLowerBound/T3D_ShellDischarge.lean` |
| **Theorem 1.10(2)** | Zero-exceptional-set pointwise Möbius shell energy floor ($\ge 1/10$ smooth, $\ge 1/20$ unweighted) | `comparator-shell.json` | `HardGapBarrier1.Paper.thm4_exists_shell_energy_ge_of_rh` | `HardGapBarrier1/ShellLowerBound/T3D_ShellDischarge.lean` |
| **Theorem 1.11(1)** | RH + pair-correlation realization forces $M \ge c_{\mathrm{eff}}(m) v_1 \log T_0$ | `comparator-closure.json` | `HardGapBarrier1.Paper.thm4_rh_forces_min_block_length_M` | `HardGapBarrier1/S4_ObservableBridge.lean` |
| **Theorem 1.11(2)** | Parametric zero-exceptional-set contradiction uniformly across $M \ge M_{0,\mathrm{margin}}(v_{\max})$ | `comparator-closure.json` | `HardGapBarrier1.Paper.thm4_barrier1_hardgap_contradiction_all_M_with` | `HardGapBarrier1/S4_ObservableBridge.lean` |
| **Theorem 1.11(2)** | Canonical contradiction ($C_{\mathrm{br}} = 1$, $C_{\mathrm{err}} = 1$) across $M \ge M_{0,\mathrm{margin}}(v_{\max})$ | `comparator-closure.json` | `HardGapBarrier1.Paper.thm4_barrier1_hardgap_contradiction_all_M` | `HardGapBarrier1/S4_ObservableBridge.lean` |

## 2. Headline Five-Minute Audit Corollaries (`lean/Headline.lean`)

| Declaration (`HardGapBarrier1.Headline.*`) | Scope |
| :--- | :--- |
| `headline_golden_ratio_unitarity` | Global golden-ratio weight-unitarity and exact slope $C_2(2\log\varphi; \delta_{\mathrm{gap}}) = (\log\varphi)/\delta_{\mathrm{gap}}$ |
| `headline_hardgap_gonek_hejhal` | Sharp hard-gap continuous $I_{-k}$ and discrete $J_{-k}$ negative moments stated directly on `riemannZeta` and `deriv riemannZeta` |
| `headline_rh_log_chowla_and_shell_floor` | RH-only logarithmic two-point Chowla cancellation on `ArithmeticFunction.moebius` and unweighted Möbius shell energy floor $\ge 1/20$ |
| `headline_subharmonic_disk_and_barrier1_closure` | Geometry-free subharmonic-disk adversarial-boundary inequality, RH-only sub-horizon $L^1([0,1])$ bound ($C = 16.5$), and unified gap-free block-phase contradiction |

## 3. Supporting Internal Lemmas and Propositions

- **Lemma 2.2** (`D_l1_error`): `HardGapBarrier1/SubHorizonRS2/T2B_MellinD.lean`
- **Lemma 2.3** (`mv_offdiag_l1_bound`): `HardGapBarrier1/SubHorizonRS2/T2B_MVOffDiag.lean`
- **Lemma 3.1** (`inner_adjointLStar_eq_blockPhaseOp`, `exact_adjoint_pairing_psiStar`, `l1_lower_psiStar`): `HardGapBarrier1/AdjointConservation/T2C_AdjointDischarge.lean`
- **Lemma 4.2** (`hardgap_prime_sum_majorant_E_gap`, `hardgap_prime_sum_majorant_shifted`, `hardgap_prime_sum_majorant_simple_zero`): `HardGapBarrier1/HadamardBFH/T2A_BFHLemma21.lean`
- **Proposition 6.1** (`comb_cut_bound`, `pointwise_littlewood_cut_bound`, `hardgap_harper_comb_bundle`): `HardGapBarrier1/HarperComb/T3B_HarperCombDischarge.lean`
