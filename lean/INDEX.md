# Manuscript-to-Lean 4 Theorem Index (`lean/INDEX.md`)

One-to-one mapping between every numbered result in [`paper/hardgap-gonek-hejhal-barrier1.pdf`](../paper/hardgap-gonek-hejhal-barrier1.pdf) and its Lean 4 declaration.

To keep novelty accounting strictly transparent, **Table A** lists **only** the paper's `10` genuinely substantive original theorems and propositions checked by sandboxed `lake comparator` across `lean/Statement*.lean` / `lean/Solution*.lean`, while **Table B** segregates known or classical prerequisites formalized from Mathlib for self-contained axiom-free completeness (which are **not** counted as novel theorems and are excluded from `Statement*.lean`, `comparator-*.json`, and `Headline.lean`).

## Table A — Substantive Original Results (10 Comparator-Checked Declarations)

| Manuscript Ref | Mathematical Claim | Shard Config | Lean 4 Declaration (`HardGapBarrier1.Paper.*`) | Underlying Proof Module |
| :--- | :--- | :--- | :--- | :--- |
| **Theorem 1.5** | Quantitative RH specialization of Montgomery–Vaughan / BGS–TB sub-horizon $L^1([0,1])$ pair-correlation ceiling ($`16.5 / \log T_0`$, using ported `MVDiag 13`) | `comparator-rs2.json` | `HardGapBarrier1.Paper.thm1_rh_subhorizon_rs2_l1` | `HardGapBarrier1/SubHorizonRS2/T2B_RS2L1.lean` |
| **Theorem 1.7(1)** | Universal adjoint-conservation $L^1([0,1])$ lower bound $`\ge v_1/(750 M)`$ across all $`M \ge M_{0,\mathrm{margin}}(v_{\max})`$ | `comparator-adjoint.json` | `HardGapBarrier1.Paper.thm2_adjoint_l1_lower_above_M0` | `HardGapBarrier1/AdjointConservation/T2C_AdjointDischarge.lean` |
| **Theorem 1.7(2)** | Uniform $L^\infty$ weak-derivative ceiling $`\lVert D\psi^*\rVert_\infty \le 63 v_1 / (1 - v_{\max})^2`$ for $`M \ge \max(1, (1 - v_{\max})^{-2})`$ | `comparator-adjoint.json` | `HardGapBarrier1.Paper.thm2_weak_deriv_psiStar_largeM` | `HardGapBarrier1/AdjointConservation/T2C_UniformH1.lean` |
| **Theorem 1.8(1), Lemma 4.1** | Exact right derivative $`w'_\lambda(0^+) = \log(e^{-\lambda}/(1 - e^{-\lambda})^2)`$ vanishing at $`\lambda_{\mathrm{unit}} = 2\log\varphi`$ and global weight-unitarity $`e^{Au} w_{A + 2\log\varphi}(u) \le 1`$ | `comparator-gonek-disk.json` | `HardGapBarrier1.Paper.thm3_golden_ratio_weight_unitarity` | `HardGapBarrier1/HadamardBFH/T2A_GoldenCompact.lean` |
| **Theorem 1.8(2)** | Hard-gap continuous negative-moment upper bound $`I_{-k}(\alpha, T_0) \ll \min(\log T_0, \alpha^{-1})^{k^2}`$ (for all $k > 0$ and uniformly on $k \in [1, 2]$) | `comparator-gonek-disk.json` | `HardGapBarrier1.Paper.thm3_hardgap_I_neg_bound` | `HardGapBarrier1/HarperComb/T3B_HarperDecomp.lean`, `HardGapBarrier1/S4_UniformHarperDisk.lean` |
| **Theorem 1.8(3)** | Hard-gap discrete Gonek–Hejhal negative-moment upper bound $`J_{-k}(T_0) \ll T_0 (\log T_0)^{(k-1)^2}`$ for all $`\delta_{\mathrm{gap}} \in (0, 1/2]`$ and $k > 0$ | `comparator-gonek-disk.json` | `HardGapBarrier1.Paper.thm3_hardgap_J_neg_bound` | `HardGapBarrier1/HarperComb/T3B_HarperDecomp.lean` |
| **Proposition 5.1** | Companion subharmonic-disk adversarial-boundary inequality and uniform cap down to $`M \ge (\log T_0)\exp(4\sqrt{\log_2 T_0 \log_3 T_0})`$ (Montgomery 1971 disk method applied to Theorem 1.8(2)) | `comparator-gonek-disk.json` | `HardGapBarrier1.Paper.prop_subharmonic_disk_adversarial_cap` | `HardGapBarrier1/S4_UniformHarperDisk.lean` |
| **Theorem 1.9** | Zero-exceptional-set Haar-averaged smooth Möbius shell energy floor ($\ge 1/9$, yielding pointwise $\ge 1/10$ smooth and $\ge 1/20$ unweighted) | `comparator-shell.json` | `HardGapBarrier1.Paper.thm4_haar_shell_energy_lower_bound_rh` | `HardGapBarrier1/ShellLowerBound/T3D_ShellDischarge.lean` |
| **Proposition 6.2** | Periodic Fejér-comb Harper cut-sum bound ($`1 \le M \le T_0^{3/20}`$) and super-comb pointwise Littlewood bound ($`M > T_0^{3/20}`$) | `comparator-closure.json` | `HardGapBarrier1.Paper.prop_fejer_comb_and_littlewood_cut_bound` | `HardGapBarrier1/HarperComb/T3B_PeriodicComb.lean`, `HardGapBarrier1/HarperComb/T3B_PointwiseLittlewood.lean` |
| **Theorem 1.10** | Conditional spectral-realization obstruction uniformly across all $`M \ge M_{0,\mathrm{margin}}(v_{\max})`$ under Definition 1.4 for arbitrary bridge constants $`C_{\mathrm{br}} > 0`$ and $`C_{\mathrm{err}} \in \mathbb{R}`$ | `comparator-closure.json` | `HardGapBarrier1.Paper.thm4_barrier1_hardgap_contradiction_all_M_with` | `HardGapBarrier1/S4_ObservableBridge.lean` |

## Table B — Known / Classical Prerequisites Formalized for Completeness (NOT Counted as Novel)

These known results are formalized inside internal modules solely so that the repository proves every theorem from standard Mathlib definitions with zero custom axioms. They are **excluded** from `Statement*.lean`, `comparator-*.json`, and `Headline.lean`.

| Manuscript Ref | Classical Attribution | Lean 4 Internal Declaration | Module | Notes |
| :--- | :--- | :--- | :--- | :--- |
| **Lemma 6.1** | Tao (2016, *Forum Math. Pi* 4, e8, Cor. 1.5; proved unconditionally by Tao) | `HardGapBarrier1.ShellLowerBound.tao15_log_chowla_mu_rh` | `HardGapBarrier1/ShellLowerBound/T3D_EntropyDecrement.lean` | Formalized under RH from Mathlib (via Matomäki–Radziwiłł + entropy decrement) solely to avoid axiomatizing Tao (2016). |
| **Lemma 2.2 (input)** | Montgomery–Vaughan (1974) weighted Hilbert / mean-value inequality | `Zeta23.MV.mvDiag_thirteen` | `FormalMath/MV/Final.lean` | Ported Apache-2.0 `MVDiag 13` diagonal constant (3.15x looser than Preissmann 1984); drives the explicit `16.5` constant in Theorem 1.5. |
| **Lemma 4.2 (input)** | Carneiro–Chandee (2011) / Bui–Florea–Heycock (2026, Lemma 2.1) prime-sum majorant | `HardGapBarrier1.HadamardBFH.bfh_lemma21` | `HardGapBarrier1/HadamardBFH/T2A_BFHLemma21.lean` | Proved end-to-end from the ported Weil explicit formula (`FormalMath/Zeta23/`) with the Beurling–Selberg kernel. |
| **Theorem 1.8(3) (input)** | Landau–Gonek explicit formula & Bui–Florea–Milinovich (2024, Thm. 3.1) shifted discrete mean value | `HardGapBarrier1.LandauGonek.bfm_shifted_moment_rvm` | `HardGapBarrier1/LandauGonek/T3A_BFMShiftedMoment.lean` | Formalized directly from Mathlib to feed Harper's discrete decomposition in Theorem 1.8(3). |

## Headline Five-Minute Audit Showcase (`lean/Headline.lean`)

| Declaration (`HardGapBarrier1.Headline.*`) | Scope |
| :--- | :--- |
| `headline_golden_ratio_unitarity` | Exact right derivative $`w'_\lambda(0^+)`$ vanishing at $`2\log\varphi`$ and global weight-unitarity $`e^{Au} w_{A + 2\log\varphi}(u) \le 1`$ (Theorem 1.8(1)) |
| `headline_hardgap_gonek_hejhal` | Hard-gap continuous $`I_{-k}`$ and discrete $`J_{-k}`$ negative-moment upper bounds stated directly on `riemannZeta` and `deriv riemannZeta` (Theorem 1.8(2)–(3)) |
| `headline_adjoint_and_haar_shell_floor` | Universal adjoint-conservation $L^1([0, 1])$ lower bound (Theorem 1.7(1)) and Haar-averaged ($\ge 1/9$) and pointwise ($\ge 1/10$ smooth, $\ge 1/20$ unweighted) Möbius shell energy floor (Theorem 1.9) |
| `headline_barrier1_hardgap_closure` | Quantitative RH sub-horizon $L^1([0, 1])$ bound ($`16.5 / \log T_0`$, Theorem 1.5) and conditional spectral-realization obstruction under Definition 1.4 for arbitrary $`(C_{\mathrm{br}}, C_{\mathrm{err}})`$ (Theorem 1.10) |

## Supporting Internal Lemmas and Corollaries

Every intermediate lemma and corollary in the paper is also formally verified inside `HardGapBarrier1/` (built under `lake build --wfail` and replayed by `leanchecker` / `leanchecker-paranoid`):

- **Lemma 2.1** (`D_l1_error`): `HardGapBarrier1/SubHorizonRS2/T2B_MellinD.lean`
- **Lemma 2.2** (`mv_offdiag_l1_bound`): `HardGapBarrier1/SubHorizonRS2/T2B_MVOffDiag.lean`
- **Lemma 3.1** (`exact_adjoint_pairing_psiStar`, `l1_lower_psiStar`): `HardGapBarrier1/AdjointConservation/T2C_AdjointDischarge.lean`
- **Lemma 4.1** (`global_weight_unitarity_golden_all_A`): `HardGapBarrier1/HadamardBFH/T2A_GoldenCompact.lean`
- **Lemma 4.2** (`hardgap_prime_sum_majorant_E_gap`, `hardgap_prime_sum_majorant_shifted`, `hardgap_prime_sum_majorant_simple_zero`): `HardGapBarrier1/HadamardBFH/T2A_BFHLemma21.lean`
- **Corollary 6.3** (`rh_forces_min_block_length_M`): `HardGapBarrier1/S4_ObservableBridge.lean`
