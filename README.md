# Hard-Gap Gonek–Hejhal Negative Moments and RH-Only Closure of Uncorrelated Block-Phase Pair-Correlation Models

[![Verification](https://github.com/syz51/hardgap-gonek-hejhal-barrier1/actions/workflows/verify.yml/badge.svg)](https://github.com/syz51/hardgap-gonek-hejhal-barrier1/actions/workflows/verify.yml) [![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24965521.svg)](https://doi.org/10.5281/zenodo.24965521) [![License: MIT / CC-BY-4.0](https://img.shields.io/badge/License-MIT%20%2F%20CC--BY--4.0-blue.svg)](LICENSE)

**[Read the Paper (PDF)](paper/hardgap-gonek-hejhal-barrier1.pdf)** · [Zenodo Preprint (`v1.1.0`)](https://doi.org/10.5281/zenodo.24965521) · [Yizhe Sun](https://orcid.org/0009-0005-6505-5461) (2026)

This repository contains the LaTeX source, end-to-end Mathlib-closed Lean 4 formalization (`leanprover/lean4:v4.36.0`, verified across five independent Lean kernels in three languages — start with [`lean/Headline.lean`](lean/Headline.lean) or [`lean/StatementGonekDisk.lean`](lean/StatementGonekDisk.lean)), and 65-/218-digit FLINT/Arb numerical verification suite.

## Main Results

Assuming the Riemann Hypothesis (RH) and a uniform simple-zero spacing lower bound ($`\gamma_{n+1} - \gamma_n \ge 2\pi\delta_{\mathrm{gap}} / \log(\gamma_{n+1}/(2\pi))`$) on dyadic windows for any fixed $`\delta_{\mathrm{gap}} \in (0, 1/2]`$, the paper establishes five interconnected analytic and spectral results (`10` comparator-checked original declarations in Table A of [`lean/INDEX.md`](lean/INDEX.md), with formalized classical prerequisites segregated in Table B):

1. **Quantitative RH Sub-Horizon $`L^1([0, 1])`$ Pair-Correlation Ceiling (Theorem 1.5, RH only):** Specializes the dyadic Montgomery (1973) / Montgomery–Vaughan (1974) / Baluyot–Goldston–Suriajaya–Turnage-Butterbaugh (2024) framework to an explicit ceiling $`\int_0^1 |F_{Y,\mathrm{dyad}}(T_0, \alpha) - \alpha|\,d\alpha \le 16.5 / \log T_0`$ using the ported Lean formalization `MVDiag 13` (Remark 1.6 compares against Preissmann's sharper asymptotic leading constant $`4.200900\ldots`$ and conservative non-asymptotic total $`8.464007\ldots`$, unfolded $`9.850302\ldots < 10.5`$, certified in FLINT-218).
2. **Adjoint-Conservation $`L^1`$ Lower Bound and Uniform $`H^1`$ Regularity (Theorem 1.7):** For every uncorrelated block-phase model with phase support in $`[-1/4, 1/4]`$ and maximal spectral variance $`v_{\max} < 1`$, proves the universal $`L^1([0,1])`$ lower bound $`v_1/(750 M)`$ across all $`M \ge M_{0,\mathrm{margin}}(v_{\max})`$ and the uniform $`H^1`$ weak-derivative ceiling $`63 v_1/(1 - v_{\max})^2`$ (Remarks 3.2–3.3 document the singular-boundary two-point example, stationary 1-dependent sharpness barrier, and small block-length numerical checks).
3. **Golden-Ratio Weight-Unitarity and Sharp Hard-Gap Gonek–Hejhal Moments (Theorem 1.8):** Proves that the Carneiro–Chandee weight right derivative $`w'_\lambda(0^+) = \log(e^{-\lambda}/(1 - e^{-\lambda})^2)`$ vanishes at $`\lambda_{\mathrm{unit}} = 2\log\varphi`$ (critical gap density $`\delta_{\mathrm{crit}} = 1/\sqrt{5}`$), proves global weight-unitarity $`e^{Au} w_{A + 2\log\varphi}(u) \le 1`$ purely analytically, and deduces sharp continuous negative moments $`I_{-k}(\alpha, T_0) \ll \min(\log T_0, \alpha^{-1})^{k^2}`$ (for all $`k > 0`$ and uniformly on $`k \in [1, 2]`$) and discrete Gonek–Hejhal moments $`J_{-k}(T_0) \ll T_0 (\log T_0)^{(k-1)^2}`$ for all $`k > 0`$.
4. **Zero-Exceptional-Set Haar-Averaged Möbius Shell Energy Floor (Theorem 1.9):** Pairs an unconditional exact Haar factorization with Tao's (2016, Cor. 1.5) unconditional logarithmic two-point Chowla cancellation (formalized from Mathlib under RH in Lemma 6.1 / Table B strictly for axiom-free completeness) to prove a Haar-averaged smooth shell energy floor $`\ge 1/9`$ (conservative relative to the exact asymptotic limit $`(6/\pi^2)\log 2 \approx 0.4214`$), yielding pointwise $`\ge 1/10`$ smooth and $`\ge 1/20`$ unweighted floors in every logarithmic window $`[X/\omega, X]`$.
5. **Periodic Fejér-Comb Cut-Sum Bounds and Unified Closure (Proposition 6.2 & Theorem 1.10):** Composes Theorems 1.5, 1.7, 1.8, and 1.9 with periodic Fejér-comb and pointwise Littlewood cut-sum bounds to rule out uncorrelated block-phase spectral realizations under the pair-correlation and boundary-jump realization hypothesis (Definition 1.4) uniformly across all $`M \ge M_{0,\mathrm{margin}}(v_{\max})`$. As a companion application of Montgomery's (1971) subharmonic-disk method to Theorem 1.8(2), Proposition 5.1 records a geometry-free adversarial-boundary cap for arbitrary well-spaced cut sets.

## Scope and Observable Bridge Honesty

Every analytic theorem about $`\zeta(s)`$, $`\zeta'(\rho)`$, and $`\mu(n)`$ (Theorems 1.5, 1.8, 1.9, and Proposition 5.1) is proved directly on standard Mathlib definitions with zero model-realization predicates. Theorem 1.10 explicitly isolates the block-phase spectral bridge via the two-conjunct hypothesis `UncorrelatedBlockPhaseRealizationWith` (pair-correlation realization and boundary-jump energy decomposition, Definition 1.4); see [`lean/DEPARTURES.md`](lean/DEPARTURES.md) (Bucket A4, with strictly zero Bucket-B weakenings).

## Repository Layout

```text
├── .github/workflows/verify.yml             # 5-kernel 3-language sharded Lean CI (`lean/**`-scoped)
├── .github/workflows/verify-paper-flint.yml # FLINT/Arb + Tectonic PDF CI (`paper/**`, `scripts/**`-scoped)
├── .zenodo.json                             # Preprint metadata (ORCID 0009-0005-6505-5461)
├── CITATION.cff                             # Citation metadata with Concept DOI
├── LICENSE                                  # MIT (code/Lean) / CC-BY-4.0 (manuscript)
├── REFERENCES.md                            # Primary-source verification log
├── paper/
│   ├── hardgap-gonek-hejhal-barrier1.tex    # Self-contained amsart manuscript
│   ├── references.bib                       # Crossref/arXiv-verified bibliography
│   └── hardgap-gonek-hejhal-barrier1.pdf    # Compiled PDF
├── lean/
│   ├── Headline.lean                        # 5-minute raw-Mathlib referee showcase
│   ├── Statement*.lean / Solution*.lean     # 5 sharded comparator specification & solution pairs (10 declarations)
│   ├── comparator-*.json                    # Sandboxed lake comparator configs (C++ + nanoda_bin)
│   ├── INDEX.md / DEPARTURES.md / NOTICE    # 2-table novelty/prerequisite map, departures (Bucket B = 0), licenses
│   └── HardGapBarrier1/                     # Complete zero-sorry Lean 4 formalization
└── scripts/
    └── verify_flint.py                      # 65- and 218-digit FLINT/Arb numerical verification suite
```

## Acknowledgments and Transparency Disclosure

The author conceived the overarching research program, designed and engineered the automated research, formal-audit, and multi-kernel verification workflow, chose the research direction and publication scope, directed the AI agents, and takes responsibility for the release and its formal-verification pipeline. Large-language-model agents (Gemini 4 Neon via Antigravity) carried out the mathematical derivations, literature and primary-source checks, Lean 4 formalization, Python/FLINT verification scripts, LaTeX manuscript drafting, and isolated adversarial referee audits. The author did not independently hand-verify every mathematical proof step on paper; instead, mathematical soundness rests on end-to-end machine checking of every numbered result directly from standard Mathlib definitions across the five independent Lean 4 kernels listed in Section 7 of the paper, whose exact theorem statements can be audited directly in the companion Lean 4 specification files ([`lean/HardGapBarrier1/T1_Defs.lean`](lean/HardGapBarrier1/T1_Defs.lean), `lean/Statement*.lean`, and [`lean/Headline.lean`](lean/Headline.lean)).
