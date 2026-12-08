# Hard-Gap Gonek–Hejhal Negative Moments and RH-Only Closure of Uncorrelated Block-Phase Pair-Correlation Models

[![Verification](https://github.com/syz51/hardgap-gonek-hejhal-barrier1/actions/workflows/verify.yml/badge.svg)](https://github.com/syz51/hardgap-gonek-hejhal-barrier1/actions/workflows/verify.yml) [![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24965521.svg)](https://doi.org/10.5281/zenodo.24965521) [![License: MIT / CC-BY-4.0](https://img.shields.io/badge/License-MIT%20%2F%20CC--BY--4.0-blue.svg)](LICENSE)

**[Read the Paper (PDF)](paper/hardgap-gonek-hejhal-barrier1.pdf)** · [Zenodo Preprint (`v1.0.0`)](https://doi.org/10.5281/zenodo.24965521) · [Yizhe Sun](https://orcid.org/0009-0005-6505-5461) (2026)

This repository contains the LaTeX source, end-to-end Mathlib-closed Lean 4 formalization (`leanprover/lean4:v4.36.0`, verified across five independent Lean kernels in three languages — start with [`lean/Headline.lean`](lean/Headline.lean) or [`lean/StatementGonekDisk.lean`](lean/StatementGonekDisk.lean)), and 65-/218-digit FLINT/Arb numerical verification suite.

## Main Results

Assuming the Riemann Hypothesis (RH) and a uniform simple-zero spacing lower bound ($`\gamma_{n+1} - \gamma_n \ge 2\pi\delta_{\mathrm{gap}} / \log(\gamma_{n+1}/(2\pi))`$) on dyadic windows for any fixed $`\delta_{\mathrm{gap}} \in (0, 1/2]`$, the paper establishes four interconnected analytic and spectral theorems:

1. **Sub-Horizon $`L^1([0, 1])`$ Pair-Correlation Ceiling (Theorem 1.5, RH only):** Proves $`\int_0^1 |F_{Y,\mathrm{dyad}}(T_0, \alpha) - \alpha|\,d\alpha \le 16.5 / \log T_0`$ (and unfolded ceiling $`18 / \log T_0`$ via the formalized Montgomery–Vaughan diagonal constant `MVDiag 13`; FLINT-218 certifies $`9.850302\ldots < 10.5`$ using Preissmann's constant), paired with the dyadic unfolding bound $`1 - \beta(T_0, t)^{-2} \le (2\log 2)/\log(T_0/\pi)`$.
2. **Adjoint-Conservation $`L^1`$ Lower Bound and Regularity (Theorem 1.7 & Proposition 3.2):** For every uncorrelated block-phase model with phase support in $`[-1/4, 1/4]`$ and maximal spectral variance $`v_{\max} < 1`$, proves the universal $`L^1([0,1])`$ lower bound $`v_1/(750 M)`$ across all $`M \ge M_{0,\mathrm{margin}}(v_{\max})`$ (and all $`M \ge 1`$ when $`20 v_{\max}/(1 - v_{\max})^2 \le 1/500`$), a uniform $`H^1`$ weak-derivative bound $`63 v_1/(1 - v_{\max})^2`$, an explicit regularized-dual margin $`1/(100 M)`$ for the singular-boundary two-point model $`v_1(\alpha) = \sin^2(\pi\alpha/2)`$ ($`v_{\max} = 1`$), exact rational-LP dual bounds (`BH(0.25)` $`> 0.022`$, `Sym3(0.50)` $`> 0.026`$), and a stationary 1-dependent sharpness barrier (`BH(0.40)`).
3. **Golden-Ratio Weight-Unitarity and Sharp Hard-Gap Gonek–Hejhal Moments (Theorem 1.8):** Identifies the exact threshold $`\lambda_{\mathrm{unit}} = 2\log\varphi`$ and critical gap density $`\delta_{\mathrm{crit}} = 1/\sqrt{5}`$ where the Carneiro–Chandee weight derivative $`w'_\lambda(0^+)`$ vanishes, proves global weight-unitarity $`e^{Au} w_{A + 2\log\varphi}(u) \le 1`$ purely analytically with closed-form slope $`C_2(2\log\varphi; \delta_{\mathrm{gap}}) = (\log\varphi)/\delta_{\mathrm{gap}}`$, and deduces sharp continuous negative moments $`I_{-k}(\alpha, T_0) \ll \min(\log T_0, \alpha^{-1})^{k^2}`$ (for all $`k > 0`$ and uniformly on $`k \in [1, 2]`$) and discrete Gonek–Hejhal moments $`J_{-k}(T_0) \ll T_0 (\log T_0)^{(k-1)^2}`$ for all $`k > 0`$.
4. **Subharmonic Disk, Möbius Shell Energy Floor, and Block-Phase Realization Closure (Theorems 1.9–1.11):** Proves a geometry-free subharmonic-disk adversarial-boundary inequality and uniform boundary-energy cap down to $`M \ge (\log T_0)\exp(4\sqrt{\log_2 T_0 \log_3 T_0})`$ (exact rational LP $`-35/408`$ at $`\lambda = 1`$), establishes a zero-exceptional-set Haar-averaged Möbius shell energy floor ($`\ge 1/10`$ smooth, $`\ge 1/20`$ unweighted) combining our exact Haar factorization with Tao's (2016) logarithmic two-point Chowla cancellation (formalized from Mathlib under RH for completeness), and deduces a gap-free contradiction ruling out uncorrelated block-phase spectral realizations across all $`M \ge M_{0,\mathrm{margin}}(v_{\max})`$.

## Scope and Observable Bridge Honesty

Every analytic theorem about $`\zeta(s)`$, $`\zeta'(\rho)`$, and $`\mu(n)`$ (Theorems 1.5, 1.8, 1.9, and 1.10) is proved directly on standard Mathlib definitions with zero model-realization predicates. Theorem 1.11 explicitly isolates the block-phase spectral bridge via the two-conjunct hypothesis `UncorrelatedBlockPhaseRealizationWith` (pair-correlation realization and boundary-jump energy decomposition); see [`lean/DEPARTURES.md`](lean/DEPARTURES.md) (Bucket A4, with strictly zero Bucket-B weakenings).

## Repository Layout

```text
├── .github/workflows/verify.yml             # 5-kernel 3-language sharded CI + FLINT + Tectonic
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
│   ├── Statement*.lean / Solution*.lean     # 5 sharded comparator specification & solution pairs
│   ├── comparator-*.json                    # Sandboxed lake comparator configs (C++ + nanoda_bin)
│   ├── INDEX.md / DEPARTURES.md / NOTICE    # 1-to-1 theorem map, departures (Bucket B = 0), licenses
│   └── HardGapBarrier1/                     # Complete zero-sorry Lean 4 formalization
└── scripts/
    └── verify_flint.py                      # 65- and 218-digit FLINT/Arb + exact rational LP suite
```

## Acknowledgments and Transparency Disclosure

The author conceived the overarching research program, designed and engineered the automated research, formal-audit, and multi-kernel verification workflow, chose the research direction and publication scope, directed the AI agents, and takes responsibility for the release and its formal-verification pipeline. Large-language-model agents (Gemini 4 Neon via Antigravity) carried out the mathematical derivations, literature and primary-source checks, Lean 4 formalization, Python/FLINT verification scripts, LaTeX manuscript drafting, and isolated adversarial referee audits. The author did not independently hand-verify every mathematical proof step on paper; instead, mathematical soundness rests on end-to-end machine checking of every numbered result directly from standard Mathlib definitions across the five independent Lean 4 kernels listed in Section 7 of the paper, whose exact theorem statements can be audited directly in the companion Lean 4 specification files ([`lean/HardGapBarrier1/T1_Defs.lean`](lean/HardGapBarrier1/T1_Defs.lean), `lean/Statement*.lean`, and [`lean/Headline.lean`](lean/Headline.lean)).
