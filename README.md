# Hard-Gap Gonek–Hejhal Negative Moments, Block-Phase Adjoint Conservation, and a Conditional Spectral-Realization Obstruction

[![Verification](https://github.com/syz51/hardgap-gonek-hejhal-barrier1/actions/workflows/verify.yml/badge.svg)](https://github.com/syz51/hardgap-gonek-hejhal-barrier1/actions/workflows/verify.yml) [![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24965521.svg)](https://doi.org/10.5281/zenodo.24965521) [![Hexagon](https://img.shields.io/badge/Hexagon-2612.02136-0969da.svg)](https://hexagonmath.org/2612.02136) [![Palomar Registry](https://img.shields.io/badge/Palomar-PALOMAR--2026--12--10--000026-2ea44f.svg)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-10-000026&version=1) [![License: MIT / CC-BY-4.0](https://img.shields.io/badge/License-MIT%20%2F%20CC--BY--4.0-blue.svg)](LICENSE)

**[Read the Paper (PDF)](paper/hardgap-gonek-hejhal-barrier1.pdf)** · [Zenodo Preprint (`v1.2.2`)](https://doi.org/10.5281/zenodo.24965521) · **Hexagon:** [`hexagon:2612.02136`](https://hexagonmath.org/2612.02136) · [Palomar Registry (`PALOMAR-2026-12-10-000026`)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-10-000026&version=1) · [Yizhe Sun](https://orcid.org/0009-0005-6505-5461) (2026)

This repository contains the LaTeX source, end-to-end Mathlib-closed Lean 4 formalization (`leanprover/lean4:v4.36.0`, verified across five independent Lean kernels in three languages — start with [`lean/Headline.lean`](lean/Headline.lean) or [`lean/StatementGonekDisk.lean`](lean/StatementGonekDisk.lean)), and 65-/218-digit FLINT/Arb numerical verification suite.

## Main Results

Assuming the Riemann Hypothesis (RH) and, where indicated, a uniform simple-zero spacing lower bound ($`\gamma_{n+1} - \gamma_n \ge 2\pi\delta_{\mathrm{gap}} / \log(\gamma_{n+1}/(2\pi))`$) on dyadic windows for any fixed $`\delta_{\mathrm{gap}} \in (0, 1/2]`$, the paper establishes three permanent analytic centerpieces together with a conditional spectral-realization application (`10` comparator-checked original declarations in Table A of [`lean/INDEX.md`](lean/INDEX.md), with formalized classical prerequisites segregated in Table B):

1. **Golden-Ratio Weight-Unitarity and Hard-Gap Gonek–Hejhal Negative-Moment Upper Bounds (Theorem 1.8 & Propositions 5.1, 6.2):** Proves for every $`\lambda > 0`$ that the Carneiro–Chandee weight right-hand difference-quotient limit $`\lim_{u\to 0^+} (w_\lambda(u) - 1)/u = \log(e^{-\lambda}/(1 - e^{-\lambda})^2)`$ (equivalently, the right derivative at $`0`$ of the continuous extension with $`w_\lambda(0) = 1`$) vanishes at $`\lambda_{\mathrm{unit}} = 2\log\varphi`$ (critical gap density $`\delta_{\mathrm{crit}} = 1/\sqrt{5}`$), proves global weight-unitarity $`e^{Au} w_{A + 2\log\varphi}(u) \le 1`$ purely analytically, and deduces for any fixed $`c > 0`$ and $`\delta_{\mathrm{gap}} \in (0, 1/2]`$ the continuous shifted negative-moment upper bound $`I_{-k}(\alpha, T_0) \ll_{k,c,\delta_{\mathrm{gap}}} \min(\log T_0, \alpha^{-1})^{k^2}`$ on $`c/\log T_0 \le \alpha \le 1/2`$ (for all $`k > 0`$, and uniformly in $`k \in [1, 2]`$ with $`c, \delta_{\mathrm{gap}}`$ fixed) together with the discrete negative-moment upper bound $`J_{-k}(T_0) \ll_{k,\delta_{\mathrm{gap}}} T_0 (\log T_0)^{(k-1)^2}`$ at the conjectured Gonek–Hejhal exponent for all $`k > 0`$. Proposition 6.2 derives periodic Fejér-comb and super-comb cut-sum bounds, and Proposition 5.1 records a companion geometry-free subharmonic-disk cap via Montgomery's (1971) method.
2. **Adjoint-Conservation $`L^1`$ Lower Bound, Uniform $`H^1`$ Regularity, and RH Pair-Correlation Ceiling (Theorems 1.7 & 1.5):** For every uncorrelated block-phase model with phase support in $`[-1/4, 1/4]`$ and maximal spectral variance $`v_{\max} < 1`$, Theorem 1.7 proves the universal $`L^1([0,1])`$ lower bound $`v_1/(750 M)`$ across all $`M \ge M_{0,\mathrm{margin}}(v_{\max})`$ and the uniform $`H^1`$ weak-derivative ceiling $`63 v_1/(1 - v_{\max})^2`$ (Remarks 3.2–3.3 document the singular-boundary two-point example, stationary 1-dependent sharpness barrier, and small block-length numerical checks). Under RH alone, Theorem 1.5 specializes the dyadic Montgomery (1973) / Montgomery–Vaughan (1974) / Baluyot–Goldston–Suriajaya–Turnage-Butterbaugh (2024) framework to an explicit ceiling $`\int_0^1 \lvert F_{Y,\mathrm{dyad}}(T_0, \alpha) - \alpha \rvert\,d\alpha \le 16.5 / \log T_0`$ for the spike-subtracted dyadic pair-correlation density $`F_{Y,\mathrm{dyad}}(T_0, \alpha)`$ (using ported `MVDiag 13`; Remark 1.6 compares against Preissmann's sharper asymptotic leading constant $`4.200900\ldots`$ and conservative non-asymptotic total $`8.464007\ldots`$, unfolded $`9.850302\ldots < 10.5`$, certified in FLINT-218).
3. **Zero-Exceptional-Set Haar-Averaged Möbius Shell Energy Floor (Theorem 1.9):** Pairs an unconditional exact Haar factorization with Tao's (2016, Cor. 1.5) unconditional logarithmic two-point Chowla cancellation to obtain a Haar-averaged smooth shell energy floor $`\ge 1/9`$ (conservative relative to the exact asymptotic limit $`(6/\pi^2)\log 2 \approx 0.4214`$) and pointwise $`\ge 1/10`$ smooth / $`\ge 1/20`$ unweighted floors in every sufficiently large logarithmic window $`[X/\omega, X]`$ ($`\omega \ge \omega_0(c_0) \ge 4`$, $`X \ge X_0(c_0, \omega) \ge 16`$). Mathematically unconditional, Theorem 1.9 is stated under RH to match the axiom-free Lean formalization of Tao's input (Lemma 6.1, Table B).
4. **Conditional Spectral-Realization Obstruction (Corollary 6.3 & Theorem 1.10):** As a conditional application, composing Theorems 1.5, 1.7, 1.8, and 1.9 with Proposition 6.2 rules out any spectral realization obeying both the pair-correlation and boundary-jump hypotheses of Definition 1.4 uniformly across all $`M \ge M_{0,\mathrm{margin}}(v_{\max})`$.

## Scope and Observable Bridge Honesty

Every analytic theorem about $`\zeta(s)`$, $`\zeta'(\rho)`$, $`\mu(n)`$, and $`\mathcal{L}_M`$ (Theorems 1.5, 1.7, 1.8, 1.9, and Propositions 5.1, 6.2) is proved directly on standard Mathlib definitions with zero model-realization predicates. Theorem 1.10 is a **conditional spectral-realization application** assuming the two-conjunct predicate `UncorrelatedBlockPhaseRealizationWith` (Definition 1.4: pair-correlation realization and a strong assumed boundary-jump energy decomposition whose derivation from a microscopic zero model remains open); see [`lean/DEPARTURES.md`](lean/DEPARTURES.md) (Bucket A4, with strictly zero Bucket-B weakenings).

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

## License & Third-Party Attributions

Original code, scripts, and Lean 4 formalization modules (`lean/*.lean`, `lean/HardGapBarrier1/`, `lean/Foundations/`: `214` original `.lean` files) are released under the **MIT License** ([`LICENSE`](LICENSE)), and the manuscript (`paper/`) is licensed under **CC-BY-4.0**. Minimal transitive Lean 4 prerequisites (`152` ported `.lean` files, `366` total under `lean/`, located in `lean/FormalMath/`, `lean/OpenAI/`, and `lean/PaperLib/`) retain their upstream **Apache-2.0** licenses ([`lean/LICENSE-APACHE`](lean/LICENSE-APACHE), [`lean/NOTICE`](lean/NOTICE)) with full commit-level attribution to `anthropics/formal-math`, `PrimeNumberTheoremAnd` (`AlexKontorovich/PrimeNumberTheoremAnd`, via `lean/FormalMath/Zeta23/FromPNTPlus/`), `openai/math` (`3344da59`, Apache-2.0), `teorth/expdb`, `google-deepmind/formal-papers`, and `AxiomMath/RiemannJensen`. Because the Citation File Format and Zenodo metadata schemas require a single SPDX license identifier, [`CITATION.cff`](CITATION.cff) and [`.zenodo.json`](.zenodo.json) carry `MIT`, while [`LICENSE`](LICENSE) records the complete MIT / CC-BY-4.0 / Apache-2.0 split.

## Acknowledgments and Transparency Disclosure

The author is an independent researcher who built and ran the AI-assisted research and formal-verification workflow (Gemini 4 Neon via Antigravity) and takes sole responsibility for this release and its verification pipeline. Large-language-model agents carried out the mathematical derivations, literature and primary-source checks, Lean 4 formalization, Python/FLINT verification scripts, LaTeX manuscript drafting, and isolated adversarial referee audits. The author did not independently hand-verify every mathematical proof step on paper; instead, mathematical soundness rests on end-to-end machine checking of every numbered result directly from standard Mathlib definitions across five independent Lean 4 kernels in three programming languages, whose exact theorem statements can be audited directly in the companion Lean 4 specification files ([`lean/Headline.lean`](lean/Headline.lean) and `lean/Statement*.lean`).
