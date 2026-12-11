# Lean 4 Formalization Guide (`lean/README.md`)

This directory contains the self-contained, zero-`sorry` Lean 4 (`leanprover/lean4:v4.36.0`) formalization of every numbered theorem, proposition, lemma, and corollary in [`paper/hardgap-gonek-hejhal-barrier1.pdf`](../paper/hardgap-gonek-hejhal-barrier1.pdf), built directly on Mathlib (`v4.36.0`).

## Quick Five-Minute Audit Path

1. Start with [`Headline.lean`](Headline.lean) for four self-contained showcase corollaries stated directly in standard Mathlib primitives (`RiemannHypothesis`, `riemannZeta`, `deriv riemannZeta`, `Real.goldenRatio`, `MeasureTheory.integral`), covering only the paper's core original results (with known prerequisites segregated in Table B of [`INDEX.md`](INDEX.md)).
2. Inspect the five proof-free specification files checked by sandboxed `lake comparator` (`10` substantive original declarations in total):
   - [`StatementRS2.lean`](StatementRS2.lean) (`comparator-rs2.json`) — Theorem 1.5
   - [`StatementAdjoint.lean`](StatementAdjoint.lean) (`comparator-adjoint.json`) — Theorem 1.7
   - [`StatementGonekDisk.lean`](StatementGonekDisk.lean) (`comparator-gonek-disk.json`) — Theorem 1.8 and Proposition 5.1
   - [`StatementShell.lean`](StatementShell.lean) (`comparator-shell.json`) — Theorem 1.9
   - [`StatementClosure.lean`](StatementClosure.lean) (`comparator-closure.json`) — Proposition 6.2 and Theorem 1.10
3. Audit core definitions in [`HardGapBarrier1/T1_Defs.lean`](HardGapBarrier1/T1_Defs.lean) and [`HardGapBarrier1/S4_BridgeDefs.lean`](HardGapBarrier1/S4_BridgeDefs.lean), and consult [`DEPARTURES.md`](DEPARTURES.md) (`Bucket B = 0`) and [`INDEX.md`](INDEX.md) (Table A vs. Table B split).

## Minimal-Closure Architecture (`366` Lean Files)

- `HardGapBarrier1/` (`168` paper proof modules + `10` `*Def*.lean` specification/definition splits = `178` modules): complete proofs of all main theorems, supporting lemmas, and non-vacuity `example` witnesses.
- `Foundations/` (`23` modules): original operator-theoretic circle Sobolev/Fejér tools and Dirichlet-polynomial mean-value lemmas (MIT).
- `FormalMath/` (`134`), `OpenAI/` (`16`), `PaperLib/` (`2`) (`152` minimal transitive prerequisite modules): audited Apache-2.0 analytic number theory prerequisites (unconditional Weil explicit formula, Riemann–von Mangoldt counting, Stirling bounds, `MVDiag 13`, and prime-gap additive sieves); full attribution is recorded in [`NOTICE`](NOTICE) and [`LICENSE-APACHE`](LICENSE-APACHE).
- Top-level `lean/*.lean` (`13` files): five sharded `Statement*` / `Solution*` comparator pairs, `Solution.lean`, `Headline.lean`, and `VerifyAxioms.lean`.

## Local Verification Commands

```bash
cd lean
lake exe cache get
lake build --wfail
lake env lean VerifyAxioms.lean
for mod in SolutionRS2 SolutionAdjoint SolutionGonekDisk SolutionShell SolutionClosure Solution Headline; do
  lake env leanchecker "$mod"
  lake env leanchecker-paranoid "$mod"
done
```
