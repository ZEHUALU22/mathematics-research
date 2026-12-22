# Prime divisors of quotients of consecutive products and a problem of Erdős

Research draft with a Lean 4 supplement, 22 December 2026.

[Read the manuscript](Erdos686.pdf) · [Edit the LaTeX source](Erdos686.tex) · [Inspect the Lean development](BlockATG/README.md)

## Reading guide

* Theorem 1 gives one positive integer M such that every prime power p^(2Mr) is omitted for all primes p and positive integers r. The proof gives no numerical value for M and leaves 4 and 25 undecided.
* Theorem 2 gives W(k) ∼ (log 4) k / log k and L(k) ∼ k log 4. An integral quotient attains either leading term along a sequence if and only if the two right endpoints satisfy a/k → 1 and b/k → 2. The two minima need not be taken at the same pair.
* Section 2 uses Theorem 4 to bound the height. Lemma 7a then locates the lower endpoint by a Fourier test and simultaneous approximation. The proof of Theorem 2 treats the two minimizing sequences separately. Section 3 applies Corollary 3 to the remaining finite set of lengths.
* Sections 4 and 5 prove Theorem 4. Theorem 9 isolates the separated case, Lemma 11 handles elimination on the grid and Lemma 12 gives the marked tensor comparison. Proposition 12a in Section 5.6 explains the common choices of parameters, matrices, places and valuation. It draws on the formal constructions indexed below.
* Section 6 describes the proof records. Appendix A gives a second route from the same height estimate to Corollary 3, using exceptional dyadic scales. The formalization follows this route.

## Formal scope

Theorem 2, Lemma 7a and the fixed-denominator count in Section 3.1 are prose results. The Lean development includes Theorems 1 and 4, Corollary 3 and both negative answers. Proposition 12a organizes previously formalized ingredients. It is not a separate replay target.

See the [seven conclusions](BlockATG/src/BlockATG/All.lean), [five comparison targets](BlockATG/tools/Targets.lean) and [archived replay records](BlockATG/evidence/summary.json). The mathematical sources and records are unchanged. The source and record checks in this revision do not constitute new kernel or Lean4Lean replays.

## Reproduction

Compile Erdos686.tex with Tectonic or run XeLaTeX twice. The bibliography is embedded. The author line remains blank for review. This draft has not been submitted or externally peer reviewed.

[SHA256SUMS](SHA256SUMS) covers all files here except itself. The supplement also has a [separate inventory](BlockATG/SHA256SUMS). See its [reproduction instructions](BlockATG/README.md) for toolchains, source checks and replay commands.
