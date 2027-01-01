# Algebraic relations among Hurwitz zeta derivatives at integers

**ZeHua LU** · [Preprint](hurwitz-derivatives.pdf) · [LaTeX source](hurwitz-derivatives.tex)

## Status and inputs

**The results are conditional on the comparison and rank theorems of Paper XXIX.** [Download the original v1 archive](hurwitz-derivatives-v1.zip).

This is a conditional research preprint. The independence and completeness theorems assume specified results of OpenAI’s [The arithmetic tensor curve, Paper XXIX](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-arithmetic-tensor-curve-December-30-2026/XXIX/paper.pdf). The manuscript states the exact inputs in Hypotheses 2.1, 2.2 and 8.1. They correspond to Theorem 9.2, Propositions 37.2 and 50.3, and the indicated single-label cases of Theorem 131.1. The all-degree version is used only for higher derivatives and the field comparisons. The underlying preprint results are not independently certified here.

## Results and reading order

- Sections 2–4 separate leading terms from logarithmic coefficients. On a complete denominator grid the distribution relations generate the entire ideal for the first derivatives.
- Section 5 gives the conditional answers to Conjectures 1 and 6 and the independence question following Conjecture 6 of [Muñoz and Pérez-Marco](https://arxiv.org/abs/2402.02660v4). The negative indices below −1 are covered individually. They cannot all be added to the independent family.
- Sections 6–7 treat products of Barnes values, integer translates, and the joint problem for Gamma values and their logarithms.
- Section 8 proves that for shifts $a/q$ with $1\le a\le q$, centers $0,-1,\ldots,-N$ and orders $1,\ldots,R$, the transcendence degree is $R(N+1)\varphi(q)+\omega(q)$.
- Sections 9–10 compute intersections of fields generated on opposite sides of the functional equation. In the case of the Riemann zeta function, the algebraic closures of the derivative field at zero and the Stieltjes field meet only in the algebraic numbers, even though their generators satisfy infinitely many mixed algebraic relations.

## Reproduction

The paper is self-contained as a TeX source. Run `tectonic hurwitz-derivatives.tex` or use XeLaTeX with Latin Modern and rerun to resolve cross-references. The following optional checks require Node.js 18 or later and no extra packages.

```sh
node check-grids.cjs
node check-integrals.cjs
node check-series.cjs
node check-shifts.cjs
node check-fields.cjs
```

| File | What it checks |
| --- | --- |
| `check-grids.cjs` | Modular ranks through denominator 90, the lost row at 21, Barnes rows including the extra logarithm, and integer weights for the Fermat calculation |
| `check-integrals.cjs` | Numerical integration for indices −1 through 8 and integer tests of the odd-index correction through 121 |
| `check-series.cjs` | Two independent Euler–Maclaurin truncations of Hurwitz expansions through degree eight, including complex characters, zeros and the pole |
| `check-shifts.cjs` | Translated residues through denominator 512 and formal checks of the even coefficients through degree 32 |
| `check-fields.cjs` | Differential ranks for 1,647 finite pairs of arrays after specializing formal variables modulo a prime |

The checks can expose sign, indexing and rank errors. The numerical comparisons are not interval bounds. The finite specializations do not establish the transcendence statements, intersections, or external hypotheses.

The PDF, source and five checks are listed in [SHA256SUMS](SHA256SUMS).
