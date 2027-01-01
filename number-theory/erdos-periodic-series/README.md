# A counterexample to Erdős's conjecture on periodic harmonic series

**ZeHua LU** · [Preprint](erdos-periodic-series.pdf) · [LaTeX source](erdos-periodic-series.tex)

The conjecture appears on [p. 430 of Livingston’s 1965 paper](https://doi.org/10.4153/CMB-1965-029-2). For a period $N>1$, the function must take signs on **every** nonzero residue class and vanish on multiples of $N$. The question is whether the ordinary convergent series $\sum_{n\ge1} f(n)/n$ must be nonzero.

## Results

- Section 2 gives a counterexample. Its least period is the square of the product of all odd primes through 79,
  $Q=2588309462198703271959095697387565905654221236823785225014225$.
  Table 1 gives all the sign data. The proof uses finite divisor sums and harmonic numbers. The minimality statement in Proposition 2.1 concerns a specified two-block construction. The smallest exceptional period in general is undetermined here.
- Section 3 proves that every exceptional period is an odd square, including for functions with no gcd symmetry. This uses Baker’s theorem and Dirichlet nonvanishing. Allowing arbitrary odd values off the zero class gives an exact characterization.
- Sections 4–5 count **different periods** up to $x$. Their number $E(x)$ satisfies
  $\sqrt{x}/(\log x)^{447/128}\ll E(x)\le\sqrt{x}/2$ for sufficiently large $x$. The logarithmic exponent comes from Corollary 5.2.
- Section 6 checks the explicit example independently and proves that its zero at one is simple. The derivative is between 2.594918 and 2.594919.

These results use no conjectural input or theorem from the arithmetic tensor curve. This is a research preprint. An earlier [Zenodo record by Prince Anand](https://doi.org/10.5281/zenodo.25402539), dated 19 December 2026, was restricted at the time of writing. Its public metadata refer to counterexamples. The text was unavailable for comparison and no priority claim is made.

## Reproduction

Compile with `tectonic erdos-periodic-series.tex` or XeLaTeX with Latin Modern, rerunning to resolve references. The four checks run with Node.js 18 or later using only its built-in modules. Keep the TeX file in the same directory.

```sh
node check-certificate.cjs
node check-lattice.cjs
node check-seeds.cjs
node check-growth.cjs
```

| Check | Scope |
| --- | --- |
| [Certificate](check-certificate.cjs) | Compares all 66 list entries with the TeX file and verifies the five weighted sums, support, cancellation and restricted minimum |
| [Divisor lattice](check-lattice.cjs) | Reads the printed data from TeX, covers all $3^{21}$ gcd classes by factoring the two blocks and checks the constant, all 21 logarithmic coefficients and an interval for the derivative |
| [Initial weights](check-seeds.cjs) | Verifies the four finite intervals of subset sums in Lemma 4.3 and recovers the required signed totals |
| [Growth](check-growth.cjs) | Expands the polynomials of Lemma 5.1 and Corollary 5.2 and checks the algebra of the one-step estimate and final size bounds |

The files certify finite arithmetic. The integral, analytic and asymptotic arguments are given in the paper. OpenAI’s Codex assisted with research, drafting and computational checks. The checksums of the PDF, TeX file and all four programs are in [SHA256SUMS](SHA256SUMS).
