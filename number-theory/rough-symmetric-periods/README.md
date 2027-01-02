# Rough periods in Erdős's harmonic problem with gcd symmetry

ZeHua LU · Research preprint · January 2027

[Paper](rough-symmetric-periods.pdf) · [LaTeX source](rough-symmetric-periods.tex) · [Checksums](SHA256SUMS)

A period $M$ is sought for a function which vanishes exactly on multiples of $M$, takes a sign on each other gcd class, and satisfies $\sum_{n\ge1}f(n)/n=0$. How large must its prime factors be if all primes below $y$ are excluded? The exponents are free.

## Results

* **Theorem 1.1.** The least possible largest prime is asymptotic to $y^{3.631928\ldots}$. A first-moment inequality gives an explicit stopping prime $z$. For all sufficiently large $y$, this prime or its immediate successor is optimal. One initial segment of primes simultaneously minimizes the number, maximum and product of the distinct prime factors.
* **Theorem 1.2 and Corollary 1.3.** For the infimum of the reciprocal sum, relaxing the problem to that inequality costs at most $6\exp(-10^{-8}(z/\log z)^{1/4})$ for large $y$. A fractional last weight determines a second-order correction. Proposition 10.1 gives an example of a strict gap exceeding $0.009626$ at $y=3$.
* **Theorems 1.4 and 1.5.** Equality of the two infima has a criterion in terms of a finite minimizer and a real support. Adding one new prime takes support at zero to positive density at zero. The arithmetic test still applies. Proposition 9.1 classifies the sign choices on new layers that take the entire old support into the positive-density set. For $k$ added primes a certificate needs at most $2k+1$ layers.

The proof uses the fixed-prime criterion and real density result of [the companion paper](https://github.com/ZEHUALU22/mathematics-research/tree/06c163971e82e833545401de3d517faa6eda2005/number-theory/symmetric-prime-sets). Sections 3–5 construct a simple graph with very accurate prescribed weighted degrees. Sections 6–7 convert the errors to an interior point and obtain a converse bound by a determinant.

For a very small first overshoot, the two possibilities in Theorem 1.1 need not be distinguished by our tests. We give no general bound on the smallest exponents needed, and no claim that the second stopping option occurs infinitely often.

## Reproduction

Use Node.js 20 or later. No packages or network access are required.

~~~
node check-primes.cjs
node check-blocks.cjs
node check-series.cjs
~~~

The first program uses exact arithmetic for the constants, five stopping primes, the strict gap including 2,048 subset sums and 10,920 determinants. The second tests 210 sign laws, 7,620 characteristic-function values, 172,200 distinct pair reservations across four schedules and 192 binary block moves. The third checks 6,595 positions in the moment construction, translated layers, 384 weighted cancellations, 4,094 sign strings and 84 examples in several new coordinates.

These are finite checks. The limiting arguments, existence of the graph and positivity of the densities are proved in the paper. The source was compiled with Tectonic using XeTeX and Latin Modern. The checksums cover the PDF, source and three programs.

## Status

This is a research preprint. No external peer review or priority is claimed. The manuscript describes the limited information available about a related restricted record and acknowledges assistance from OpenAI's Codex. The results are independent of the claims in the arithmetic tensor curve preprint mentioned for background.
