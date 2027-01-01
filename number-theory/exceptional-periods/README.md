# The least exceptional period and two counting laws for Erdős's periodic harmonic series

**ZeHua LU** · [Preprint](exceptional-periods.pdf) · [LaTeX source](exceptional-periods.tex)

For an integer $N>1$, consider $N$-periodic functions with values $+1$ or $-1$ on every nonzero residue class and zero on multiples of $N$. A period is exceptional when one of these functions has ordinary harmonic sum zero. A symmetric period admits such a function depending only on the gcd with $N$. The original question is recorded on [p. 430 of Livingston's 1965 paper](https://doi.org/10.4153/CMB-1965-029-2).

## Results

* **Minimum.** The least exceptional period is $11025=105^2$. Table 1 on page 7 specifies all signs using three quadratic characters. No symmetric witness exists at this period. Every square of a product of consecutive odd primes starting at 3 and ending at or beyond 7 is exceptional.
* **Counts.** If $E(x)$ and $G(x)$ count distinct exceptional and symmetric periods up to $x$, respectively, then
  $$ E(x)\asymp\frac{\sqrt x}{(\log x)^{\lambda_2}},\qquad G(x)\asymp\frac{\sqrt x}{\log x}. $$
  Here $\lambda_2=0.4191927354003981\ldots$ is the quadratic sieve exponent in [Weingartner's Theorem 3](https://arxiv.org/abs/1605.05204). The estimates are two-sided bounds up to constants. They persist when the square root of the period is required to be squarefree. In particular $G(x)/E(x)$ tends to zero.
* **Largest prime.** Write $N=n^2$, let $P(n)$ be the largest prime factor of $n$ and let $\gamma$ be Euler's constant. Over exceptional periods the limit superior of $P(n)/(n\log\log n)^{2/3}$ is $(2e^{2\gamma}/\pi^2)^{1/3}$. The paper gives the exact variants for bounded prime multiplicities. Over symmetric periods $P(n)\le\sqrt n$, and the ratio can tend to 1 even for squarefree $n$.
* **Joint range.** For any fixed number $k$ of largest prime factors, counted with multiplicity, Theorem 1.4 describes the entire set of limit points of their logarithms divided by $\log n$. Every open set meeting this polytope captures the full order of magnitude of the corresponding count.

## Related work and status

The [companion preprint](https://github.com/ZEHUALU22/mathematics-research/tree/443efa0b77c203b070a8d3b5ecd1327df0b4c7b0/number-theory/erdos-periodic-series) gives a larger explicit symmetric example and establishes the odd-square obstruction. The present paper uses its integral distribution theorem (Section 3) and includes the proof of its two-factor construction (Section 4) to explain the freedom to prescribe signs. The counting argument allows a necessary condition on a whole suffix of primes and sufficient conditions depending on earlier selections.

This research preprint uses no conjectural input or theorem from the arithmetic tensor curve. An earlier [restricted record by Prince Anand](https://doi.org/10.5281/zenodo.25402539), dated 19 December 2026, mentions counterexamples in its public metadata. Its text was unavailable for comparison. No priority claim is made. The least symmetric period and asymptotic leading constants for the counts remain undetermined here.

## Reproduction

Compile with `tectonic exceptional-periods.tex` or XeLaTeX with Latin Modern, rerunning to resolve references. Use Node.js 18 or later. The programs require only built-in modules. Keep the TeX file alongside the programs.

```sh
node check-minimum.cjs
node check-weights.cjs
node check-seed.cjs
node check-congruences.cjs
node check-all-primes.cjs
node check-extreme.cjs
node check-exponent.cjs
```

| Check | Scope |
| --- | --- |
| [Minimum](check-minimum.cjs) | Reads Table 1 from TeX, compares every residue against two other encodings, checks the 11 vanishing coefficients, the 5,040 unit equations and the numerical obstruction through ten primes |
| [Character weights](check-weights.cjs) | Checks the eight cases in Table 2 and the first prime insertion range |
| [Starting modulus](check-seed.cjs) | Reconstructs Table 3, its deletion test, the two starting factors and the initial switches at 3 and 9 |
| [Congruences](check-congruences.cjs) | Exhausts the residue types in the induction on prime factors in Section 6 |
| [Old moments](check-all-primes.cjs) | Sieves the 6,570 twin pairs, expands the 2,190 basic polynomials, checks 59,130 disjoint support allocations and tests a two-level arithmetic example |
| [Extremal factors](check-extreme.cjs) | Checks the illustrative prime and the finite gap estimates for the six initial primes in Section 11 |
| [Exponent](check-exponent.cjs) | Reproduces the two rigorous interval evaluations in Appendix A with integer arithmetic |

These finite checks do not enumerate the enormous sign tables in the inductive existence proofs. The general arguments and error estimates are in the paper. OpenAI’s Codex assisted with research, drafting and computational checks. [SHA256SUMS](SHA256SUMS) lists hashes for the PDF, TeX file and all seven programs.
