# Prime sets, sign counts and a sharp extension theorem for Erdős's periodic harmonic problem

ZeHua LU · Research preprint · January 2027

[Paper](symmetric-prime-sets.pdf) · [LaTeX source](symmetric-prime-sets.tex) · [Checksums](SHA256SUMS)

We ask for a periodic function equal to zero exactly on the multiples of its period, constant and equal to a sign on each other gcd class, whose harmonic series converges to zero. We count both signs of a solution.

## Main results

* Theorem 1.1 characterizes which finite sets of odd primes occur by a local condition and positivity at the origin of a smooth real density. For an admissible set $P$, write $g=\gcd_{p\in P}(p-1)$. At sufficiently high exponents the allowed periods are exactly the squares $n^2$ with $n\equiv1\pmod{2g}$.
* Theorem 1.3 computes the leading losses in the logarithm of the number of solutions and in the number of freely prescribable gcd classes. It gives a more precise counting formula subject to a bound on the longest axis. Section 5 shows that the precise formula can fail without such a restriction.
* Theorem 1.4 allows one new odd prime $q$ of unrestricted size. If $n$ has prime set $P$ and all its exponents are sufficiently large, then $(nq)^2$ works exactly when $q<n$ and $nq\equiv1\pmod{2g}$. The core $n^2$ need not work. Theorem 10.1 treats fixed outside factors.

For the two explicit minimum examples see [the companion paper and sign tables](https://github.com/ZEHUALU22/mathematics-research/tree/8c399cca9f8af7e745d08dc7fb7ed31c3a8bfead/number-theory/least-symmetric-periods). The new existence results are asymptotic. They supply no numerical threshold for the first permissible exponent vector and no finite general test of positivity of the density.

## Verification

Use Node.js 20 or later. Neither program needs packages or network access.

```sh
node check-lattice.cjs
node check-transition.cjs
```

The first program checks 600 divisor boxes and 37,200 individual columns. It tests 47,232 pairs of outside congruences and 607 constructions of compatible moment residues, including 112 at the nearest allowed class. Formal odd values of $q$ are included for the arithmetic checks. The second program enumerates signed sums on six small boxes. It compares the inverse integer transition with direct enumeration on 627 target vectors, including nonzero targets.

These finite checks concern identities used in the proofs. No admissibility of the small test sets is assumed. The analytic estimates and existence proofs are in the paper. The source was compiled with Tectonic using XeTeX and Latin Modern fonts. The checksums cover the PDF, source and programs.

## Status

This is a research preprint. External peer review and priority are not claimed. The manuscript notes the limited public information about a related restricted record, its relation to earlier papers and the use of OpenAI's Codex. Its results are independent of the unverified claims in the arithmetic tensor curve preprint cited for background.
