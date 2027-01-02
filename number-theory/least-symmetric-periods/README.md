# The least gcd-symmetric period in Erdős's problem and the freedom of its signs

**ZeHua LU** · [Preprint](least-symmetric-periods.pdf) · [LaTeX source](least-symmetric-periods.tex)

Let $f$ be periodic modulo $N>1$, zero on multiples of $N$ and equal to $+1$ or $-1$ elsewhere. We require the ordinary sum $\sum_{m\ge1}f(m)/m$ to vanish and $f(m)$ to depend only on $\gcd(m,N)$. This last requirement means invariance under **every** unit modulo $N$.

## Results

Every such period is an odd square $N=n^2$ with $n\equiv1\pmod4$. The two minimum problems have different answers.

| Restriction | Least root $n$ | Least number of distinct prime factors | Sign table |
|---|---:|---:|---|
| General gcd symmetry | 478637609695245 | 12 | [signs.bin](signs.bin) |
| Gcd symmetry with $n$ squarefree | 307444891294245705 | 14 | [squarefree.bin](squarefree.bin) |

At exactly twelve prime factors, $3^2\cdot5\cdot7\cdot11\cdot13\cdot17\cdot19$ divides $n$. The lower bound covers arbitrarily large prime multiplicities. The last eleven-prime case reduces to 2,987 pairs of a binary matrix and a subset. Six rational inequalities exclude them all.

At the two minima the signs on an explicit set of gcd classes can be prescribed in advance. Each prescription extends to more than the indicated number of distinct witnesses. We count a function and its negative separately.

| Table | Classes including the zero class | Freely prescribed classes | Extensions per prescription | Total witnesses |
|---|---:|---:|---:|---:|
| First | 885735 | 669486 | $2^{142499}$ | $>2^{811985}$ |
| Second | 4782969 | 4162618 | $2^{449783}$ | $>2^{4612401}$ |

Section 6 gives the encoding. Each bit records a full gcd class, indexed by $d=N/\gcd(m,N)$. The exponents of $d$ are mixed-radix digits in increasing order of the prime, with 3 least significant. Omit $d=1$ and read bits from low to high within each byte. A set bit gives a negative sign. Section 7 specifies the free positions and the exact checks on [reservoirs.json](reservoirs.json). The programs verify the tables directly. The floating-point searches used to discover them are unnecessary for the proofs.

## Reproduction

Use Node.js 18 or later in this directory. All five programs use only built-in modules.

```sh
node check-support.cjs
node check-squarefree-lower.cjs
node check-minimum.cjs
node check-squarefree.cjs
node check-freedom.cjs
```

| Program | What it verifies |
|---|---|
| [Prime support](check-support.cjs) | Prime comparisons, subset and symmetric matrix enumeration, six rational bounds, minimum general root |
| [Squarefree lower bound](check-squarefree-lower.cjs) | Three truncated coordinates, four rational prices and minimum squarefree root |
| [First table](check-minimum.cjs) | File integrity, class counts, mass and all twelve first moments |
| [Second table](check-squarefree.cjs) | File integrity, class counts, mass and all fourteen first moments |
| [Sign freedom](check-freedom.cjs) | A second traversal, disjoint corrections, integer intervals, binary lifting, fourth-moment bounds and extension counts |

The [SHA256 checksums](SHA256SUMS) cover the PDF, TeX source, programs and three data files. Build the PDF with `tectonic least-symmetric-periods.tex` or XeLaTeX with Latin Modern.

## Context and disclosure

The [counterexample paper](https://github.com/ZEHUALU22/mathematics-research/tree/443efa0b77c203b070a8d3b5ecd1327df0b4c7b0/number-theory/erdos-periodic-series) treats the original question recorded by [Livingston, p. 430](https://doi.org/10.4153/CMB-1965-029-2). The [paper on exceptional periods](https://github.com/ZEHUALU22/mathematics-research/tree/4e5ade1590b82b4f1fe64f8819ae78becb8e9b76/number-theory/exceptional-periods) gives $11025$ as the unrestricted minimum. The present paper proves the gcd-symmetric minimum and includes the needed harmonic and congruence arguments.

This is a research preprint. Its proofs use no conjectural input from the arithmetic tensor curve. A [restricted record by Prince Anand](https://doi.org/10.5281/zenodo.25402539), dated 19 December 2026, mentions counterexamples in the public metadata. The text was unavailable for comparison. No priority claim is made. OpenAI's Codex assisted with research, computation, verification and preparation of the paper.
