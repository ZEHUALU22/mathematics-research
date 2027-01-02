# ZeHua Lu — Mathematics Research

Independent researcher in mathematics · [Academic homepage](https://zehualu22.github.io/) · [ORCID](https://orcid.org/0009-0000-2307-5599)

I study extremal problems in combinatorics, probability and number theory. My recent work concerns Gaussian partitions, self-avoiding walks and Ramsey numbers.

[All preprints](https://zehualu22.github.io/research.html) · [RSS feed](https://zehualu22.github.io/feed.xml)

The preprints below are grouped by subject. PDF and TeX links open files in this repository. Where available, DOI links lead to the archived version and supplementary materials on Zenodo.

[Gaussian analysis and voting](#gaussian-analysis-and-voting) · [Probability](#probability) · [Number theory](#number-theory) · [Extremal combinatorics](#extremal-combinatorics) · [Algebraic geometry](#algebraic-geometry) · [Mathematical physics](#mathematical-physics)

[BibTeX citations](references.bib) · [SHA-256 checksums](SHA256SUMS)

## Gaussian analysis and voting

### [The three-cell standard simplex conjecture at positive correlation](gaussian-analysis/Triod.pdf)

For three equal cells, the paper identifies the optimal Gaussian partition at every positive correlation and characterizes equality.

2026-12-14 · [PDF](gaussian-analysis/Triod.pdf) · [DOI 10.5281/zenodo.25177958](https://doi.org/10.5281/zenodo.25177958)

### [Balanced counterexamples to the Standard Simplex and Plurality is Stablest conjectures](gaussian-analysis/reserve_revised.pdf)

For each fixed positive correlation and sufficiently many labels, the paper constructs balanced counterexamples to both conjectures.

2026-12-16 · [PDF](gaussian-analysis/reserve_revised.pdf) · [DOI 10.5281/zenodo.25276618](https://doi.org/10.5281/zenodo.25276618)


## Probability

### [The ratio limit for self-avoiding walks on the square lattice](https://zehualu22.github.io/papers/self-avoiding-walks.html)

2026-12-21 · [DOI 10.5281/zenodo.25477912](https://doi.org/10.5281/zenodo.25477912)

### [Growth of the renewal function for square-lattice bridges](https://zehualu22.github.io/papers/lattice-bridges.html)

2026-12-21 · [DOI 10.5281/zenodo.25478353](https://doi.org/10.5281/zenodo.25478353)

## Number theory

### [Rough periods in Erdős's harmonic problem with gcd symmetry](number-theory/rough-symmetric-periods/)

If every prime factor of a gcd-symmetric exceptional period is at least $y$, how small can the largest prime factor be? The minimum is asymptotic to $y^a$, where $a=3.631928\ldots$ satisfies $2\log a+a(\log a-2)=0$. For sufficiently large $y$, one initial segment of the primes starting at the first prime at least $y$ simultaneously minimizes the number, maximum and product of the distinct prime factors.

Using the [fixed-prime criterion and density theorem](number-theory/symmetric-prime-sets/), the paper bounds the error in relaxing the reciprocal-sum problem to a first-moment inequality. It gives an equality criterion and proves a strict gap exceeding $0.009626$ at $y=3$.

2027-01-02 · 24 pages · [PDF](number-theory/rough-symmetric-periods/rough-symmetric-periods.pdf) · [LaTeX](number-theory/rough-symmetric-periods/rough-symmetric-periods.tex) · [Full archive with three checks](number-theory/rough-symmetric-periods/rough-symmetric-periods-v1.zip)

### [Prime sets, sign counts and a sharp extension theorem for Erdős's periodic harmonic problem](number-theory/symmetric-prime-sets/)

Which sets of odd primes can occur in a period admitting a gcd-symmetric sign function with vanishing harmonic sum? The paper gives a local condition and a density criterion. For a fixed admissible set $P$, let $n$ have precisely these prime factors, all with sufficiently large exponents, and put $g=\gcd_{p\in P}(p-1)$. For a new odd prime $q$, the period $(nq)^2$ works exactly when $q<n$ and $nq\equiv1\pmod{2g}$.

The paper also determines the leading loss in the number of free signs and in the logarithm of the solution count. A counterexample shows why the sharper counting formula needs a restriction on how uneven the exponents can be.

2027-01-02 · 19 pages · [PDF](number-theory/symmetric-prime-sets/symmetric-prime-sets.pdf) · [LaTeX](number-theory/symmetric-prime-sets/symmetric-prime-sets.tex) · [Full archive with two checks](number-theory/symmetric-prime-sets/symmetric-prime-sets-v1.zip)

### [The least gcd-symmetric period in Erdős's problem and the freedom of its signs](number-theory/least-symmetric-periods/)

When the signs depend only on the gcd with the period $N=n^2$, the least period is $478637609695245^2$ and at least 12 distinct prime factors are necessary. If $n$ must be squarefree, the least root is $307444891294245705$ and the minimum number of distinct prime factors is 14.

At the two minima one may freely prescribe signs on 669,486 and 4,162,618 gcd classes, respectively. The paper gives lower bounds on the number of extensions of every prescription. The [companion paper](number-theory/exceptional-periods/) treats the unrestricted minimum.

2027-01-02 · 16 pages · [PDF](number-theory/least-symmetric-periods/least-symmetric-periods.pdf) · [LaTeX](number-theory/least-symmetric-periods/least-symmetric-periods.tex) · [Full archive with sign tables and five checks](number-theory/least-symmetric-periods/least-symmetric-periods-v1.zip)

### [The least exceptional period and two counting laws for Erdős's periodic harmonic series](number-theory/exceptional-periods/)

The least exceptional period is $11025=105^2$. No witness at this period depends only on the gcd with the period. Up to $x$, the number of exceptional periods has order $\sqrt{x}/(\log x)^{\lambda_2}$, where $\lambda_2=0.4191927354\ldots$. Those admitting a gcd-symmetric witness have order $\sqrt{x}/\log x$. The paper leaves the least symmetric period undetermined.

The paper also determines a sharp limsup for the largest prime factor and the joint limit region for the largest $k$ prime factors. It uses Sections 3 and 4 of the [companion preprint](number-theory/erdos-periodic-series/). The [reading guide](number-theory/exceptional-periods/README.md) explains the shared proofs and discusses Prince Anand’s earlier restricted record.

2027-01-02 · 27 pages · [PDF](number-theory/exceptional-periods/exceptional-periods.pdf) · [LaTeX](number-theory/exceptional-periods/exceptional-periods.tex) · [Source, PDF and seven checks](number-theory/exceptional-periods/exceptional-periods-v1.zip)

### [A counterexample to Erdős's conjecture on periodic harmonic series](number-theory/erdos-periodic-series/)

The paper constructs a periodic function whose harmonic series sums to zero even though its values are signs off the zero residue class. It proves that every exceptional period is an odd square and that the number of distinct exceptional periods up to $x$ is $x^{1/2+o(1)}$. The argument uses no conjectural input. The [reading guide](number-theory/erdos-periodic-series/README.md) discusses the scope of the construction and the earlier restricted record by Prince Anand.

2027-01-02 · 15 pages · [PDF](number-theory/erdos-periodic-series/erdos-periodic-series.pdf) · [LaTeX](number-theory/erdos-periodic-series/erdos-periodic-series.tex) · [Source, PDF and four checks](number-theory/erdos-periodic-series/erdos-periodic-series-v1.zip)

### [Algebraic relations among Hurwitz zeta derivatives at integers](number-theory/hurwitz-derivatives/)

The results are **conditional on the comparison and rank theorems of Paper XXIX** of OpenAI’s *The arithmetic tensor curve*. Under the stated hypotheses, differentiated distribution relations determine all algebraic relations on complete denominator grids. For first derivatives, the paper derives Conjectures 1 and 6 of Muñoz and Pérez-Marco and answers their joint independence question.

2027-01-02 · 23 pages · [PDF](number-theory/hurwitz-derivatives/hurwitz-derivatives.pdf) · [LaTeX](number-theory/hurwitz-derivatives/hurwitz-derivatives.tex) · [Source, PDF and five checks](number-theory/hurwitz-derivatives/hurwitz-derivatives-v1.zip)

### [The least prime missing from a short product: A logarithmic exceptional set and the structure of extremal clusters](number-theory/Erdos1181.pdf)

2026-12-23 · [PDF](number-theory/Erdos1181.pdf) · [DOI 10.5281/zenodo.25556706](https://doi.org/10.5281/zenodo.25556706)

### [Prime divisors of quotients of consecutive products and a problem of Erdős](number-theory/erdos-686/Erdos686/)

2026-12-22 · 30 pages · [PDF](number-theory/erdos-686/Erdos686/Erdos686.pdf) · [Lean 4](number-theory/erdos-686/Erdos686/BlockATG/) · [Original ZIP](number-theory/erdos-686/Erdos686-paper-and-Lean-revised.zip) · [DOI 10.5281/zenodo.25519038](https://doi.org/10.5281/zenodo.25519038)

The preprint gives negative answers to Erdős problem 686 and its square variant. The [reading guide](number-theory/erdos-686/Erdos686/#formal-scope) identifies the results covered by Lean.

### [Hilbert Functions and Low-Degree Coverings of Finite Sets of Integral Points](number-theory/hilbert-coverings.pdf)

How much does the rank of a polynomial evaluation matrix tell us about a finite set of integral points? The paper uses this rank to bound the degrees and dimensions of varieties covering the set, combining generic projections with interpolation in finite local algebras.

2026 · 19 pages · [PDF](number-theory/hilbert-coverings.pdf) · [TeX source](number-theory/hilbert-coverings.tex)

### [Universal lower bounds for the lonely runner problem](number-theory/lonely.pdf)

Uniform separation bounds for runners on a circle, including a positive lower bound on the proportion of time spent isolated.

2026-12-14 · [PDF](number-theory/lonely.pdf) · [DOI 10.5281/zenodo.25190405](https://doi.org/10.5281/zenodo.25190405)

### [Signed repunits and the Nagell–Ljunggren equation](number-theory/signed-repunits.pdf)

The main classification is conditional on Hypothesis D. The short-exponent and diagonal results are independent of that hypothesis.

2026-12-16 · [PDF](number-theory/signed-repunits.pdf) · [DOI 10.5281/zenodo.25247278](https://doi.org/10.5281/zenodo.25247278)


## Extremal combinatorics

### [Multicolor Ramsey numbers of blowups and the density of graph copies](extremal-combinatorics/multicolor-ramsey-blowups/)

For the complete tripartite graph with three parts of size $k$, the preprint proves $q^{c(k+q)} \le r(K_{k,k,k};q) \le q^{C(k+q)}$ for all $q\ge 2$ and $k\ge 1$, with absolute constants $C>c>0$. The upper bound resolves [Conjecture 1.6 of Girão, Hunter and Wigderson](https://doi.org/10.19086/aic.2025.10). The lower bound combines known triangle bounds with a random coloring.

For a fixed graph $H$ with $h$ vertices and at least one edge, the paper also determines the optimal order of the blowup size guaranteed by at least $\gamma N^h$ labeled injective copies in an $N$-vertex graph. For sufficiently large $N$ and feasible densities with $L=\log(1/\gamma)>0$ and $L^2\le\eta_h\log N$, this order is $\log(1+NL)/L$.

2027-01-02 · 18 pages · [PDF](extremal-combinatorics/multicolor-ramsey-blowups/multicolor-ramsey-blowups.pdf) · [LaTeX](extremal-combinatorics/multicolor-ramsey-blowups/multicolor-ramsey-blowups.tex) · [Full archive with three checks](extremal-combinatorics/multicolor-ramsey-blowups/multicolor-ramsey-blowups-v1.zip)

### [An exponential gap between random and deterministic online Ramsey numbers](extremal-combinatorics/online-ramsey/online.pdf)

For all sufficiently large $k$, forcing a monochromatic clique of order $k$ takes more than $2^{(2/3+\eta)k}$ queries for some absolute $\eta>0$. Against independent replies, even with an optimized bias, the median budget is $2^{2k/3+O(\log k)}$. Painter creates this exponential gap by adjusting the color probabilities when large common neighborhoods appear.

2026-12-31 · 17 pages · [PDF](extremal-combinatorics/online-ramsey/online.pdf) · [LaTeX source](extremal-combinatorics/online-ramsey/Online_Ramsey_TeX.zip) · [Research archive with verification code and notes](extremal-combinatorics/online-ramsey/Online_Ramsey_Research.zip) · [DOI 10.5281/zenodo.25829007](https://doi.org/10.5281/zenodo.25829007)

### [The Size of Universal Families for Submodular Maximization](extremal-combinatorics/submodular-testing.tex)

How many subsets of an $n$-element set suffice to capture a fraction $\gamma$ of the maximum of every nonnegative submodular function? For fixed $1/4<\gamma<1$, the paper determines the exponential rate of the minimum family size $M(n,\gamma)$, where $H_2$ denotes binary entropy.

$$\log_2 M(n,\gamma)=n\bigl(1-H_2(\sqrt{\gamma})\bigr)+O(\sqrt{n}\log n).$$

For every fixed $0<\varepsilon<1/4$, a polynomial-size family achieves $1/4-\varepsilon$.

2026-12-30 · 29 pages · [TeX source](extremal-combinatorics/submodular-testing.tex)

### [A Square-Root Transition in the Typical Structure of Clique-Free Graphs](extremal-combinatorics/growing-cliques/cliques.pdf)

When does a typical labelled $K_r$-free graph stop being $(r-1)$-partite? The paper locates the transition within $O(\log\log N)$ of $2\log_2 N-2\sqrt{\log_2 N/\ln 2}$. On the multipartite side, the proper partition is typically unique up to permutation, giving a relative enumeration formula.

2026-12-29 · 16 pages · [PDF](extremal-combinatorics/growing-cliques/cliques.pdf) · [LaTeX](extremal-combinatorics/growing-cliques/cliques.tex) · [Complete source and PDF](extremal-combinatorics/growing-cliques/Submission.zip) · [DOI 10.5281/zenodo.25743865](https://doi.org/10.5281/zenodo.25743865)

### [Interior vertices of the cube and strict majorities in union-closed families](extremal-combinatorics/union-closed-majorities.pdf)

The paper lowers the sufficient cube density for a strict majority from **1/20 to 1/24**. If a union-closed family $\mathcal F$ has a union of size $n>0$ and $|\mathcal F\cup\{\varnothing\}|\ge 2^n/24$, some element occurs in more than half the sets unless the family consists of all unions of blocks of a partition. The proof sharpens edge isoperimetry by counting interior vertices.

2026-12-27 · [PDF](extremal-combinatorics/union-closed-majorities.pdf)

### [Norm orbits and two-column descent for diagonal Ramsey numbers](extremal-combinatorics/diagonal-ramsey/ramsey.pdf)

2026-12-24 · Second edition · [PDF](extremal-combinatorics/diagonal-ramsey/ramsey.pdf) · [DOI 10.5281/zenodo.25605688](https://doi.org/10.5281/zenodo.25605688)

**Lower bound.** The logarithmic coefficient increases from **0.5002 to 5/6** in the limit inferior. The leading term remains $kL_k$, where $L_k=(\sqrt{2}/e)2^{k/2}$. Part I proves

$$\liminf_{k\to\infty}\frac{R(k,k)/L_k-k}{\ln k}\ge\frac56.$$

**Conditional upper bound.** The exponent bounding $\limsup_{k\to\infty}\ln R(k,k)/k$ falls from **1.08096 to 1.07518**. Under the unproved joint Gaussian comparison in Hypothesis 12.3, Theorem 12.1 gives $\limsup_{k\to\infty}R(k,k)^{1/k}\le e^{1.07518}<2.930520347$. Part I is independent of this hypothesis.

Previous version only · [v3 paper](https://doi.org/10.5281/zenodo.25588365) · [v3 TeX source](extremal-combinatorics/diagonal-ramsey/archive/v3/Ramsey_v3_source.zip)

### [Nine-vertex certificates and finite optimizers for Turán's tetrahedron problem](extremal-combinatorics/tetrahedron.pdf)

A nine-vertex integer certificate gives an upper bound of 0.557073 on the tetrahedron density. The conjectured value is 5/9.

2026-12-17 · [PDF](extremal-combinatorics/tetrahedron.pdf) · [DOI 10.5281/zenodo.25323190](https://doi.org/10.5281/zenodo.25323190)

## Algebraic geometry

### [Hilb–Quot and Chern filtrations for generic plane branches](algebraic-geometry/Hilb-Quot.pdf)

2026-12-23 · [PDF](algebraic-geometry/Hilb-Quot.pdf) · [DOI 10.5281/zenodo.25556709](https://doi.org/10.5281/zenodo.25556709)

## Mathematical physics

### [Weak-field longitudinal susceptibility of three-dimensional random forests](mathematical-physics/weak_field_manuscript.pdf)

2026-12-23 · [PDF](mathematical-physics/weak_field_manuscript.pdf) · [DOI 10.5281/zenodo.25556704](https://doi.org/10.5281/zenodo.25556704)

## Rights

© 2026 ZeHua Lu. All rights reserved for original material. Third-party materials retain their respective licenses. Please cite the version DOI where available.
