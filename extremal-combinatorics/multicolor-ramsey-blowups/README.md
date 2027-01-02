# Multicolor Ramsey numbers of blowups and the density of graph copies

**ZeHua LU** · Research preprint · 2 January 2027

[Read the paper](multicolor-ramsey-blowups.pdf) · [LaTeX source](multicolor-ramsey-blowups.tex) · [SHA-256 checksums](SHA256SUMS)

The paper proves $q^{c(k+q)}\le r(K_{k,k,k};q)\le q^{C(k+q)}$ for all $q\ge 2$ and $k\ge 1$, with absolute positive constants. The upper bound answers [Girão, Hunter and Wigderson, Conjecture 1.6](https://doi.org/10.19086/aic.2025.10). The lower bound combines earlier triangle results with a random coloring.

For $h$ parts the upper bound is $q^{O(h^5\log(2h)(k+h^2q\log q))}$. The same color supports a law on injective copies with an atom estimate for every projection. For a fixed graph with an edge, the blowup guaranteed by $\gamma N^h$ labeled copies has optimal order $\log(1+NL)/L$ when $L=\log(1/\gamma)>0$ and $L^2\le\eta_h\log N$. Section 5 treats products of finite measures and soft edge weights as well.

The paper does not determine the diagonal two-color clique exponent. The bound for the density of a triangle blowup still has a loss for part sizes much smaller than $L$. All edges inside the parts are unrestricted. The manuscript records the role of Codex in the work. It is a preprint and makes no claim of external review.

## Reading the proof

- Sections 2–5 prove the three-part result. The hidden-vertex argument gives independent measures by deleting a single query from a realized transcript.
- Sections 3–5 also give the graph-density estimates. The optimizer for a transversal remains available after an image is chosen.
- Sections 6–7 use the full conditional distribution of the old clique. The independent measures used for the final sample are constructed in Section 7.5.

## Reproduction

The paper uses standard LaTeX packages and Latin Modern fonts. Compile with Tectonic, or run XeLaTeX at least twice. The three deterministic scripts require Node.js 18 or later and no additional packages or network access.

```sh
tectonic multicolor-ramsey-blowups.tex
node check-deletion.cjs
node check-reflection.cjs
node check-transfer.cjs
```

- [Deletion](check-deletion.cjs) tests 1,844 tiny colorings, 209,490 transcript prefixes and 535,364 path comparisons with exact integer weights. The tests include examples of a strict loss after replacing conditional choices by independent ones.
- [Reflection](check-reflection.cjs) checks 4,096 tensor inequalities, 13,930 pairs of merging identities and 40 channel moments.
- [Transfer](check-transfer.cjs) checks the change of measure on 4,796 atoms from 192 finite examples. It includes zero supports and nonconstant normalizations. It tests identities for given inputs without assuming numerical optimization.

These are checks of finite identities. The theorems, bounds uniform in the parameters and extremal arguments are proved in the text. The checksums refer to the distributed files. PDF builds may differ at the byte level across TeX installations.
