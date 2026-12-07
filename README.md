# An elementary proof of a square-root bound for Hayes characters

This Lean formalization bounds the inverse roots associated with characters over the field with three elements. The estimate applies to arbitrary monic moduli and to any number of leading coefficients. Its proof uses moments of the extended character sums.

## Background

This bound is not new. It follows from Weil's Riemann hypothesis for curves over finite fields, as observed by Rhin (G. Rhin, *Répartition modulo 1 dans un corps de séries formelles sur un corps fini*, Dissertationes Math. 95, 1972), and Gorodetsky states the factorization and the inverse-root bound for these characters (O. Gorodetsky, Mathematika 66 (2020), 373–394, https://doi.org/10.1112/mtk.12032, equations (3.6)–(3.7) of arXiv:1810.00483v2). Over $`\mathbb F_3`$ the classical result is sharper and gives $`|\alpha|\in\{1,\sqrt3\}`$; the theorem below keeps only the upper bound. What is new, in the paper and in this formalization, is an elementary proof: a point count of Stepanov–Bombieri type (S. A. Stepanov 1969; E. Bombieri, Séminaire Bourbaki, Exp. 430, 1974) on explicit towers of Artin–Schreier and Kummer extensions, which does not use the Riemann hypothesis for curves.

## Main theorem

Let $`M`$ be a monic polynomial over $`\mathbb F_3`$, let $`\ell\geq 0`$ be an integer, and let $`\chi`$ be a nontrivial complex character of

```math
(\mathbb F_3[t]/(M))^\times \times \bigl(1+u\mathbb F_3[u]/(u^{\ell+1})\bigr).
```

For a monic polynomial $`P`$, set $`\chi(P)=0`$ when the residue of $`P`$ modulo $`M`$ is a nonunit. Otherwise evaluate $`\chi`$ on that residue and on the class of $`u^{\deg P}P(u^{-1})`$ modulo $`u^{\ell+1}`$.

There is a list $`\alpha_1,\ldots,\alpha_b`$ with $`b\leq\max(\deg M+\ell-1,0)`$ and $`|\alpha_i|\leq\sqrt3`$ for each entry such that for every integer $`n\geq0`$,

```math
[z^n]\prod_{i=1}^b(1-\alpha_i z)
  = \sum_{\substack{P\ \mathrm{monic}\\\deg P=n}}\chi(P).
```

The Lean declaration is `HayesCharacters.weilHayes_moment_bound`, of type `HayesCharacters.MomentBounds.WeilHayesF3Le`.

Lean uses `ZMod 3` for the field with three elements. The hypothesis `M.Monic` says that the modulus is monic, and `χ ≠ 1` excludes the trivial character. The type `HayesCharacters.MomentBounds.FullBoxChar` uses the finite residue units and the truncated units with constant coefficient one. In the length bound, subtraction of one is natural-number subtraction, so the bound equals the maximum of `deg M + ℓ − 1` and zero.

For every natural degree, including zero, Lean equates the corresponding coefficient of `HayesCharacters.inverseRootPolynomial` to a sum over `HayesCharacters.monics` in that degree. The weight `HayesCharacters.MomentBounds.fullBoxValue` evaluates the residue class and the truncated reverse polynomial and is zero on nonunit residues.

## Build

The Lean toolchain and Mathlib revisions are pinned in `lean-toolchain` and `lake-manifest.json`.

```sh
sha256sum -c SOURCE-SHA256SUMS
lake -R -Kstrict=true build Solution SolutionAxioms
lake -R build Challenge
lake env leanchecker Solution
```
