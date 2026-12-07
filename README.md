# An elementary proof of a square-root bound for Hayes characters

Ruiyi Zhang

DOI: [10.5281/zenodo.24936052](https://doi.org/10.5281/zenodo.24936052)

The inverse roots of a nontrivial Hayes character over the field with three elements satisfy a known square-root bound. This paper gives an elementary proof based on moments of character sums. The theorem has been checked in Lean 4.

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

## Lean

The [Lean package](lean/) includes the challenge statement, solution and build instructions. Theorem 1.1 is `HayesCharacters.weilHayes_moment_bound`. Its axioms are `propext`, `Classical.choice` and `Quot.sound`.

## Citation

Ruiyi Zhang, *An elementary proof of a square-root bound for Hayes characters*, preprint, Zenodo, 2026. https://doi.org/10.5281/zenodo.24936052

```bibtex
@misc{zhang2026hayes,
  author = {Zhang, Ruiyi},
  title = {An elementary proof of a square-root bound for Hayes characters},
  year = {2026},
  publisher = {Zenodo},
  note = {Preprint},
  doi = {10.5281/zenodo.24936052},
  url = {https://doi.org/10.5281/zenodo.24936052}
}
```

## License

The paper is licensed under [CC BY 4.0](LICENSES/CC-BY-4.0.txt). The Lean code is licensed under [Apache-2.0](LICENSES/Apache-2.0.txt).
