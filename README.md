# Mathematical research · Max Friedman

## The sharp threshold for rainbow $K_{2,3}$

**The sharp admissible threshold is $t=6$, or 37 vertices.** Colour the edges of the complete graph $K_{6t+1}$ so that every vertex has exactly $t$ incident edges of each of six colours. For every $t\ge 6$, some copy of $K_{2,3}$ has all six edges in different colours.

At $t=4$, colouring pairs of points in the affine plane of order five by direction gives a balanced colouring of $K_{25}$ with no such copy. Odd $t$ are impossible because each colour class is regular on an odd number of vertices and its degree sum must be even.

[6l5uar](https://github.com/6l5uar/erdos-811/blob/ded387a96ee321762f722434760ebe228e4675a5/lean/Erdos811/K23m6.lean#L690-L694) proved unrestricted forcing for $t\ge1048$. [QingCaiA](https://github.com/QingCaiA/balanced-six/blob/84d805573034fd261ff286a731ce52a16e60ae95/PAPER.md#L10-L20) obtained the sharp cutoff with an additional neighbourhood condition. The theorem here allows arbitrary balanced six-colourings, including the 521 even degrees from 6 through 1046.

This settles the $K_{2,3}$ case of [Erdős problem #811](problems/erdos/811/). The general classification remains open.

**Lean 4 verified · Manuscript draft.** The formal theorem covers both the counterexample and the upper bound. The finite checks rely on the Lean compiler.

[Read the paper](problems/erdos/811/results/rainbow-k23/paper/main.pdf) · [View the theorem](problems/erdos/811/results/rainbow-k23/lean/formal/Rainbow.lean) · [Verify the proof](problems/erdos/811/results/rainbow-k23/lean/) · [Result and prior work](problems/erdos/811/results/rainbow-k23/)

## Research index

| Problem | Result | Status |
| --- | --- | --- |
| [Erdős #811](problems/erdos/811/) | [Rainbow $K_{2,3}$ in balanced six-colourings](problems/erdos/811/results/rainbow-k23/) | Lean verified · Draft |
| [Lowest point of the $p$-Lagrange spectrum](problems/lagrange-spectrum/p-lagrange-minimum/) | [Counterexamples to Conjecture 29](problems/lagrange-spectrum/p-lagrange-minimum/results/conjecture-29-counterexamples/) | Exact computation · Draft |

[Citation](CITATION.cff) · [Contributing](CONTRIBUTING.md)

## Licensing

These grants apply only to the original material listed below and only to the extent that the rights holders can license it. Paths below are relative to the [rainbow $K_{2,3}$ result](problems/erdos/811/results/rainbow-k23/).

| Material | License |
| --- | --- |
| Original code in all `.lean` files under [lean/](problems/erdos/811/results/rainbow-k23/lean/) and [paper/check.py](problems/erdos/811/results/rainbow-k23/paper/check.py) | [MIT](LICENSES/MIT.txt) |
| Original manuscript by Max Friedman, *The sharp threshold for rainbow $K_{2,3}$ in balanced six-colourings*, in [LaTeX](problems/erdos/811/results/rainbow-k23/paper/main.tex) and [PDF](problems/erdos/811/results/rainbow-k23/paper/main.pdf) | [Creative Commons Attribution 4.0 International](LICENSES/CC-BY-4.0.txt) |

Third-party material retains its own terms, including any third-party content embedded in a covered file. Neither grant extends to other material, including certificate data, documentation, templates, build metadata or social preview assets. If the origin or scope of a particular item is unclear, confirm its terms with the relevant rights holder before relying on either license.
