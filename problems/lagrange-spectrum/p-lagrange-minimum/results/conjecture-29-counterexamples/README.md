# Counterexamples to Conjecture 29 on the $p$-Lagrange spectrum

**Benjamin Friedman** · [Parent problem](../../) · Manuscript draft · Exact computation, with Lean-checked arithmetic certificates

[Read the paper](paper/main.pdf) · [LaTeX source](paper/main.tex) · [Exact verifier](paper/check.py) · [Lean certificates](lean/RaneyConj29.lean) · [Lean guide](lean/)

## Statement

Conjecture 29 of Dong, Dupont, O'Dorney and Waitkus is false. At each of the primes below, the minimisers $\xi$ of $\lambda_p(\xi)=\max\{\lambda(\xi),\lambda(p\xi)\}$ have two inequivalent periodic parts, $\lambda(\xi)\ne\lambda(p\xi)$ for every minimiser, and the periodic parts of $\xi$ and $p\xi$ are neither equal nor mutual reversals.

| $p$ | $\min\mathcal{L}_p$ | Smaller of $\lambda(\xi),\lambda(p\xi)$ |
| --- | --- | --- |
| $25357$ | $\sqrt{9828221}/953\approx3.289611$ | $\sqrt{9828221}/955\approx3.282722$ |
| $27827$, $43613$ | $\sqrt{21394325}/1523\approx3.037032$ | $\sqrt{855773}/305\approx3.033049$ |

## Relationship to earlier work

The conjecture and Algorithm 21, used here to establish the minima, are from [the original paper](https://math.colgate.edu/~integers/z47/z47.pdf), whose table covers $p<2000$. The conjecture is numbered 29 in the journal version and 8.2 in [arXiv:2409.15480v1](https://arxiv.org/abs/2409.15480v1). Targeted web searches found no earlier counterexample; this was not an exhaustive literature review. AI assistance is disclosed in the manuscript.

## What is verified, and how

- **Minimality and the full list of minimisers** come from [`paper/check.py`](paper/check.py), which runs Algorithm 21 in exact integer and rational arithmetic for all three primes.
- **Lean** checks arithmetic certificates for $p=25357$ and $27827$ only. It does not define $\lambda$, state the conjecture, prove minimality or cover $p=43613$. This is not a Lean proof of the disproof.
- [`paper/r3_raney_minlp.c`](paper/r3_raney_minlp.c) is a floating-point scanner used for the search. It follows nearly the same algorithm, so it is a consistency check rather than independent proof.
- **Smallest counterexample:** $25357$ is the smallest among the primes in $[2001,60000]$ on which the scan terminated. That rests on the floating-point scan, and four primes ($35677$, $47947$, $48413$, $57947$) did not terminate. `python3 paper/check.py --p9173` checks in exact arithmetic that $p=9173$, which needed the deepest search below $25357$, is not a counterexample.

## Reproduce

From this directory, use Python 3.10 or later (standard library only), Lean 4.37.1, a C compiler and Tectonic. The paper's code font is Menlo where installed (macOS), otherwise DejaVu Sans Mono.

~~~sh
python3 paper/check.py
python3 paper/check.py --p9173   # optional: also checks p = 9173 (about 10 s more)
(cd lean && lean RaneyConj29.lean)
cc -O2 -o /tmp/r3_raney_minlp paper/r3_raney_minlp.c -lm && /tmp/r3_raney_minlp 25357 25357
(cd paper && tectonic main.tex)
~~~

The verifier should end with `ALL 3 COUNTEREXAMPLES VERIFIED.`
