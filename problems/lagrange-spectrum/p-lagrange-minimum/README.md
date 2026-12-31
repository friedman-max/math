# Lagrange spectrum · Lowest point of the $p$-Lagrange spectrum

[Original source](https://math.colgate.edu/~integers/z47/z47.pdf) (Dong, Dupont, O'Dorney and Waitkus, *Integers* 25 (2025), #A47; [arXiv:2409.15480](https://arxiv.org/abs/2409.15480)) · [Repository index](../../../) · **Status** Conjecture 29 refuted by exact computation, not peer reviewed

## Question

For irrational $\xi$ let $\lambda(\xi)$ be its Lagrange number, and for a prime $p$ let $\lambda_p(\xi)=\max\{\lambda(\xi),\lambda(p\xi)\}$. Conjecture 29 states that for each prime $p$:

1. the periodic part of the continued fraction of a $\xi$ attaining the minimum $\alpha$ of $\lambda_p$ is unique up to reversal;
2. $\lambda(\xi)=\lambda(p\xi)=\alpha$;
3. the periodic parts of $\xi$ and $p\xi$ are equal or mutual reversals, depending only on $p$.

## Results

| Result | Scope | Verification |
| --- | --- | --- |
| [Counterexamples to Conjecture 29](results/conjecture-29-counterexamples/) | All three assertions fail at $p=25357$, $27827$ and $43613$ | [Manuscript](results/conjecture-29-counterexamples/paper/main.pdf) · [Exact computation](results/conjecture-29-counterexamples/paper/check.py) · [Lean arithmetic certificates](results/conjecture-29-counterexamples/lean/RaneyConj29.lean) |

## Remaining questions

It is not known here whether infinitely many primes violate the conjecture. The source's other conjectures (isolation of the minimum, and the maximum at $p=67$) are not addressed.
