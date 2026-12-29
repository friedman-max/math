# Coxeter groups · Involution prefixes and involution length

[Original source (arXiv:2502.00777v1)](https://arxiv.org/abs/2502.00777) · **Status** Partially resolved (Conjecture 1.3 disproved; Conjecture 1.2 open)

## Question

Let $(W, R)$ be a finite Coxeter system with length function $\ell$. An element $u \in W$ is a *prefix* of $w \in W$ if $w = uv$ with $\ell(w) = \ell(u) + \ell(v)$. Let $\mathcal{IP}(w)$ be the set of involution prefixes of $w$, and let $A(w)$ be the subset of maximal length.

- **Conjecture 1.2 (The Ancestor Conjecture):** Every non-identity element $w \in W$ has $|A(w)| = 1$ (denoting the unique element $a(w)$).
- **Conjecture 1.3:** Assuming Conjecture 1.2, every $w \in W$ has *involution length* $\ell_{\mathrm{inv}}(w) \le \operatorname{rank}(W)$, where $\ell_{\mathrm{inv}}(w)$ is the number of factors in the canonical ancestor decomposition $w = a_1 \cdots a_k$ ($a_i = a(a_i \cdots a_k)$ for $1 \le i < k$, $a_k$ an involution).
- **Section 3 suspicion:** Does $\ell_{\mathrm{inv}}(w) = \ell_{\mathrm{inv}}(w^{-1})$ hold for all $w \in W$?

## Results

| Result | Scope | Verification |
| --- | --- | --- |
| [Counterexamples in exceptional types](results/exceptional-counterexamples/) | **Disproves Conjecture 1.3** in $H_3, F_4, H_4, E_6, E_7$ (exhaustive) and $E_8$ (witness), refutes the Magma $<100{,}000$ claim, and refutes $\ell_{\mathrm{inv}}(w) = \ell_{\mathrm{inv}}(w^{-1})$ starting at $A_3 = S_4$. Zero failures of Conjecture 1.2 across $13{,}212{,}606$ elements. | [Manuscript](results/exceptional-counterexamples/paper/main.pdf) · [Lean 4.37.1 proof ($H_3$)](results/exceptional-counterexamples/lean/HartRowleyH3.lean) · [Exact Python check](results/exceptional-counterexamples/paper/check.py) · [Exhaustive C++ check](results/exceptional-counterexamples/paper/exhaustive.cpp) |

## Remaining questions

1. Does **Conjecture 1.2 (the Ancestor Conjecture)** hold for all finite Coxeter groups, or does it first fail in $E_8$ or higher-rank classical types?
2. Does **Conjecture 1.3** hold for all classical groups $A_n$, $B_n$, and $D_n$ (verified for $A_n \le A_9$, $B_n \le B_7$, $D_n \le D_8$)? Does the observed parity pattern $\max \ell_{\mathrm{inv}}(D_n) = n$ (odd $n$) and $n - 1$ (even $n \ge 4$) hold for all $n \ge 3$?
3. What is $\sup_W \max_{w \in W} \ell_{\mathrm{inv}}(w)/\operatorname{rank}(W)$ across finite irreducible Coxeter groups (or $T_{p,q,r}$ star Coxeter groups)? Already in $H_4$ the ratio reaches $7/4 = 1.75$.
