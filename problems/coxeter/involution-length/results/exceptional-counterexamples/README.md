# Counterexamples to the involution-length bound in finite Coxeter groups

**Benjamin Friedman** · [Parent problem](../../) · Manuscript complete · Lean 4 verified ($H_3$)

[Read the paper](paper/main.pdf) · [LaTeX source](paper/main.tex) · [Lean formalization](lean/HartRowleyH3.lean) · [Verification guide](lean/) · [Exact Python check](paper/check.py)

## Statement

Conjecture 1.3 of Hart and Rowley ([arXiv:2502.00777v1](https://arxiv.org/abs/2502.00777)) asserts that if every non-identity element of a finite Coxeter group $W$ has a unique maximal-length involution prefix (Conjecture 1.2, the *ancestor property*), then the length $\ell_{\mathrm{inv}}(w)$ of the resulting canonical ancestor decomposition satisfies $\ell_{\mathrm{inv}}(w) \le \operatorname{rank}(W)$.

We disprove Conjecture 1.3 in six irreducible finite Coxeter groups: $H_3$ ($3/120$), $F_4$ ($50/1{,}152$), $H_4$ ($1{,}746/14{,}400$), $E_6$ ($160/51{,}840$), $E_7$ ($10{,}997/2{,}903{,}040$), and $E_8$ (explicit witness with $\ell=18$, $\ell_{\mathrm{inv}}=11 > 8$). The minimal counterexample occurs in $H_3$ ($\operatorname{rank}=3$, $|W|=120$), where
$$w = s_2 s_1 s_3 s_2 s_3 s_2 s_1 = (s_2 s_1 s_3 s_2)(s_3)(s_2)(s_1)$$
has $\ell(w)=7$, $\ell_{\mathrm{inv}}(w)=4 > 3$, and suffix involution length $\ell_{\mathrm{inv}}(w^{-1})=3$. In $H_4$, 190 elements violate the bound under *both* prefix and suffix conventions simultaneously, and six elements attain $\ell_{\mathrm{inv}}(w)=7$ (ratio $7/4=1.75$).

## Relationship to earlier work

Hart and Rowley ([arXiv:2502.00777v1](https://arxiv.org/abs/2502.00777), 2 February 2025) proved Conjectures 1.2 and 1.3 for Coxeter elements, reported a Magma verification for all finite Coxeter groups of order $< 100{,}000$, and suspected $\ell_{\mathrm{inv}}(w) = \ell_{\mathrm{inv}}(w^{-1})$. Four of our failing groups ($H_3, F_4, H_4, E_6$) have order strictly below $100{,}000$, directly contradicting the Magma claim, and the suffix-equality suspicion fails starting in $A_3 = S_4$ ($4/24$ mismatches). Across $13{,}212{,}606$ distinct elements exhaustively checked (including $A_2$–$A_9$, $B_3$–$B_7$, and $D_4$–$D_8$), Conjecture 1.2 has zero failures and Conjecture 1.3 has zero failures in types $A$, $B$, and $D$.

AI coding and reasoning assistants were used extensively for conjecture screening, exhaustive C/C++ and exact-arithmetic Python verification, auditing, Lean 4 formalization, and manuscript drafting.

## Materials

- [`paper/main.pdf`](paper/main.pdf) — 35-page compiled paper including Appendix A (complete witness table) and Appendix B (verbatim `HartRowleyH3.lean`).
- [`paper/main.tex`](paper/main.tex) — LaTeX source (compiles cleanly via `tectonic main.tex`).
- [`paper/check.py`](paper/check.py) — exact-arithmetic Python verifier for every witness in the paper's table, including $E_8$, with exhaustive audits of $H_3$, $F_4$ and $H_4$. Requires SymPy.
- [`paper/exhaustive.cpp`](paper/exhaustive.cpp) — C++17 program that recomputes every exhaustively searched row of Tables 2 and 3 and exits with an error if any entry differs.
- [`lean/HartRowleyH3.lean`](lean/HartRowleyH3.lean) — standalone Lean 4.37.1 proof (zero Mathlib, zero `sorry`, zero `native_decide`).
- [`lean/lean-toolchain`](lean/lean-toolchain) — pins `leanprover/lean4:v4.37.1`.

## Verification

From `results/exceptional-counterexamples/`:

~~~sh
cd lean
lean HartRowleyH3.lean          # ~14 s, exit 0, zero sorry / zero native_decide
cd ../paper
tectonic main.tex               # produces paper/main.pdf (35 pages)
python3 -m pip install sympy    # needed by check.py (tested with SymPy 1.14.0)
python3 check.py                # witness checks; full audits of H_3, F_4, H_4
g++ -O2 -std=c++17 exhaustive.cpp -o exhaustive
./exhaustive                    # all exhaustive counts; or e.g. ./exhaustive E7 H4
~~~

The Lean proof relies only on standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Exhaustive counts for $A_2$–$A_9$, $B_3$–$B_7$, $D_4$–$D_8$, $H_3$, $F_4$, $H_4$, $E_6$, $E_7$ are listed in Table 2 of the paper and reproduced by `exhaustive.cpp`; $E_8$ was tested via an exact $\mathbb{Q}^8$ wave witness only (not exhaustively), checked in `check.py`.
