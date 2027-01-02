# Disproof of Gil Alon's semicharacter conjecture via $\mathrm{PSL}(2,19)$

**Benjamin Friedman** · [Parent problem](../../) · Manuscript draft · Lean 4 verified (`2`-torsion triviality) + Python verification

[Read the paper](paper/main.pdf) · [LaTeX source](paper/main.tex) · [Lean 4 proof](lean/AlonPSL2_19.lean) · [Lean guide](lean/) · [Python verifier](paper/verify_psl2_19.py) · [Certificate](paper/psl2_19_cert.txt)

## Statement

Conjecture 1.1 of Gil Alon (*Comm. Algebra* **43**(5) (2015), pp. 1771–1783; [`arXiv:1112.6125v4`](https://arxiv.org/abs/1112.6125)) is false, as is its simple-group subquestion. For $G = \mathrm{PSL}(2,19)$ (order $3420 = 2^2 \cdot 3^2 \cdot 5 \cdot 19$), the only $2$-torsion semicharacter is the trivial one. By Cauchy's theorem, $|\widehat{G}|$ is odd (in fact $|\widehat{G}| = 3^{380}\cdot 5^{171}\cdot 19^{20}$), so $3420 \nmid |\widehat{G}|$.

The same $2$-torsion collapse is also computed for $\mathrm{PSL}(2,q)$ with $q = 27, 29, 37, 43, 53, 59, 61, 67$.

## Relationship to earlier work

Alon proved the conjecture for $S_n$, $A_n$, $\mathrm{GL}(2,q)$, and $U(n,q)$ ($n \le \operatorname{char}\mathbb{F}_q$), and verified groups of order $\le 255$. Positive results for finite groups of nilpotency class $\le 2$ and related $p$-group families were obtained in Okay (2015, [`arXiv:1404.3781`](https://arxiv.org/abs/1404.3781)) and [`lluiseriksson/alon-semicharacters-nilpotent`](https://github.com/lluiseriksson/alon-semicharacters-nilpotent). Targeted web searches and GitHub API searches (including `lefttosolve2/open-math-agents` and related AI-math registries) found no prior counterexample; this was not an exhaustive literature review. AI assistance is disclosed in the manuscript.

## What is verified, and how

- **Lean 4.37.1** ([`lean/AlonPSL2_19.lean`](lean/AlonPSL2_19.lean), zero Mathlib, zero `sorry`/`native_decide`/custom axioms) formally proves: canonical matrix model and group axioms for $\mathrm{PSL}(2,19)$, exact cardinality `card_PSL2_19 : allCanonSL2.length = 3420` (`nodup` + completeness), Cayley–Hamilton trace/order classification, validity of all $171$ involutions and $171$ commuting $V_4$ triples, $C B = I_{171} \pmod 2$, and `no_nontrivial_two_torsion_semichar` / `no_nontrivial_pm1_semichar`.
- Connecting triviality of $2$-torsion to $2 \nmid |\widehat{G}|$ uses Cauchy's theorem on the finite abelian group $\widehat{G}$ (and the exact Sylow $3,5,19$ product formula is proved in the paper, not in Lean).
- [`paper/verify_psl2_19.py`](paper/verify_psl2_19.py) independently checks the matrix model, direct all-$3420$-element $\mathbb{F}_2$ system (no Lemma 2.6), a permutation model on $\mathbb{P}^1(\mathbb{F}_{19})$, and the standalone certificate [`paper/psl2_19_cert.txt`](paper/psl2_19_cert.txt).

## Reproduce

From this directory, use Python 3.10+ (standard library only), Lean 4.37.1, and Tectonic. The paper uses the macOS font Menlo.

~~~sh
(cd lean && lean AlonPSL2_19.lean)
python3 paper/verify_psl2_19.py
(cd paper && tectonic main.tex)
~~~
