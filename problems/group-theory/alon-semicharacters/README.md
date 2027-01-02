# Group theory · Alon's semicharacter conjecture

[Original source](https://arxiv.org/abs/1112.6125) (Gil Alon, *Comm. Algebra* **43**(5) (2015), pp. 1771–1783; [arXiv:1112.6125v4](https://arxiv.org/abs/1112.6125)) · [Repository index](../../../) · **Status** Conjecture 1.1 and simple-group subquestion disproved, not peer reviewed

## Question

A *linear semicharacter* on a finite group $G$ is a function $f : G \to \mathbb{C}^*$ satisfying $f(ab) = f(a)f(b)$ for all commuting elements $a, b \in G$. Under pointwise multiplication, these form a finite abelian group $\widehat{G}$. Conjecture 1.1 asks whether $|G|$ divides $|\widehat{G}|$ for every finite group $G$ (and Section 1 asks whether this holds for all finite simple groups).

## Results

| Result | Scope | Verification |
| --- | --- | --- |
| [Disproof via $\mathrm{PSL}(2,19)$](results/psl2-19-disproof/) | $\widehat{\mathrm{PSL}(2,19)}[2] = \{1\}$, so $|\widehat{\mathrm{PSL}(2,19)}| = 3^{380}\cdot 5^{171}\cdot 19^{20}$ is odd ($3420 \nmid |\widehat{G}|$); same $2$-torsion collapse in $\mathrm{PSL}(2,q)$ for $q = 27,29,37,43,53,59,61,67$ | [Manuscript](results/psl2-19-disproof/paper/main.pdf) · [Lean 4 proof](results/psl2-19-disproof/lean/AlonPSL2_19.lean) · [Python verifier](results/psl2-19-disproof/paper/verify_psl2_19.py) |

## Remaining questions

It remains open to prove that $\widehat{\mathrm{PSL}(2,q)}[2] = \{1\}$ for *all* $q \equiv \pm 3 \pmod 8$ with $q \ge 19$, and to classify which finite simple groups satisfy Alon's divisibility property.
