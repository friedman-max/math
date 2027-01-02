# Checking the Lean 4 proof

Run in this directory. The pinned toolchain (`leanprover/lean4:v4.37.1`) is selected by `elan`; there are no external dependencies or Mathlib.

~~~sh
lean AlonPSL2_19.lean
~~~

The file ends with `#print axioms` on `card_PSL2_19`, `nodup_allCanonSL2`, `mem_allCanonSL2_iff`, `no_nontrivial_two_torsion_semichar`, and `no_nontrivial_pm1_semichar`. Expected axioms are only `propext`, `Classical.choice`, and `Quot.sound` (no `sorryAx`). Expected compile time is roughly 5–10 seconds with default `maxRecDepth`.

Cauchy's theorem connects `no_nontrivial_pm1_semichar` to $2 \nmid |\widehat{\mathrm{PSL}(2,19)}|$, hence $3420 \nmid |\widehat{\mathrm{PSL}(2,19)}|$.
