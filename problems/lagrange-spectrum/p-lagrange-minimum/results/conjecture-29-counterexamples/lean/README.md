# Checking the arithmetic certificates

Run in this directory. The pinned toolchain (Lean 4.37.1) is selected by elan; there are no dependencies.

~~~sh
lean RaneyConj29.lean
~~~

The file ends with an axiom audit. Expected axioms are at most `propext`, `Classical.choice` and `Quot.sound`, with no `sorryAx`. See `P25357.certificate_25357` and `P27827.certificate_27827`.

These theorems cover arithmetic facts only. Minimality is established by [the exact verifier](../paper/check.py), not in Lean.
