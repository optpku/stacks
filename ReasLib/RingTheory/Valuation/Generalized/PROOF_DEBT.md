# Proof debt: generalized valuation rings

This manifest tracks the proposition-level proof deferred in
`ReasLib.RingTheory.Valuation.Generalized`.

| Declaration | Proof route | Status |
|---|---|---|
| `ValuationRing.generalizedValuationRing_tfae` | Cycle between total divisibility, the local Bezout condition, and comparability of ideals, using principal ideals for the two elementwise directions. | `:= sorry` |

The canonical reusable predicate remains Mathlib's `PreValuationRing`; this leaf
does not introduce a second class or choose divisibility witnesses.
