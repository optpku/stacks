# Proof debt: ramification-elimination square

This leaf owns the explicit 09ET square and its source-faithful existence theorem.

## Proof-unit manifest

| Declaration | Canonical route | Status |
| --- | --- | --- |
| `DVR.RamificationElimination.exists_square` | Choose compatible strict henselizations using the induced map between residue-field separable closures, identify the corresponding generic fields via zero-prime residue fields, and descend finite solution witnesses through a finite etale local stage with the 09ES tower API. | `:= sorry` existence proposition |

The deferred declaration is in
`ReasLib/RingTheory/DiscreteValuationRing/Extension/WeakSolution/RamificationElimination.lean` and
has one immediately following `Proof strategy:` comment.

## Data audit

`DVR.RamificationElimination.Square` explicitly exposes the four ring/field carriers, every algebra
and scalar-tower structure, the two generic-field properties, the two residue-field separable
closure properties, and all three descent implications. It contains no `sorry` and is audited by
`#print axioms Square` in the owner. The square is genuinely noncanonical in the source, so
`Nonempty Square` is the appropriate proposition-valued existence surface; no public datum is
defined by choosing a witness from it.

The printed structure type can inherit `sorryAx` through proposition-valued DVR-extension and
solution predicates used by its fields. This is inherited proof debt: no `Square` carrier, ring
operation, algebra map, or scalar action is itself defined by a `sorry` term.
