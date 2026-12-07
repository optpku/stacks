# Faithfully-flat descent of Koszul-regular ideals: API design and proof debt

| Declaration | Design reason |
| --- | --- |
| `Ideal.IsKoszulRegularIdeal.of_faithfullyFlat` | Uses the map-level `RingHom.FaithfullyFlat` predicate and the literal mapped ideal `I.map f`, avoiding an arbitrary `Algebra A B` instance or a separately chosen extension ideal. |

The map and its two mathematical hypotheses are explicit ordinary inputs;
descent does not install a competing algebra structure.

## Exact proof-unit manifest

The sole declaration in
`ReasLib/RingTheory/Ideal/KoszulRegular/FaithfullyFlat.lean` has body exactly
`:= sorry`:

1. `Ideal.IsKoszulRegularIdeal.of_faithfullyFlat`
