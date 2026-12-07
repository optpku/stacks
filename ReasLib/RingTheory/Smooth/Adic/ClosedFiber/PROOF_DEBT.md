# Closed-fiber criterion for adic smoothness: API design and proof debt

| Declaration | Design reason |
| --- | --- |
| `flat_geometricallyRegularSpecialFiber_formallySmooth_tfae` | Presents the three symmetric local criteria without privileging one implication direction. |

The first clause uses geometric regularity of the canonical closed fiber; the
second replaces it by maximal-adic formal smoothness of that fiber; the third
tests the original map. Flatness is repeated in the first two clauses because
it is part of each independent criterion, not installed as an ambient instance.
The closed fiber and both residue-field maps are canonical constructions.

## Exact proof-unit manifest

The declaration `flat_geometricallyRegularSpecialFiber_formallySmooth_tfae`
in `ReasLib/RingTheory/Smooth/Adic/ClosedFiber.lean` has body exactly
`:= sorry`.
