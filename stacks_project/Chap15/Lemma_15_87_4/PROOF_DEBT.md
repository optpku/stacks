# API Rationale: Lemma 15.87.4

| Recalled API | Design reason |
|---|---|
| `CategoryTheory.Pro.SequentialHom.Quotient.maps_isIso` | Representative-independent theorem that a pro-isomorphism induces isomorphisms on `lim` and `R1`. |
| `CategoryTheory.Pro.SequentialHom.Quotient.limitMap` | Limit map descending through the common-refinement quotient. |
| `CategoryTheory.Pro.SequentialHom.Quotient.firstDerivedLimitMap` | First-derived-limit map descending through the same quotient. |
| `CategoryTheory.Pro.SequentialHom.limitMap` | Representative-level limit map used before quotienting. |
| `CategoryTheory.Pro.SequentialHom.firstProductMap` | Explicit product map on the source side of the Milnor presentation. |
| `CategoryTheory.Pro.SequentialHom.secondProductMap` | Explicit product map on the target side. |
| `CategoryTheory.Pro.SequentialHom.firstDerivedLimitMap` | Representative-level induced map on the Milnor cokernel. |
| `CategoryTheory.Pro.SequentialHom.milnorDifferenceCommSq` | Commutative square certifying compatibility with the Milnor difference maps. |

Representative-level data supports computation; quotient-level maps provide pro-invariant owners.
The isomorphism theorem refers to those fixed maps and does not select new comparison data.
