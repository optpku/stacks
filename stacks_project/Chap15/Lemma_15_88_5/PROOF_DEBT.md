# API Rationale: Lemma 15.88.5

| Recalled API | Design reason |
|---|---|
| `CategoryTheory.ModuleCat.DerivedTower.existsRealization` | Existential realization of compatible stage objects and restriction maps. |
| `CategoryTheory.ModuleCat.DerivedTower.Realization` | Predicate/data package recording one realization and its stagewise comparison isomorphisms. |
| `CategoryTheory.ModuleCat.DerivedTower.ofCochainComplex` | Concrete producer from a compatible varying-ring cochain complex. |

The explicit producer is separate from abstract existence.  No realization is selected globally
from `existsRealization`.
