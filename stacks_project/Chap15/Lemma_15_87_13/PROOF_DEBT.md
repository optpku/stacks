# API Rationale: Lemma 15.87.13

| Recalled API | Design reason |
|---|---|
| `CategoryTheory.DerivedLimit.Pro.map_isIso` | Reflection of stagewise pro-isomorphisms by total right-derived inverse limit. |
| `CategoryTheory.DerivedLimit.Pro.isomorphisms` | Canonical class of morphisms detected as isomorphisms by the stagewise pro-system. |

The morphism class is named independently of the derived functor, allowing the preservation theorem
to be reused without rebuilding pro-representatives in each consumer.
