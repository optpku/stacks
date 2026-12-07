# Lemma 15.25.6 API rationale

This entry recalls two valuation-ring owner theorems and adds no proof unit.

| Recalled API | Design reason |
| --- | --- |
| `Algebra.FinitePresentation.ofFlatFiniteTypeValuationRing` | Direct algebra coherence result; no polynomial presentation is chosen. |
| `Module.FinitePresentation.ofFiniteFlatFiniteTypeValuationRing` | Module companion with finiteness over the finite-type algebra and flatness over the valuation base. |

The module theorem does not require the algebra itself to be flat: that
hypothesis belongs only to the first source clause.
