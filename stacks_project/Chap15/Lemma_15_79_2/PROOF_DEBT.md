# API Rationale: Lemma 15.79.2

| Recalled API | Design reason |
|---|---|
| `DerivedCategory.compactSequentialHomComparison` | Concrete comparison map from the colimit of represented Hom groups to Hom into the sequential colimit. |
| `DerivedCategory.compactSequentialHomComparison_isIso` | Isomorphism criterion under preservation of countable coproducts. |

The comparison map is explicit owner data and the invertibility result is a separate proposition;
the chapter chooses no inverse.
