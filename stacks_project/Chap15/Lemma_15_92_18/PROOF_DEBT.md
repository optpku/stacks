# API Rationale: Lemma 15.92.18

| Recalled API | Design reason |
|---|---|
| `CategoryTheory.DerivedCategory.KoszulLimit.Reflector.ComparisonUnit` | This predicate records that every unit component is the normalized powered-Koszul limit comparison, fixing the semantic link between arbitrary functor data and the tower. |
| `CategoryTheory.DerivedCategory.KoszulLimit.Reflector.unitAppIso` | For complete objects the unit component is promoted to explicit `Iso` data used in the adjunction construction. |
| `CategoryTheory.DerivedCategory.KoszulLimit.Reflector.counit` | The counit is exposed as concrete natural data instead of being hidden inside an adjunction proof. |
| `CategoryTheory.DerivedCategory.KoszulLimit.Reflector.adjunction` | The adjunction packages the universal mapping property of the powered-Koszul completion functor. |
| `CategoryTheory.DerivedCategory.KoszulLimit.Reflector.reflector` | The same data is bundled in the common derived-completion `Reflector` interface for owner-independent use. |
| `DerivedCategory.DerivedCompletion.chosenReflectorIso` | This canonical comparison proves the powered-Koszul reflector agrees with the globally selected completion reflector. |

The API accepts functor/unit data explicitly and requires `ComparisonUnit` as its semantic law. It
then exposes counit, adjunction, and common reflector packaging in layers, avoiding a second global
choice of derived completion.
