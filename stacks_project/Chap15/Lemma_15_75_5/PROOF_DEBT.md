# API Rationale: Lemma 15.75.5

| Recalled API | Design reason |
|---|---|
| `DerivedCategory.isPerfect_summands_of_biprod` | Direct-summand consequence for a biproduct, useful when a retract is presented concretely. |
| `DerivedCategory.isPerfect_isStableUnderRetracts` | Predicate-level retract stability, independent of a chosen biproduct presentation. |
| `DerivedCategory.IsPerfect` | The canonical perfect-object predicate itself, retained as the source-facing typeclass/proposition. |

The owner separates the general retract property from its biproduct convenience view; the chapter is
only a recall surface.
