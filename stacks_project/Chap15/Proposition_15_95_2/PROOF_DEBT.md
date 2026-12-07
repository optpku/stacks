# API Rationale: Proposition 15.95.2

| Recalled API | Design reason |
|---|---|
| `CategoryTheory.DerivedCategory.IdealPower.toStage` | The canonical maps from an object to each ideal-power derived quotient are concrete components of completion comparison. |
| `CategoryTheory.DerivedCategory.IdealPower.IsCompletionComparison` | This predicate says a supplied unit realizes the normalized derived-limit comparison, keeping arbitrary functor data semantically constrained. |
| `CategoryTheory.DerivedCategory.IdealPower.isCompletionComparison_iff` | The iff exposes the componentwise universal condition for checking the bundled predicate. |
| `CategoryTheory.DerivedCategory.IdealPower.completionFunctor_isLeftAdjoint` | A functor with the canonical comparison unit is left adjoint to derived-complete inclusion, the invariant universal property. |
| `CategoryTheory.DerivedCategory.IdealPower.isDerivedComplete_iff_isIso` | Derived completeness is characterized by invertibility of the canonical map to any supplied derived limit of the quotient tower. |

Limit objects and functor data may be chosen, so their comparison law is explicit. The owner keeps
canonical stage maps as data and expresses normalization, adjunction, and invertibility as
properties, avoiding proof-selected completion objects.
