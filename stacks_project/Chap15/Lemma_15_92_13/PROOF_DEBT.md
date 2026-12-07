# API Rationale: Lemma 15.92.13

| Recalled API | Design reason |
|---|---|
| `DerivedCategory.DerivedCompletion.InternalHom.comparison` | The comparison morphism is concrete natural data from completion of `RHom(K,L)` to `RHom(K,L^)`. |
| `DerivedCategory.DerivedCompletion.InternalHom.comparison_isIso` | Isomorphism is stated as a property of the canonical comparison, letting category theory synthesize the corresponding `Iso`. |
| `DerivedCategory.DerivedCompletion.InternalHom.unitMap` | Precomposition by the completion unit is an explicit map between internal-Hom objects and is independently useful. |
| `DerivedCategory.DerivedCompletion.InternalHom.unitMap_isIso` | This proves completed targets invert the source unit without replacing the canonical map by opaque isomorphism data. |

Each clause follows the map-plus-`IsIso` pattern: the morphism is auditable concrete data and its
invertibility is a separate proposition. The closed structure remains an explicit ambient input
rather than a locally selected instance.
