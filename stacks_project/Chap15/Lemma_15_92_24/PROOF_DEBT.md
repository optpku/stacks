# API Rationale: Lemma 15.92.24

| Recalled API | Design reason |
|---|---|
| `DerivedCategory.isDerivedCompleteWithRespectTo_iff_restrictScalars` | The canonical root theorem states invariance of derived completeness under restriction along the explicit ring map. |
| `DerivedCategory.isZero_restrictScalars_iff` | Reflection of zero objects is the categorical primitive behind the completeness comparison. |
| `DerivedCategory.localizationAwayDerivedHomVanishingCondition_restrictScalars_iff` | This bridge compares the semantic localization-away predicate before packaging it as an ideal. |
| `DerivedCategory.localizationAwayDerivedHomVanishingIdeal_restrictScalars` | Equality of vanishing ideals provides the algebraic packaged view used by ideal-level arguments. |
| `CategoryTheory.DerivedCategory.isDerivedCompleteWithRespectTo_iff_restrictScalars` | The namespaced export preserves historical derived-category lookup while sharing the root theorem. |
| `CategoryTheory.DerivedCategory.isZero_restrictScalars_iff` | The namespaced export is a compatibility path to the same zero-reflection primitive. |
| `CategoryTheory.isDerivedCompleteWithRespectTo_iff_restrictScalars` | The parent-namespace export preserves older chapter consumers without defining another theorem. |

The root namespace owns the mathematics; the two additional lookup paths are exports only. The API
separates zero reflection, predicate transport, ideal transport, and final completeness so each can
be reused at its weakest layer. No Milnor-limit implementation details remain public.
