# Definition 15.70.1 integration

This facade recalls the abstract injective-amplitude owner and its module specialization.  It does
not define a second predicate.

| Recalled API | Design reason |
| --- | --- |
| `DerivedCategory.HasFiniteInjectiveDimension` | Canonical abstract object-level property for part (1). |
| `DerivedCategory.HasInjectiveAmplitudeIn` | Canonical abstract fixed-interval property for part (2). |
| `CochainComplex.InjectiveIn` | Bundles support bounds and termwise injectivity so they become canonical instances. |
| `CategoryTheory.HasFiniteInjectiveDimension` | Compatibility spelling for existing `D(R)` consumers. |
| `injectiveDimension` | Mathlib's canonical numerical module invariant; no chapter replacement is needed. |
| `injectiveDimension_ne_top_iff` | Converts numerical finiteness to existence of a finite bound. |
| `injectiveDimension_le_iff` | Converts a numerical inequality to the canonical bounded-dimension class. |

The facade contains only tagged recalls and has no local proof or concrete-data debt.
