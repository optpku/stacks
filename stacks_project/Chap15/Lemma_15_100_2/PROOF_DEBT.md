# API Rationale: Lemma 15.100.2

| Recalled API | Design reason |
|---|---|
| `CategoryTheory.DerivedCategory.InternalHom.RHom.BaseChange.ScalarExtension.comparisonApp` | Every criterion targets the same canonical component of the scalar-extension natural transformation, avoiding parallel comparison constructions for different finiteness cases. |
| `CategoryTheory.DerivedCategory.InternalHom.RHom.BaseChange.ScalarExtension.comparisonApp_isIso_of_source_isPerfect` | Perfectness of the `RHom` source is the first atomic criterion and imposes no unrelated hypothesis on the extension ring. |
| `CategoryTheory.DerivedCategory.InternalHom.RHom.BaseChange.ScalarExtension.comparisonApp_isIso_of_targetRing_isPerfect` | Perfectness of the target ring as a source-ring module is a distinct structural criterion, so it remains independently callable. |
| `CategoryTheory.DerivedCategory.InternalHom.RHom.BaseChange.ScalarExtension.comparisonApp_isIso_of_flat_of_isPseudoCoherent_of_boundedBelow` | The flat branch states exactly the weaker source pseudo-coherence and target lower-boundedness conditions needed once scalar extension is exact. |
| `CategoryTheory.DerivedCategory.InternalHom.RHom.BaseChange.ScalarExtension.comparisonApp_isIso_of_finiteTorDimension_of_isPseudoCoherent_of_boundedBelow` | The finite-Tor branch generalizes flatness without conflating the two hypotheses, preserving the precise strength available to callers. |
| `CategoryTheory.DerivedCategory.InternalHom.RHom.BaseChange.ScalarExtension.comparisonApp_isIso_of_finiteness` | The disjunctive companion mirrors the four textbook cases and delegates to the atomic criteria when a proof naturally arrives as case data. |

The long atomic names intentionally expose which object carries each finiteness property.  Perfect,
flat, and finite-Tor assumptions are ordinary theorem inputs rather than installed local instances,
because they are proof-specific alternatives.  The combined theorem is ergonomic glue and does not
own a second map or strengthen any branch's assumptions.
