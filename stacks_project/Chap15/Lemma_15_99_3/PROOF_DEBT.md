# API Rationale: Lemma 15.99.3

| Recalled API | Design reason |
|---|---|
| `CategoryTheory.DerivedCategory.InternalHom.TensorLeft.comparisonOf` | The comparison morphism is the reusable natural datum; its explicit closed and tensor models make all later criteria refer to exactly the same map. |
| `CategoryTheory.DerivedCategory.InternalHom.TensorLeft.comparisonOf_isIso_of_source_isPerfect` | Perfectness of the internal-Hom source is an atomic criterion that needs no assumptions on the tensor factor. |
| `CategoryTheory.DerivedCategory.InternalHom.TensorLeft.comparisonOf_isIso_of_tensor_isPerfect` | Perfectness of the tensor factor is kept as a symmetric but independent criterion rather than being hidden in a combined case theorem. |
| `CategoryTheory.DerivedCategory.InternalHom.TensorLeft.comparisonOf_isIso_of_isPseudoCoherent_of_boundedBelow_of_hasTorAmplitudeGE` | The third branch records the weaker pseudo-coherent situation together with precisely the lower boundedness and Tor-amplitude data needed to recover invertibility. |
| `CategoryTheory.DerivedCategory.InternalHom.TensorLeft.comparisonOf_isIso_of_isPerfect_or_of_pseudoCoherent_boundedBelow_torAmplitudeGE` | The disjunctive companion packages the three standard Stacks cases for callers whose argument naturally proceeds by cases. |

The two perfectness theorems are deliberately distinct because they constrain different arguments
of the comparison.  Keeping the Tor-amplitude bound as an explicit integer avoids choosing a global
amplitude witness.  The combined theorem is ergonomic glue over the atomic API and introduces no
new comparison datum.
