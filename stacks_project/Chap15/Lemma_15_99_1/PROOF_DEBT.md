# API Rationale: Lemma 15.99.1

| Recalled API | Design reason |
|---|---|
| `CategoryTheory.DerivedCategory.InternalHom.TensorRight.comparisonOf` | The comparison morphism is the primary natural datum: keeping the closed structure and fixed-right tensor model explicit makes its construction independent of any one finiteness proof. |
| `CategoryTheory.DerivedCategory.InternalHom.TensorRight.comparisonOf_isIso_of_source_isPerfect` | Perfectness of the tensor source is the first atomic invertibility criterion and should be reusable without packaging it into a disjunction. |
| `CategoryTheory.DerivedCategory.InternalHom.TensorRight.comparisonOf_isIso_of_isPseudoCoherent_of_boundedBelow_of_finiteInjectiveDimension` | The second atomic criterion records exactly the three independent hypotheses used by the non-perfect branch: pseudo-coherence, a lower bound, and finite injective dimension. |
| `CategoryTheory.DerivedCategory.InternalHom.TensorRight.comparisonOf_isIso_of_isPerfect_or_of_pseudoCoherent_boundedBelow_finiteInjectiveDimension` | The disjunctive theorem is the source-facing decision interface; it delegates to the atomic branches while preserving a single canonical comparison map. |

The construction is owned below the chapter because naturality and downstream rewriting concern the
map itself, not the textbook lemma.  The atomic theorems remain separate so callers do not have to
manufacture an artificial disjunction, while the final companion mirrors the two cases of Stacks tag
`0A68`.  No additional module finiteness or boundedness assumptions are imposed on the perfect branch.
