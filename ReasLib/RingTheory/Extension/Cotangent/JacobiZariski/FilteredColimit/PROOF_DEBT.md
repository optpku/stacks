# Filtered-colimit Jacobi-Zariski API design and proof debt

| Declaration | Design reason |
| --- | --- |
| `RingHom.IsFilteredColimitOfLocalCompleteIntersection` | Specializes `MorphismProperty.ind` to the intrinsic local-complete-intersection predicate, preserving the categorical filtered-colimit formulation. |
| `presentation_jacobi_zariski_exact_sequence_with_zero_left_of_isFilteredColimitOfLocalCompleteIntersection` | Bundles injectivity and exactness because both are obtained by the same filtered-colimit argument. |
| `presentationJacobiZariskiLeftSequence_injective_f_of_filteredColimitOfLci` | Provides the left-injectivity consequence independently. |
| `presentationJacobiZariskiLeftSequence_exact_of_filteredColimitOfLci` | Provides the middle-exactness consequence independently. |

The predicate is an abbreviation, not a second implementation of filtered
colimits. Its three local `Algebra` bindings are necessary definitional-equality
pins for `MorphismProperty.ind` across the common categorical universe; they do
not create public instances or selected colimit data. The presentation index is
otherwise arbitrary and no finite-presentation hypothesis is added here.

## Exact proof-unit manifest

The following three declarations in
`ReasLib/RingTheory/Extension/Cotangent/JacobiZariski/FilteredColimit.lean` have
bodies exactly `:= sorry`:

1. `presentation_jacobi_zariski_exact_sequence_with_zero_left_of_isFilteredColimitOfLocalCompleteIntersection`
2. `presentationJacobiZariskiLeftSequence_injective_f_of_filteredColimitOfLci`
3. `presentationJacobiZariskiLeftSequence_exact_of_filteredColimitOfLci`
