# API Rationale: Lemma 15.7.7

| Recalled API | Design reason |
|---|---|
| `FiberProductBaseChangeSituation.finiteType_iff_of_comparison_isIso` | Finite type is reflected and preserved across the tensor-pullback comparison isomorphism. |
| `FiberProductBaseChangeSituation.flat_iff_of_comparison_isIso` | Flatness receives the analogous property equivalence. |
| `FiberProductBaseChangeSituation.flat_finitePresentation_iff_of_comparison_isIso` | Flat finite presentation is kept as a combined property because it is the algebraic input to smoothness. |
| `FiberProductBaseChangeSituation.smooth_iff_of_comparison_isIso` | Smoothness transports across the canonical comparison. |
| `FiberProductBaseChangeSituation.etale_iff_of_comparison_isIso` | Etaleness transports as the unramified smooth specialization. |
| `FiberProductBaseChangeSituation.tensorPullbackComparison_isIso_of_flat` | Flatness is the structural hypothesis ensuring the tensor comparison itself is an isomorphism. |
| `SurjectiveRingPullbackSituation.flatAlgebraProperty` | Flat algebras are selected by a named categorical property. |
| `SurjectiveRingPullbackSituation.FlatAlgebraCat` | The source category bundles flat algebras over the pullback ring. |
| `SurjectiveRingPullbackSituation.FlatAlgebraSystemCat` | Compatible flat algebra systems over the legs form the target category. |
| `SurjectiveRingPullbackSituation.flatAlgebraBaseChangeFunctor` | Base change is the canonical functor between those categories. |
| `SurjectiveRingPullbackSituation.flatAlgebraBaseChangeFunctor_isEquivalence` | The final equivalence packages effective descent for flat algebras. |

Property transport and categorical descent are separate layers.  The comparison isomorphism is
derived from flatness, and the categories use canonical property subobjects rather than ad hoc
bundles in the chapter.
