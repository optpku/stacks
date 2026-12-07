# Lemma 15.56.1 integration

This facade directly recalls the flat restriction owner and its generic adjunction ingredients; it
has no local proof debt.

| Recalled API | Design reason |
|---|---|
| `ModuleCat.RestrictScalars.isKInjective_of_flat` | The source statement belongs with restriction of scalars as a reusable change-of-rings specialization; flatness stays explicit map data while K-injectivity remains the canonical complex property. |
| `CochainComplex.IsKInjective.mapHomologicalComplex_of_exactLeftAdjoint` | This operation-neutral core says a right adjoint preserves K-injectives when its left adjoint is exact, preventing module-specific hypotheses from entering generic homological algebra. |
| `ModuleCat.extendRestrictScalarsAdj` | The adjunction is canonical data owned by change of rings, so the specialization reuses it rather than constructing a chapter-local unit, counit, or equivalence. |
| `ModuleCat.extendScalars_exact_of_flat` | Exactness is isolated as the precise consequence of flatness needed by the generic theorem, keeping stronger module hypotheses off the K-injective API. |
