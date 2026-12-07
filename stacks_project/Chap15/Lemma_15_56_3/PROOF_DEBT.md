# Lemma 15.56.3 integration

This chapter file directly recalls the coextension owner and has no local proof debt.

| Recalled API | Design reason |
|---|---|
| `ModuleCat.CoextendScalars.isKInjective` | The operation namespace makes the short name precise. No flatness or commutativity is required because restriction of scalars is always exact for arbitrary rings. |
| `CochainComplex.IsKInjective.mapHomologicalComplex_of_exactLeftAdjoint` | The neutral adjunction theorem remains the reusable homological core instead of being restated for modules. |
| `ModuleCat.restrictScalars_exact` | This is exactly the left-adjoint exactness input for `restrictScalars f ⊣ coextendScalars f`; no additional instance or local exactness wrapper is needed. |
