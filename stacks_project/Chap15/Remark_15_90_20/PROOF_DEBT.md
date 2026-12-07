# API Rationale: Remark 15.90.20

| Recalled API | Design reason |
|---|---|
| `LocalizedModule.Away.FormalGluing.finite_iff_baseChange_and_localizedAway` | Componentwise finite-generation detection under formal gluing. |
| `LocalizedModule.Away.FormalGluing.finitePresentation_iff_baseChange_and_localizedAway` | Parallel finite-presentation criterion. |
| `LocalizedModule.Away.FormalGluing.flat_iff_baseChange_and_localizedAway` | Parallel flatness criterion. |
| `LocalizedModule.Away.FormalGluing.projective_iff_baseChange_and_localizedAway` | Parallel projectivity criterion. |
| `LocalizedModule.Away.FormalGluing.ofModuleFunctor` | Canonical equivalence-side module functor used by all property comparisons. |
| `Monoidal.equivalenceTransported` | Explicit transport of a monoidal structure across an equivalence. |
| `CategoryTheory.Equivalence.mapMon` | Induced equivalence on monoid objects. |
| `ModuleCat.monModuleEquivalenceAlgebra` | Canonical identification of module-category monoids with algebra objects. |

The four module properties remain independent iff APIs with identical component boundaries.
Monoidal transport is explicit data and is not silently installed by the chapter facade.
