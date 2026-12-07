# Proof Debt: Homology under Change of Rings

The exact-functor bundles and all homology comparison isomorphisms are explicit data. The eight
deferred units below are proposition-valued naturality, computation, or vanishing statements.

| Proof unit | Required mathematical content |
|---|---|
| `ModuleCat.extendScalarsHomologyIso_hom_naturality` | Specialize naturality of the generic homology comparison to flat extension of scalars. |
| `ModuleCat.extendScalarsHomologyFunctorIso_app` | Identify the component of the functor isomorphism with the objectwise flat base-change comparison. |
| `ModuleCat.RestrictScalars.isZero_obj_iff` | Restriction of scalars preserves and reflects the zero module. |
| `ModuleCat.restrictScalarsHomologyIso_hom_naturality` | Specialize naturality of the generic homology comparison to restriction of scalars. |
| `ModuleCat.restrictScalarsHomologyFunctorIso_app` | Identify the component of the restriction functor isomorphism with its objectwise comparison. |
| `ModuleCat.restrictScalarsHomologyIsZero_iff` | Transport vanishing across the restriction-of-scalars homology isomorphism. |
| `ModuleCat.restrictScalars_acyclic_iff` | Apply the degreewise vanishing bridge in every degree. |
| `ModuleCat.restrictScalars_positiveHomologyIsZero_iff` | Specialize the degreewise vanishing bridge to positive degrees of chain complexes. |
