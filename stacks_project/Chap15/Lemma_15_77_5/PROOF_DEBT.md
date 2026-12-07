# API Rationale: Lemma 15.77.5

| Recalled API | Design reason |
|---|---|
| `DerivedCategory.ProjectiveAmplitude.existsUnique_truncationBiprod_of_ext_preservesMonomorphisms` | Typed owner for the projective-amplitude bound and unique compatible truncation biproduct under Ext mono-preservation. |
| `DerivedCategory.Ext.addCommGrpFunctor` | Canonical additive Ext functor on which the preservation hypothesis is stated. |

The explicit typed check preserves the source indices and compatibility equations while the owner
keeps the unique isomorphism existential rather than selecting data.
