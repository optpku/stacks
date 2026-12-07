# API Rationale: Lemma 15.72.1

| Recalled API | Design reason |
|---|---|
| `Module.tensorIso` | Strong complex isomorphism transporting generic currying to the module-valued Hom complex. |
| `CochainComplex.HomComplex.moduleComplex` | Explicit enriched Hom-complex owner used on both sides of the isomorphism. |
| `CochainComplex.HomComplex.degreeIso` | Degreewise product decomposition used for coordinate calculations. |
| `CochainComplex.HomComplex.proj` | Stable homogeneous projection without unfolding the product model. |
| `Module.tensorIso_natural_left` | Contravariant naturality in the first tensor source. |
| `Module.tensorIso_natural_middle` | Contravariant naturality in the second tensor source. |
| `Module.tensorIso_natural_right` | Covariant naturality in the target. |

The chapter recalls both the strongest isomorphism and its three atomic naturality directions;
it owns no parallel currying datum.
