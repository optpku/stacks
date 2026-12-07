# Lemma 15.45.1 recall audit

| Recalled API | Design reason |
| --- | --- |
| `IsHenselizationOf.faithfullyFlat` | Keeps flatness and surjectivity on spectra owned by the structural henselization map. |
| `IsStrictHenselizationOf.faithfullyFlat` | Gives the strict structural map the same property interface. |
| `IsHenselizationOf.map_maximalIdeal` | Records the canonical maximal-ideal comparison separately from quotient powers. |
| `IsStrictHenselizationOf.map_baseMaximalIdeal_eq_map_henselizationMaximalIdeal` | Makes the two scalar-tower routes comparable without choosing an identification. |
| `IsStrictHenselizationOf.map_maximalIdeal` | Supplies the strict structural map's direct maximal-ideal formula. |
| `IsHenselizationOf.quotientPowMap_bijective` | Exposes the canonical quotient map and only its bijectivity, so the recall introduces no inverse datum. |
| `IsStrictHenselizationOf.exists_quotientPow_basis_lifts` | Keeps compatible bases existential instead of selecting a basis through deferred proof. |

The source facade publicly imports the Artinian-quotient owner so downstream
users receive the reusable declarations rather than a chapter dependency.
There are no `:= sorry` proof units in this source facade.
