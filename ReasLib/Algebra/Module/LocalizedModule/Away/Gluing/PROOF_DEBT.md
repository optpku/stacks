# Beauville-Laszlo proof debt

The following 0BNR statements are intentionally statement-stage declarations:

| Declaration | Body | Role |
| --- | --- | --- |
| `algebraMap_mem_fPowerTorsion` | `:= sorry` | Prop membership needed by the explicit torsion map |
| `beauvilleLaszloCech_comp_eq_zero` | `:= sorry` | Cech complex law |
| `beauvilleLaszloCechRightMap_surjective_of_principalPowerQuotientMapBijective` | `:= sorry` | right exactness |
| `beauvilleLaszloCechLeftMap_injective_iff_fPowerTorsionToExtension_injective` | `:= sorry` | left exactness criterion |
| `beauvilleLaszloCechMiddle_exact_iff_fPowerTorsionToExtension_surjective` | `:= sorry` | middle exactness criterion |
| `isBeauvilleLaszloGlueingPairAlong_iff_bijective_fPowerTorsionToExtension` | `:= sorry` | glueing criterion |
| `principalAdicCompletion_isBeauvilleLaszloGlueingPairAlong_iff_bijective_fPowerTorsion` | `:= sorry` | completion specialization |

The maps, rings, and short-complex carriers are explicit; no `Nonempty` or chosen witness hides
any semantic data.
