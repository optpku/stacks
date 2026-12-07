# API Rationale: Lemma 15.91.10

| Recalled API | Design reason |
|---|---|
| `beauvilleLaszloModuleCechRightMap_surjective_of_principalPowerQuotientMapBijective` | Quotient compatibility controls the right endpoint independently of any module glueability hypothesis. |
| `beauvilleLaszloModuleCechLeftMap_injective_iff_fPowerTorsionToTensor_injective` | This iff identifies the exact left-kernel obstruction rather than imposing global torsion-freeness. |
| `beauvilleLaszloModuleCech_exact_iff_fPowerTorsionToTensor_surjective` | This iff identifies the middle-exactness obstruction independently as failure of surjectivity on power torsion. |
| `isBeauvilleLaszloGlueableAlong_iff_bijective_fPowerTorsionToTensor` | The combined criterion is the sharp module-level statement for a generic compatible extension. |
| `isBeauvilleLaszloGlueableAlong_iff_injective_fPowerTorsionToTensor_of_glueingPair` | Once the rings form a glueing pair, surjectivity is automatic, so this theorem deliberately reduces the user obligation to injectivity. |
| `isBeauvilleLaszloGlueableAlong_principalAdicCompletion_iff_injective_fPowerTorsionToTensor_of_glueingPair` | This common completion specialization removes canonical map and quotient bookkeeping while retaining the weakest remaining module condition. |

The API is layered from individual endpoint properties to exactness, bijectivity, and the final
completion view. This preserves reusable fine-grained infrastructure and prevents stronger ring or
module hypotheses from leaking into the generic criteria.
