# API Rationale: Remark 15.91.20

| Recalled API | Design reason |
|---|---|
| `LocalizedModule.Away.BeauvilleLaszlo.principalAdicCompletion_isGlueingPair_of_mem_nonZeroDivisors` | This is the classical regular-element setup, expressed as a specialization of the generic glueing-pair predicate. |
| `LocalizedModule.Away.FormalGluing.Single.glueableFunctor_isEquivalence` | The theorem is stated for every glueable module, making clear that principal-power torsion is allowed when the module criterion holds. |
| `isBeauvilleLaszloGlueableAlong_iff_injective_fPowerTorsionToTensor_of_glueingPair` | This sharp iff records the actual module obstruction instead of globally assuming torsion-freeness. |
| `LocalizedModule.Away.BeauvilleLaszlo.finiteProjective_iff_baseChange_and_localizedAway_of_glueingPair` | The finite-projective descent criterion applies even before proving module glueability, so it is kept as an independent branchwise theorem. |

The facade intentionally samples four layers rather than introducing an omnibus theorem: ring
regularity, categorical equivalence, the module obstruction, and finite-projective descent have
different assumptions and independent downstream uses.
