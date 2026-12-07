# API Rationale: Proposition 15.92.5

| Recalled API | Design reason |
|---|---|
| `ModuleCat.isAdicComplete_iff_isDerivedCompleteWithRespectTo_and_iInf_pow_smul_eq_bot` | This is the source-faithful equivalence: classical adic completeness is derived completeness plus the explicit separatedness intersection. |
| `ModuleCat.isAdicComplete_iff_isDerivedCompleteWithRespectTo_and_isHausdorff` | The Hausdorff-class version is the canonical ergonomic API because separatedness can then participate in structural reasoning. |
| `ModuleCat.isDerivedCompleteWithRespectTo_of_isAdicComplete` | This one-way bridge lets classically complete modules enter derived-complete APIs without unpacking the equivalence. |
| `ModuleCat.surjective_adicCompletion_of_isDerivedCompleteWithRespectTo` | Derived completeness alone supplies precompleteness/surjectivity, clearly separating it from the injective Hausdorff condition. |
| `AdicCompletion.of_injective_iff` | Injectivity of the completion map is the map-level characterization used to connect separatedness to classical completeness. |
| `IsHausdorff.of_iInf_pow_smul_eq_bot` | The generic converse packages the intersection criterion as the canonical Hausdorff instance without repeating a module-specific proof. |

The two iff statements serve different surfaces: the intersection form tracks the textbook clause,
while the Hausdorff form composes with owner typeclasses. Surjectivity and injectivity remain
separate fine-grained APIs, preventing derived completeness from being overstated.
