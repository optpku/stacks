# Proof debt and API rationale: complete-target short exactness

This leaf separates the reusable complete-target statement from the chapter's
power-annihilation presentation.  `AdicCompletion.mapToComplete` is the sole
map owner; the local completeness instance is an explicit bracketed input, so
the data declaration does not select a witness through `sorry`.

| Declaration | Reuse | Design reason |
| --- | ---: | --- |
| `AdicCompletion.mapToComplete_comp_eq_zero_of_exact` | 5/5 | Transports the exact zero composite through completion and supplies the proof field required by `ShortComplex.moduleCatMk`. |
| `AdicCompletion.completion_shortExact_of_complete_target` | 5/5 | Packages injectivity, exactness, and surjectivity in the standard `ShortComplex` interface while leaving target completeness as the canonical instance input. Power-annihilation is a separate source bridge via `IsAdicComplete.of_pow_smul_top_eq_bot`. |

Both declarations are Prop-valued proof units (`:= sorry`).  No new quotient,
completion map, or chosen representative is introduced.

## Proof-unit manifest

| Proof unit | File | Status |
| --- | --- | --- |
| `AdicCompletion.mapToComplete_comp_eq_zero_of_exact` | `ReasLib/RingTheory/AdicCompletion/Exactness/ShortComplex/Power.lean` | `:= sorry` (Prop debt) |
| `AdicCompletion.completion_shortExact_of_complete_target` | `ReasLib/RingTheory/AdicCompletion/Exactness/ShortComplex/Power.lean` | `:= sorry` (Prop debt) |
