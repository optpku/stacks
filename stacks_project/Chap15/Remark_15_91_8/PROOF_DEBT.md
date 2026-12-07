# API Rationale: Remark 15.91.8

| Recalled API | Design reason |
|---|---|
| `principalAdicCompletionTorsionByMap_bijective_of_flat` | This is the fine-grained finite-stage consequence of flatness; keeping the positive stage `n` explicit lets later arguments use a single quotient without constructing the full glueing package. |
| `principalAdicCompletion_isGlueingPair_of_flat` | The ring-level glueing-pair theorem packages all finite stages when the completion map is known flat. |
| `principalAdicCompletionTorsionByMap_bijective_of_isNoetherianRing` | Noetherianity canonically supplies flatness, so this specialization removes an otherwise repetitive map-flatness proof. |
| `principalAdicCompletion_isGlueingPair_of_isNoetherianRing` | This is the ergonomic endpoint for the common Noetherian case and leaves the flat theorem available at the weaker generic boundary. |

`hflat` is explicit because flatness belongs to the selected completion homomorphism, whereas
`IsNoetherianRing R` is a canonical ring property and remains an instance. The four-layer surface
separates one-stage results from the bundled glueing criterion and generic flatness from its standard
Noetherian source.
