# Lemma 15.23.12 API rationale

This entry recalls two views of the associated-prime injectivity criterion and
adds no proof unit.

| Recalled API | Design reason |
| --- | --- |
| `associatedPrimes.injective_of_localized_injective` | The bundled-index form is minimal for a caller already ranging over `associatedPrimes R M`. |
| `associatedPrimes.injective_of_localized_injective_or_not_mem_associatedPrimes` | The primewise disjunction matches local case splits and is the exact source-facing form. |

Both the map and its localization hypotheses are explicit.  No associated
prime is chosen, and Noetherianity remains the ring-level assumption that turns
weakly associated support detection into associated-prime detection.
