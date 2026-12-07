# API Rationale: Lemma 15.125.4

| Recalled API | Design reason |
|---|---|
| `Module.FinitePresentation.existsRetractDirectSumPrincipalQuotients_of_localizedPreValuationRing` | When all maximal localizations are pre-valuation rings, a finitely presented module is a retract of a finite direct sum of principal quotients. |

Local hypotheses yield a global retract rather than a generally false canonical decomposition.
The finite family and retraction remain existential, with no chosen maximal-local data in the API.
