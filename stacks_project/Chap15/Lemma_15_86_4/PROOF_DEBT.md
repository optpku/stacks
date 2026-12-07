# API Rationale: Lemma 15.86.4

| Recalled API | Design reason |
|---|---|
| `RingHom.NaiveCotangent.isPerfect_and_hasTorAmplitudeIn_of_lci` | Source-facing conjunction proving both structural conclusions from one local complete-intersection hypothesis. |
| `RingHom.NaiveCotangent.isPerfect_of_lci` | Fine-grained perfectness projection for consumers that do not need an interval bound. |
| `RingHom.NaiveCotangent.hasTorAmplitudeIn_of_lci` | Fine-grained explicit Tor-amplitude projection. |

The conjunction preserves the textbook statement, while the two projections prevent callers from
unpacking an unrelated conclusion or restating the same LCI argument.
