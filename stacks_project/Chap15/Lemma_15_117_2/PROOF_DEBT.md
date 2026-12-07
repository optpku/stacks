# API Rationale: Lemma 15.117.2

| Recalled API | Design reason |
|---|---|
| `IsExtensionOfDiscreteValuationRings.nagataRing_of_separable_fractionRingExtension` | A separable fraction-field extension transfers the Nagata property through the DVR extension in the exact form used by normalization finiteness. |
| `IsExtensionOfDiscreteValuationRings.isN2Ring_of_separable_fractionRingExtension` | The N-2 formulation is exposed separately because some consumers need finite normalization without the full Nagata package. |
| `NagataRing` | The canonical class is recalled to show the theorem returns the shared ring-theoretic property rather than a local synonym. |

Nagata and N-2 conclusions are different abstraction levels.  Keeping both allows downstream code
to request only the finiteness property it needs while reusing one DVR-extension hypothesis.
