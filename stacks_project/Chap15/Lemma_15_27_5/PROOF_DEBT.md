# Lemma 15.27.5 API rationale

This entry is a recall block and adds no proof unit.

| Recalled API | Design reason |
| --- | --- |
| `AdicCompletion.isNoetherianRing` | Keeps completed-ring Noetherianity in its dedicated owner and separate from module flatness. |
| `AdicCompletion.module_flat_of_quotient_flat_of_isZero_tor_one` | States the module criterion using quotient flatness and categorical `Tor_1` vanishing, without selecting a resolution or presentation. |

Finite generation of `I`, quotient flatness, and Tor vanishing are explicit
propositions.  Quotient-ring Noetherianity is retained as canonical ambient
structure.
