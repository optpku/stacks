# API Rationale: Lemma 15.124.3

| Recalled API | Design reason |
|---|---|
| `ValuationRing.integralClosure_of_purelyInseparable` | The integral closure in a purely inseparable field extension remains a valuation ring. |
| `integralClosure.isFractionRing_of_purelyInseparable` | The target field is identified as the fraction ring of that integral closure through a property instance. |
| `integralClosure.fractionRing_of_purelyInseparable` | The explicit fraction-ring comparison supplies the concrete field equivalence used in transports. |
| `integralClosure_extension_of_purelyInseparable` | The resulting ring map is packaged directly as an extension of valuation rings. |

Valuation structure, fraction-field property, concrete comparison, and extension instance are
separate interfaces.  All use the canonical integral closure; no alternative valuation subring is
selected.
