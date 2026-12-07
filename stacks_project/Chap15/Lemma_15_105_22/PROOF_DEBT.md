# API Rationale: Lemma 15.105.22

| Recalled API | Design reason |
|---|---|
| `Algebra.WeaklyEtale.isIntegrallyClosedIn_tensorProduct_fractionField` | The theorem states integral closedness directly in the canonical tensor product with a chosen fraction field, matching the generic weakly-etale owner. |

Normality, domain structure, fraction-field structure, and weak etaleness are canonical ambient
instances.  No pullback square or valuation-family witness from the proof is exposed in the public
API.
