# API Rationale: Lemma 15.9.10

| Recalled API | Design reason |
|---|---|
| `Algebra.exists_etale_idempotent_lift_of_integral_quotient` | An idempotent in the closed fiber of an integral algebra lifts after an etale base change. |
| `TensorProduct.quotientIncludeLeft` | The canonical map from the quotient fiber into the base-changed quotient is explicit comparison data. |
| `TensorProduct.quotientIncludeLeft_mk` | The representative formula provides the computation rule for that map. |

Comparison map and formula are canonical; the etale algebra and idempotent lift are existential.
