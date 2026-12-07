# Lemma 15.67.7 integration

This facade recalls the biproduct-summand specialization of generic retract stability and owns no
retract data or proof body.

| Recalled API | Design reason |
|---|---|
| `TorAmplitude.summands_of_biprod` | The combined theorem proves both summands at once from the standard biproduct retractions and exactly matches the source conjunction. |
| `TorAmplitude.left_of_biprod` | The left projection is separately available for callers that need only one summand and should not destruct a conjunction. |
| `TorAmplitude.right_of_biprod` | The right projection provides the symmetric ergonomic view without relying on definitional commutativity of biproducts. |
