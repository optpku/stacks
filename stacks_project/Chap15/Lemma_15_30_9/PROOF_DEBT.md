# Lemma 15.30.9 API rationale

This entry is a canonical recall block and adds no proof unit.

| Recalled API | Design reason |
| --- | --- |
| `Ideal.inf_sq_eq_mul_of_quotient_generatedByH1RegularSequence` | Locates the ideal identity in the `Ideal` namespace and accepts exactly the finite quotient-generating witness used by the source. |

Finite generation remains explicit existential input inside a Prop theorem;
the API does not strengthen it to a global Noetherian or finite-generation
instance.
