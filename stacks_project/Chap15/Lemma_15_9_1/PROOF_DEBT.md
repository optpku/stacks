# API Rationale: Lemma 15.9.1

| Recalled API | Design reason |
|---|---|
| `Algebra.exists_etale_unit_lift_of_quotient` | A unit modulo an ideal lifts after an etale base change inducing the prescribed closed-fiber comparison. |
| `Algebra.exists_quotientAlgEquiv_localizationAway_of_isUnit_quotient` | If an element is a quotient unit, its away localization has the canonical quotient algebra equivalence used in the lift. |

The localization equivalence is canonical relative to the element; the etale algebra and lifted unit
remain existential.
