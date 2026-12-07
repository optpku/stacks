# API Rationale: Lemma 15.79.4

| Recalled API | Design reason |
|---|---|
| `isPerfect_of_derivedTensorWithAlgebra_quotient_isPerfect_of_isNilpotent` | Nilpotent-quotient descent theorem for perfectness using the canonical derived quotient tensor. |

The ideal and nilpotence proof remain explicit theorem inputs; no quotient model or algebra instance is
created in the source facade.
