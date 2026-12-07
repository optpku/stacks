# Lemma 15.48.3 integration

The chapter recalls the Jacobian owner and has no local proof debt.

| Recalled API | Reason |
|---|---|
| `IsLocalRing.IsPartOfRegularSystemOfParameters.of_jacobianDet_isUnit` | Strong reusable core that remains valid for the empty family. |
| `IsRegularLocalRing.quotient_parameterIdeal_of_jacobianDet_isUnit` | Source clause (1), retaining `1 <= m`. |
| `IsRegularLocalRing.sequence_isRegular_of_jacobianDet_isUnit` | Source clause (2), retaining `1 <= m`. |

The split avoids duplicating the determinant argument in the quotient and regular-sequence
consequences.

