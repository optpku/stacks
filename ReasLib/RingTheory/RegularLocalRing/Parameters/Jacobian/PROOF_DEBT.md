# Proof debt: Jacobian criterion for regular parameters

## API design

| Declaration | API reason |
|---|---|
| `IsLocalRing.IsPartOfRegularSystemOfParameters.of_jacobianDet_isUnit` | Owns the strongest reusable core: a unit Jacobian makes the maximal-ideal classes a partial regular system of parameters.  It intentionally also covers `m = 0`. |
| `IsRegularLocalRing.quotient_parameterIdeal_of_jacobianDet_isUnit` | Retains source clause (1), including `1 <= m`, and exposes the regular quotient consequence directly. |
| `IsRegularLocalRing.sequence_isRegular_of_jacobianDet_isUnit` | Retains source clause (2), again with the positive-length hypothesis, and exposes the regular-sequence consequence independently. |

The family `x` is typed in the maximal ideal, making membership part of the data rather than a
repeated side condition.  The derivations and determinant-unit proof are explicit inputs for this
family.  No basis of the cotangent space, matrix inverse, or chosen regular system is exported.

## Proof-unit manifest

| Declaration | File | Intended proof unit |
|---|---|---|
| `IsLocalRing.IsPartOfRegularSystemOfParameters.of_jacobianDet_isUnit` | `ReasLib/RingTheory/RegularLocalRing/Parameters/Jacobian.lean` | Use the unit determinant to prove linear independence of the classes of `x` in the cotangent space. |
| `IsRegularLocalRing.quotient_parameterIdeal_of_jacobianDet_isUnit` | `ReasLib/RingTheory/RegularLocalRing/Parameters/Jacobian.lean` | Apply the partial-parameter core and the regular quotient theorem for parameter ideals. |
| `IsRegularLocalRing.sequence_isRegular_of_jacobianDet_isUnit` | `ReasLib/RingTheory/RegularLocalRing/Parameters/Jacobian.lean` | Apply the partial-parameter core and the regular-sequence theorem for partial systems of parameters. |

