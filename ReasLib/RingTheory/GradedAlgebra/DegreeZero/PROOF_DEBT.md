# Degree-zero graded-algebra debt

## Integration decisions

| Declaration | Action | Reason |
| --- | --- | --- |
| `SetLike.GradeZero.instIsScalarTower` | `promote` | The external base, degree-zero piece, and ambient algebra have a canonical scalar tower used across graded constructions. |
| `GradedAlgebra.projZeroAlgHom` | `promote` | The projection is concrete data and is the stable owner for degree-zero evaluation APIs. |
| `GradedAlgebra.projZeroAlgHom_apply` / `_apply_coe` | `promote` | These are the expected simplification bridges; callers should not unfold the algebra hom. |
| `finiteType_degreeZero`, `finiteType_over_degreeZero`, `finiteType_of_degreeZeroEquiv` | `promote` | They are reusable transport directions with distinct hypotheses and should remain atomic. |

## API design reasons

- The scalar-tower instance is global because it is canonical for an internally graded algebra;
  repeating it as a local `letI` would make downstream terms depend on import-site reconstruction.
- The projection is a data `def`, not an existential package.  Only its `commutes'` proof field is
  deferred, and the apply lemmas provide the public interface.
- Finite-type consequences remain explicit theorems rather than global instances.  Several routes can
  prove the same class, so registering all of them would introduce instance diamonds.
- Names live under `SetLike.GradeZero` or `GradedAlgebra`, keeping each declaration segment short.

## Deferred obligations

All `sorry`s are proposition-valued scalar-compatibility, projection, or finite-type proofs.  The
algebra homomorphism's carrier and map are concrete.
