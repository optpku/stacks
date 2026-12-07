# Proposition 10.58.7 degree-one quotient debt

## Integration decisions

| Declaration | Action | Reason |
| --- | --- | --- |
| `GradedAlgebra.DegreeOneQuotient.irrelevant_eq_map` | `keep_source` | This is the source-specific bridge between the irrelevant ideals before and after a principal quotient. |
| `GradedAlgebra.DegreeOneQuotient.successorPackage` | `keep_source` | The finite quotient generating package records a proof-step consequence without becoming a second quotient owner. |
| `GradedAlgebra.Quotient.grading` / `spanSingletonGradedAlgebra` | `reuse_existing` | ReasLib owns the quotient carrier, grading, and canonical principal homogeneous instance. |

## API design reasons

- The source-facing package quantifies a finite quotient witness instead of exposing `Finset.image`;
  this removes nonmathematical `DecidableEq S` and quotient-decidability parameters.
- The generating hypothesis uses `Set.insert`, which expresses the ideal span without requiring a
  computable finset insertion instance.
- The `let` instance is retained as a documented definitional-equality pin: both occurrences of the
  quotient irrelevant ideal must use exactly `spanSingletonGradedAlgebra`.
- All reusable quotient maps and component equivalences remain in ReasLib; this namespace contains
  only the Proposition 10.58.7 specialization.

## Deferred obligations

Both declarations are proposition-valued proof debt.  The quotient ring, grading, quotient map, and
finite-witness type are explicit in the statements.
