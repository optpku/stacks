# Degree-one generation debt

## Integration decisions

| Declaration | Action | Reason |
| --- | --- | --- |
| `GradedAlgebra.DegreeOneGenerated` | `promote` | The degree-one specialization gives short source-facing hypotheses without introducing a chapter package. |
| `GradedAlgebra.degreeOneGenerated_of_finset` | `promote` | A chosen finite family is exposed as explicit data while the conclusion remains the semantic degree-one predicate. |
| `GradedAlgebra.exists_finset_degreeOne` | `promote` | The finite-type consequence is reusable without packaging a chosen witness into a new structure. |
| `GradedAlgebra.exists_finset_span_degreeOne_eq_irrelevant` | `promote` | The finite homogeneous witness is reusable proof infrastructure and should not be reconstructed in each chapter argument. |

## API design reasons

- The foundational `GeneratedBy` and `generatedBy_iff_exists_finset` declarations live in the
  adjacent `GeneratedBy` leaf; this file only supplies the degree-one specialization and its thin
  witness bridges.
- The finite-generator statements expose the actual `Finset S`; no witness is hidden in a package.
- `exists_finset_span_degreeOne_eq_irrelevant` keeps the source's irrelevant-ideal equality explicit.
  Finite type is derived separately by `GradedAlgebra.finiteType_of_isNoetherian`, so this leaf does
  not create a competing typeclass owner.
- The public names are under `GradedAlgebra`; no reverse dependency on Chap10 is introduced.

## Deferred obligations

Only proposition-valued generation and finite-type proofs are deferred.  The predicates themselves
contain no fabricated data.
