# Proposition 10.58.7 Grothendieck-class facade

## Integration decisions

| Declaration | Action | Reason |
| --- | --- | --- |
| `K0.gradedPieceClass` and its derived variants | `reuse_existing` | ReasLib owns the concrete class functions under the correct graded-module model. |
| `K0.gradedPieceClass_of_isNoetherian_isNumericalPolynomial` | `reuse_existing` | Its assumptions and conclusion exactly match the source proposition. |
| `K0.restrictScalars` | `reuse_existing` | The generic additive map replaces the former chapter-local quotient lift. |
| `GradedAlgebra.exists_finset_span_degreeOne_eq_irrelevant` | `reuse_existing` | The reusable finite witness now lives with degree-one generation infrastructure. |
| Long `gradedPieceFiniteGrothendieckGroupClass...` aliases | `remove` | They were definitionally equal wrappers, exceeded useful naming depth, and created duplicate proof debt. |
| Eventual-zero and bespoke induction helpers | `remove` | They relied on the false `Submodule S M` model or were proof-only scaffolding. |

## API design reasons

- This file is a compatibility import surface with canonical `#check` glue only.
- Downstream proofs can import the smallest ReasLib leaf directly and never depend on Chap10.
- Finite type is derived from Noetherianity inside the class data owner; it is not a forced
  parameter or a chapter-local instance.  Callers with an independent finite-type instance can use
  `gradedPieceClass_isNumericalPolynomial` directly.

## Deferred obligations

All proof debt belongs to the proposition-valued ReasLib theorems.  This facade owns no carrier,
map, theorem alias, or hidden witness.
