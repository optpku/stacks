# Proof debt and API rationale: `QuasiRegular.Basic`

## Integration decisions

| API family | Layer choice | Why this is the reusable owner |
| --- | --- | --- |
| `monomialDegree`, `monomialWeight` | `QuasiRegular` namespace | These are the only sequence-specific data: a Finsupp degree and the product of the listed generators.  Keeping them explicit avoids hiding representatives behind a choice and gives polynomial consumers a stable normalization point. |
| `monomialMapToPiece`, `monomialMap`, `monomialMapOnStage`, `monomialMapOnPiece` | `QuasiRegular` over `Ideal.AssociatedGraded` | The filtration stage, denominator, quotient, and direct-sum carriers remain Mathlib/ReasLib owners.  The maps add only multiplication by the canonical monomial weight, so no chapter quotient type is introduced here. |
| `monomialActionAdd`, `monomialAction` | associated-graded direct sum | The action is assembled degreewise with `DirectSum.toAddMonoid`; this makes the underlying linear endomorphism available to kernels, ranges, powers, and component APIs without a polynomial assumption. |
| `polynomialSmul`, `polynomialModule`, `polynomialScalarTowerInstance` | canonical polynomial module instances | The coefficientwise sum is concrete and deterministic.  The instances are named global owners so downstream files do not rebuild `letI` blocks or accidentally create incompatible scalar actions. |
| `degreeZeroMapToPiece`, `degreeZeroMap`, `degreeZeroInclusion` | degree-zero associated-graded bridge | The quotient through `I • ⊤` is the unique source-facing construction needed for the degree-zero generator.  Its target is the canonical degree-zero piece/direct sum, not a chapter-local wrapper. |
| `comparisonSource`, `comparisonSourceComm`, `baseChangeMap`, `comparisonMap` | comparison-map layer | The right-oriented tensor source is retained only because the source statement uses it.  `comparisonSourceComm` and `baseChangeMap` factor the map into standard TensorProduct/linear-equivalence operations, so every later theorem can consume the named factors independently. |
| `IsQuasiRegular`, `linearEquiv` | proposition over `comparisonMap` | Quasi-regularity is a property of the canonical comparison map; it is not a new structure carrying duplicate maps or witnesses.  `linearEquiv` is exposed only as the standard `LinearEquiv.ofBijective` consequence. |

## Deferred proof units

The declarations in this leaf are data owners plus Prop-valued laws.  Their current `sorry` bodies
are intentionally isolated proof debt; replacing one proof must not change the carrier or instance
surface.  In particular, the polynomial and scalar-tower instances contain only law fields, while
the maps themselves are explicit compositions of `codRestrict`, `mkQ`, `liftQ`, `mapQ`,
`DirectSum.toAddMonoid`, `TensorProduct.comm`, and `LinearMap.liftBaseChange`.

The preferred proof order is:

1. prove the monomial ideal-power and stage-membership lemmas;
2. discharge the quotient factorization and denominator monotonicity obligations;
3. prove the degreewise additive/linear action laws;
4. prove the source commutation and base-change formulas on pure tensors;
5. derive surjectivity and the quasi-regularity equivalences.

This order follows the data dependencies and maximizes reuse by downstream Chap10 proofs.
