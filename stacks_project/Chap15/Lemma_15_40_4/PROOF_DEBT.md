# Lemma 15.40.4 API rationale

This file is a tagged recall of the residue-field Jacobi-Zariski row and its atomic exactness API;
it has no independent proof units.

## API design reasons

| Owner declaration | Reason for exposing it |
| --- | --- |
| `Algebra.H1Cotangent.ResidueField.row_exact_of_formallySmoothAdic` | Provides the source-facing full exact row as one theorem, while the following atomic facts remain independently reusable. |
| `Algebra.H1Cotangent.ResidueField.injective_of_formallySmoothAdic` | Isolates the genuinely new first-arrow injectivity supplied by adic formal smoothness and retains arbitrary universes. |
| `Algebra.H1Cotangent.ResidueField.toCotangent` | Names the canonical first cotangent comparison map as concrete data before any exactness assertion. |
| `Algebra.H1Cotangent.ResidueField.toCotangent_exact` | Records exactness at the first middle term independently of the complete row. |
| `IsLocalRing.ResidueField.conormal_exact` | Reuses the standard conormal exactness theorem for the next middle term instead of duplicating it in the H1 namespace. |
| `IsLocalRing.ResidueField.mapBaseChange_surjective` | Exposes surjectivity of the final nonzero arrow as the weakest directly reusable property. |
| `Algebra.H1Cotangent.ResidueField.row_exact_iff` | Reduces the categorical full-row exactness facade to first-arrow injectivity, documenting the current same-universe `ModuleCat` boundary. |

Map data and each exactness property are separate. The categorical row does not weaken the
universe-polymorphic atomic mathematics or select kernels/cokernels.
