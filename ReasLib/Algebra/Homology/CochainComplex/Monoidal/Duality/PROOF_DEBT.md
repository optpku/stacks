# Proof Debt: Exact Pairings of Module Complexes

The complex-level owner extracts the total-degree-zero diagonal of an explicit exact pairing and
then exposes the degreewise duality consequences.  The diagonal maps are explicit composites;
triangle laws and boundedness/finite-projectivity statements remain proposition-valued proof units.

| API | Reuse | Design reason |
|---|---:|---|
| `Duality.tensorSummand` | 4/5 | Names the bidegree summand of the tensor totalization so dependent projections stay readable. |
| `Duality.diagonalProjection` | 5/5 | Isolates the `(n,-n)` projection from total degree zero; later degreewise maps can reuse it without rebuilding `mapBifunctorDesc`. |
| `Duality.degreewiseCoevaluation` | 5/5 | Extracts the coevaluation at a chosen opposite pair of degrees. |
| `Duality.degreewiseEvaluation` | 5/5 | Symmetric extraction of the evaluation map. |
| `Duality.degreewise` | 5/5 | Bundles the two extracted maps and their triangle laws as an `ExactPairing` at degree `n`. |
| `Duality.degreewiseNegCoevaluation` | 4/5 | Reindexes `-(-n)` to `n` once, avoiding repeated dependent equality transports. |
| `Duality.degreewiseNegEvaluation` | 4/5 | Symmetric reindexing for the evaluation side. |
| `Duality.degreewiseNeg` | 5/5 | Exact-pairing view with the textbook order `(M^{-n},N^n)`. |
| `Duality.left_bounded` | 5/5 | Extracts boundedness from a complex-level exact pairing. |
| `Duality.right_bounded` | 5/5 | Symmetric boundedness consequence. |
| `Duality.left_finiteProjective` | 5/5 | Termwise finite-projectivity consequence used by dual-complex constructions. |
| `Duality.right_finiteProjective` | 5/5 | Symmetric termwise consequence. |
| `Duality.rightTermHom` | 5/5 | Explicit degreewise map from the second term to the dual of the opposite first term. |
| `Duality.rightTermInv` | 5/5 | Explicit inverse map from the linear dual back to the second term. |
| `Duality.rightTermIso` | 5/5 | Bundles the two maps; only inverse laws are proposition-valued. |
| `Duality.rightTermIso_d_comm` | 5/5 | Records the signed transpose differential compatibility required to identify the dual complex. |

The exact proof units are `degreewise`'s two triangle fields, `degreewiseNeg`'s two triangle
fields, `left_bounded`, `right_bounded`, `left_finiteProjective`, `right_finiteProjective`, the
two `rightTermIso` inverse fields, and `rightTermIso_d_comm`.  No theorem chooses a degreewise
map through `sorry`.
