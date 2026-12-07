# Exterior rank and rank-minor ideals: API design and proof debt

This leaf owns the coordinate finite-free rank data used by tags `00MV` and `00MX`.

## API design reasons

| Declaration | Reuse | Design reason | Proof status |
| --- | ---: | --- | --- |
| `LinearMap.exteriorRank` | 5/5 | The largest nonzero exterior power is deterministic data bounded by `min m n`. `Nat.findGreatest` gives the source definition without choosing a minor or basis witness. | concrete data, no proof debt |
| `LinearMap.exteriorRank_le_min` | 5/5 | The bound is the basic elimination rule for the data definition and keeps later finite-index arguments out of `Nat.findGreatest`. | `:= sorry` |
| `LinearMap.rankMinorIdeal` | 5/5 | The determinantal ideal at the intrinsic exterior rank is built from the canonical coordinate matrix and Mathlib's `Matrix.minorIdeal`; it is the unique owner behind notation `I(φ)`. | concrete data, no proof debt |
| `LinearMap.det_submatrix_mem_rankMinorIdeal` | 4/5 | The elementwise minor-membership rule is the stable interface for determinant arguments and hides the coordinate-matrix unfolding. | `:= sorry` |
| `LinearMap.exteriorRank_zero_eq_zero` | 4/5 | The zero-map computation anchors edge cases, including zero-dimensional source or target. | `:= sorry` |
| `LinearMap.rankMinorIdeal_zero_eq_top` | 4/5 | At rank zero the minor ideal is the unit ideal; naming the convention prevents downstream special-case reconstruction. | `:= sorry` |
| `LinearMap.exteriorRank_eq_zero_iff_eq_zero` | 5/5 | This is the usable zero criterion and separates the semantic statement from the bounded-search implementation. | `:= sorry` |

The `Fin m` and `Fin n` coordinates are intentional because this leaf owns the matrix presentation
of standard finite free modules. Arbitrary finite-index invariance belongs in the separate
rank-equivalence leaf. The local classical decidability used by `Nat.findGreatest` is internal
implementation data, not a public instance parameter. The notation `I(φ)` is scoped to this
canonical owner and does not introduce a competing ideal.

The axiom audit of `exteriorRank` and `rankMinorIdeal` contains no `sorryAx`; all deferred content
is proposition-valued.

## Exact proof-unit manifest

All deferred declarations are in `ReasLib/LinearAlgebra/Matrix/MinorIdeal/Rank.lean` and have
bodies exactly `:= sorry`.

1. `LinearMap.exteriorRank_le_min`.
2. `LinearMap.det_submatrix_mem_rankMinorIdeal`.
3. `LinearMap.exteriorRank_zero_eq_zero`.
4. `LinearMap.rankMinorIdeal_zero_eq_top`.
5. `LinearMap.exteriorRank_eq_zero_iff_eq_zero`.
