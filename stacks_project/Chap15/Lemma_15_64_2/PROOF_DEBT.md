# Lemma 15.64.2 integration

This facade recalls the filtered free K-flat resolution theorem for tag `0H7X` and has no local
proof debt.

| Recalled API | Design reason |
|---|---|
| `FilteredComplex.exists_freeKFlatResolution` | One existential theorem keeps the underlying, stage, and graded-piece clauses coherent for a single resolution rather than selecting incompatible witnesses separately. |
| `FilteredComplex.underlyingMap` | The underlying-complex map is a canonical projection of a filtered morphism and should not be duplicated as source-specific data. |
| `FilteredComplex.stageMap` | The stage map is separately exposed because stagewise quasi-isomorphism arguments operate before passing to graded pieces. |
| `FilteredComplex.gradedPieceMap` | The graded-piece projection is the correct API for associated-graded calculations and centralizes its quotient/coercion bookkeeping. |
| `HomologicalComplex.IsTermwiseFree` | The shared predicate states the resolution's degreewise freeness without baking freeness into a new filtered-complex structure. |
| `HomologicalComplex.IsKFlat` | K-flatness is retained as the canonical complex property, allowing the same resolution to feed derived tensor APIs directly. |

The complete existential proof debt belongs to the filtered-resolution owner.
