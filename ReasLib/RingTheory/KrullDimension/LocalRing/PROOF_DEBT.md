# One-dimensional local-domain proof debt

This leaf records the local-domain specialization of the structural
Krull-dimension bound.

## API rationale

| Declaration | Reuse | Design reason |
|---|---:|---|
| `IsLocalRing.ringKrullDim_eq_one_of_not_isField` | 5/5 | In a local domain, the dimension-at-most-one instance plus the explicit non-field condition gives the exact numerical dimension.  Keeping the non-field premise explicit avoids a false global `Nontrivial`/`IsField` inference and lets field cases remain separate. |

The canonical `[Ring.KrullDimLE 1 R]` instance is retained as an instance
input; the local ring and domain structures are likewise canonical.  No
Noetherian or discrete-valuation assumption is added.

## Proof-unit manifest

| File | Declaration | Proof body | Status |
|---|---|---|---|
| `ReasLib/RingTheory/KrullDimension/LocalRing.lean` | `IsLocalRing.ringKrullDim_eq_one_of_not_isField` | `:= sorry` | pending |
