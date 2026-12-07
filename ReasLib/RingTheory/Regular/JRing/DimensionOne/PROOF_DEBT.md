# Proof debt: one-dimensional J-2 criteria

## API design

| Declaration | API reason |
|---|---|
| `IsJ2Ring.of_localRing_krullDimLEOne` | Uses Mathlib's canonical predicate `[Ring.KrullDimLE 1 R]` as the reusable local-ring theorem. |
| `IsJ2Ring.of_localRing_dimensionOne` | Retains the source's equality formulation as a thin explicit-proof companion; the equality is not installed as an instance. |
| `IsJ2Ring.of_nagataRing_krullDimLEOne` | Gives the analogous canonical at-most-one-dimensional theorem for Nagata rings. |
| `IsJ2Ring.of_nagataRing_dimensionOne` | Retains the exact source equality formulation for Nagata rings. |

The equality hypotheses remain ordinary propositions because they belong to the current proof
context.  The `KrullDimLE` variants are the root APIs because they are weaker and compose through
typeclass search without inventing a dimension equality instance.

## Proof-unit manifest

| Declaration | File | Intended proof unit |
|---|---|---|
| `IsJ2Ring.of_localRing_krullDimLEOne` | `ReasLib/RingTheory/Regular/JRing/DimensionOne.lean` | Verify the finite-type-domain criterion by the one-dimensional local generic-point argument. |
| `IsJ2Ring.of_localRing_dimensionOne` | `ReasLib/RingTheory/Regular/JRing/DimensionOne.lean` | Convert the equality to `Ring.KrullDimLE 1 R` and apply the canonical local theorem. |
| `IsJ2Ring.of_nagataRing_krullDimLEOne` | `ReasLib/RingTheory/Regular/JRing/DimensionOne.lean` | Combine Nagata normalization finiteness with the one-dimensional criterion. |
| `IsJ2Ring.of_nagataRing_dimensionOne` | `ReasLib/RingTheory/Regular/JRing/DimensionOne.lean` | Convert the equality to the canonical dimension predicate and apply the Nagata theorem. |

