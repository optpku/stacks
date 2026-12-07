# Proof debt: Krull dimension from ideal heights

The two supremum formulas are kept as separate atomic declarations because
maximal and prime ideals serve different downstream order arguments.  The
ambient ring is unrestricted; the bottom-valued trivial-ring case is part of
the statement rather than an extra `Nontrivial` assumption.

## API design reasons

| Declaration | Role and reason | Proof status |
| --- | --- | --- |
| `Ideal.iSup_isMaximal_height_eq_ringKrullDim` | Maximal-ideal supremum view, matching maximal-spectrum arguments without requiring a conversion theorem at every use site. | `:= sorry` |
| `Ideal.iSup_isPrime_height_eq_ringKrullDim` | Prime-ideal supremum view for chain and localization arguments; it is not made an alias of the maximal version because the indexing predicates differ. | `:= sorry` |

The codomain `WithBot ℕ∞` is explicit in the API to preserve the bottom case
and the existing `ringKrullDim` codomain.

## Proof-unit manifest

1. `Ideal.iSup_isMaximal_height_eq_ringKrullDim` --
   `ReasLib/RingTheory/KrullDimension/Height.lean`.
2. `Ideal.iSup_isPrime_height_eq_ringKrullDim` -- same file.
