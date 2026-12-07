# Zero-dimensional henselian proof debt

This leaf records the local-ring specialization that turns a zero-dimensional
Krull bound into a henselian local-ring instance.

## API rationale

| Declaration | Reuse | Design reason |
|---|---:|---|
| `HenselianLocalRing.of_krullDimLE_zero` | 5/5 | The structural `Ring.KrullDimLE 0 R` predicate is the canonical input for the standard zero-dimensional henselian criterion.  Keeping it as an instance argument lets existing dimension APIs feed typeclass search without introducing a new global dimension instance. |

Only a commutative local ring and the zero-dimensional bound are required; no
Noetherian or field assumption is added.

## Proof-unit manifest

| File | Declaration | Proof body | Status |
|---|---|---|---|
| `ReasLib/RingTheory/Henselian/KrullDimension.lean` | `HenselianLocalRing.of_krullDimLE_zero` | `:= sorry` | pending |
