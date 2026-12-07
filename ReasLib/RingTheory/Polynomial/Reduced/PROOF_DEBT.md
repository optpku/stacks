# Reduced polynomial-ring proof debt

This leaf owns the coefficientwise reducedness instance for one-variable
polynomial rings.

## API rationale

| Declaration | Reuse | Design reason |
|---|---:|---|
| `Polynomial.instIsReduced` | 5/5 | `IsReduced` is a canonical typeclass property and Mathlib consumers expect instance synthesis when the coefficient ring is reduced.  The instance is the appropriate owner, not a parallel theorem or local pin. |

The exact `[CommRing R] [IsReduced R]` boundary is retained; no domain or
Noetherian strengthening is imposed.

## Proof-unit manifest

| File | Declaration | Proof body | Status |
|---|---|---|---|
| `ReasLib/RingTheory/Polynomial/Reduced.lean` | `Polynomial.instIsReduced` | `:= sorry` | pending |
