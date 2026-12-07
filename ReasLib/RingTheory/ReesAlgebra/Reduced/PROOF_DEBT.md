# Reduced Rees-algebra proof debt

This leaf owns reducedness of the Rees algebra of an ideal over a reduced
commutative ring.

## API rationale

| Declaration | Reuse | Design reason |
|---|---:|---|
| `ReesAlgebra.instIsReduced` | 5/5 | Reducedness is a canonical property of the Rees-algebra carrier, so a global instance lets polynomial and blowup consumers infer it automatically.  The ideal `I` remains explicit because different ideals produce different Rees algebras. |

Only `[CommRing R]` and `[IsReduced R]` are required.  No finite generation,
Noetherian, or regularity assumption is added.

## Proof-unit manifest

| File | Declaration | Proof body | Status |
|---|---|---|---|
| `ReasLib/RingTheory/ReesAlgebra/Reduced.lean` | `ReesAlgebra.instIsReduced` | `:= sorry` | pending |
