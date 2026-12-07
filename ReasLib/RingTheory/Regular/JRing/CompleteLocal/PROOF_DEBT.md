# Proof debt: complete local J-rings

## API design

| Declaration | API reason |
|---|---|
| `IsJ0Ring.completeLocalDomain` | Registers the canonical `J-0` property of a Noetherian complete local domain as an instance, allowing later generic J-ring criteria to find it automatically. |
| `IsJ2Ring.completeLocal` | Registers the stronger canonical `J-2` property for every Noetherian complete local ring.  It is separate from the domain theorem because the conclusion does not require the ring to be a domain. |

Both declarations are proposition-valued instances determined solely by canonical ring properties;
there is no local-instance pin or selected coefficient ring in the API.

## Proof-unit manifest

| Declaration | File | Intended proof unit |
|---|---|---|
| `IsJ0Ring.completeLocalDomain` | `ReasLib/RingTheory/Regular/JRing/CompleteLocal.lean` | Use the derivation and non-pth-power criteria to obtain a nonempty regular open subset. |
| `IsJ2Ring.completeLocal` | `ReasLib/RingTheory/Regular/JRing/CompleteLocal.lean` | Apply the finite-type-domain characterization of `J-2` together with complete-local `J-0` descent. |

