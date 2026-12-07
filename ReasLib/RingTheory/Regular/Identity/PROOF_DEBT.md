# Identity regular maps: API design and proof debt

| Declaration | Design reason |
| --- | --- |
| `RingHom.Regular.instId` | Makes the identity map's regularity available canonically, so algebra towers do not need repeated explicit identity proofs. |

The instance is attached to the explicit identity homomorphism rather than to a
new algebra structure. Its only assumptions are the commutative-ring structure
needed to state regularity.

## Exact proof-unit manifest

The declaration `RingHom.Regular.instId` in
`ReasLib/RingTheory/Regular/Identity.lean` has body exactly `:= sorry`.
