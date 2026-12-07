# Composition of regular maps: API design and proof debt

| Declaration | Design reason |
| --- | --- |
| `RingHom.Regular.isRegularRing` | Separates the regular-target consequence used beyond the composition lemma; it belongs here because it ascends regularity along a regular map. |
| `RingHom.Regular.comp_of_noetherianFibers` | States the exact composition theorem with Noetherianity of every composite fiber supplied explicitly. |
| `RingHom.Regular.comp` | Provides the common Noetherian-target specialization, where fiber Noetherianity is canonical. |

The dependent family `hfiber` is an explicit argument rather than a collection
of generated instances: its proofs vary with the source prime and are local
evidence for this composition. The convenience theorem uses
`[IsNoetherianRing C]` because that is a stable property of the target ring.

## Exact proof-unit manifest

The following three declarations in `ReasLib/RingTheory/Regular/Composition.lean`
have bodies exactly `:= sorry`:

1. `RingHom.Regular.isRegularRing`
2. `RingHom.Regular.comp_of_noetherianFibers`
3. `RingHom.Regular.comp`
