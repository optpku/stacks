# Completion and depth: API design and proof debt

| Declaration | Design reason |
| --- | --- |
| `AdicCompletion.moduleDepth_eq` | Exposes the self-module depth equality in the exact form needed by local-ring applications. |

Both sides deliberately use `moduleDepth` of the ring over itself. This avoids
introducing a second ring-only depth synonym and makes the module-theoretic
owner visible. The Noetherian local assumptions are exactly the completion
setting of the source theorem.

## Exact proof-unit manifest

The declaration `AdicCompletion.moduleDepth_eq` in
`ReasLib/RingTheory/Completion/Depth.lean` has body exactly `:= sorry`.
