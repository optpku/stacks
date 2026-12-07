# Completion and Cohen-Macaulayness: API design and proof debt

| Declaration | Design reason |
| --- | --- |
| `AdicCompletion.cohenMacaulay_iff` | Packages preservation and reflection as one symmetric criterion, stated on the canonical self modules. |

The public statement uses `Module.CohenMacaulay A A` on both sides so it can
reuse the module-level flat-fiber theorem without manufacturing ring-property
instances. The Noetherian local assumptions identify the canonical maximal
ideal completion.

## Exact proof-unit manifest

The declaration `AdicCompletion.cohenMacaulay_iff` in
`ReasLib/RingTheory/Completion/CohenMacaulay.lean` has body exactly `:= sorry`.
