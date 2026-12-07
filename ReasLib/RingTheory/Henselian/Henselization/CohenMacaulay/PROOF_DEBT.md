# Cohen-Macaulayness under henselization: API design and proof debt

| Declaration | Design reason |
| --- | --- |
| `IsHenselizationOf.cohenMacaulay_tfae` | Packages all three self-module Cohen-Macaulay propositions for source-faithful use. |
| `IsHenselizationOf.cohenMacaulay_iff` | Provides a direct ordinary-henselization rewrite for downstream local algebra. |
| `IsStrictHenselizationOf.cohenMacaulay_iff` | Provides the strict pairwise rewrite with the same self-module formulation. |

`Module.CohenMacaulay R R` is retained rather than introducing a competing
ring-level abbreviation. The pairwise views explicitly request target
Noetherianity because that is part of the current Cohen-Macaulay module API.

## Exact proof-unit manifest

All three declarations above in
`ReasLib/RingTheory/Henselian/Henselization/CohenMacaulay.lean` have bodies
exactly `:= sorry`.
