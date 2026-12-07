# Depth under henselization: API design and proof debt

| Declaration | Design reason |
| --- | --- |
| `IsHenselizationOf.moduleDepth_eq` | Exposes self-module depth preservation for the canonical ordinary henselization map. |
| `IsStrictHenselizationOf.moduleDepth_eq` | Exposes the strict-henselization equality without requiring clients to build an intermediate tower. |

The Noetherian assumption remains on the base ring, where depth and the
flat-fiber comparison need it. Target Noetherianity is obtained canonically
from the henselization structure rather than required as an extra parameter.

## Exact proof-unit manifest

Both declarations above in
`ReasLib/RingTheory/Henselian/Henselization/Depth.lean` have bodies exactly
`:= sorry`.
