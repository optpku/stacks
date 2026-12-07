# Krull dimension under henselization: API design and proof debt

| Declaration | Design reason |
| --- | --- |
| `IsHenselizationOf.ringKrullDim_eq` | Returns the equality in the orientation used by dimension calculations for an ordinary henselization. |
| `IsStrictHenselizationOf.ringKrullDim_eq` | Keeps the strict-henselization specialization independently discoverable under its own structure class. |

The declarations intentionally require neither Noetherianity nor a domain:
the dimension comparison is driven by the faithfully-flat and etale-local
owners already imported.

## Exact proof-unit manifest

Both declarations above in
`ReasLib/RingTheory/Henselian/Henselization/KrullDimension.lean` have bodies
exactly `:= sorry`.
