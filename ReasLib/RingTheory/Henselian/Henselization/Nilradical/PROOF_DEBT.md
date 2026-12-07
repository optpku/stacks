# Nilradicals under henselization: API design and proof debt

| Declaration | Design reason |
| --- | --- |
| `IsHenselizationOf.map_nilradical` | States the ideal-level extension equality directly for ordinary henselization. |
| `IsStrictHenselizationOf.map_nilradical` | States the analogous equality for strict henselization without hiding the distinct structure class behind a disjunction. |

Ideal equality is the reusable primitive: reducedness follows by setting the
nilradical to bottom, while quotient and locally-nilpotent arguments can use
the equality without repackaging it as a ring property.

## Exact proof-unit manifest

Both declarations above in
`ReasLib/RingTheory/Henselian/Henselization/Nilradical.lean` have bodies
exactly `:= sorry`.
