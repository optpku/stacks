# Normality under henselization: API design and proof debt

| Declaration | Design reason |
| --- | --- |
| `IsHenselizationOf.isNormalRing_tfae` | Packages the textbook three-way equivalence while allowing the forward ind-etale and reverse faithfully-flat arguments to remain separately owned. |
| `IsHenselizationOf.isNormalRing_iff` | Provides a direct pairwise rewrite for ordinary henselizations. |
| `IsStrictHenselizationOf.isNormalRing_iff` | Provides the corresponding direct rewrite for strict henselizations. |

No Noetherian hypothesis is imposed: the underlying normality ascent and
descent APIs do not require it. The owner depends on
`RingHom.IndEtale.isNormalRing` for the forward direction rather than
duplicating the ind-etale argument.

## Exact proof-unit manifest

All three declarations above in
`ReasLib/RingTheory/Henselian/Henselization/Normal.lean` have bodies exactly
`:= sorry`.
