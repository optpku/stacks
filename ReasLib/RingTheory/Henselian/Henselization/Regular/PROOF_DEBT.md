# Regular local rings under henselization: API design and proof debt

| Declaration | Design reason |
| --- | --- |
| `IsHenselizationOf.isRegularLocalRing_tfae` | Gives the source theorem's three-way comparison as one reusable proposition. |
| `IsHenselizationOf.isRegularLocalRing_iff` | Offers the ordinary pairwise rewrite expected by property transport. |
| `IsStrictHenselizationOf.isRegularLocalRing_iff` | Offers the strict pairwise rewrite under its canonical structure class. |

The Noetherian instance is kept on the base ring. Henselization
Noetherianity and the regular-fiber/flat comparison provide the target facts,
so the pairwise public surface does not force a redundant target instance.

## Exact proof-unit manifest

All three declarations above in
`ReasLib/RingTheory/Henselian/Henselization/Regular.lean` have bodies exactly
`:= sorry`.
