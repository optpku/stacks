# Reducedness under henselization: API design and proof debt

| Declaration | Design reason |
| --- | --- |
| `IsHenselizationOf.isReduced_tfae` | Presents the three-way source statement atomically for base, henselization, and strict henselization. |
| `IsHenselizationOf.isReduced_iff` | Supplies the common two-ring rewrite without forcing clients to unpack a TFAE list. |
| `IsStrictHenselizationOf.isReduced_iff` | Gives the strict variant the same direct rewrite surface. |

Reducedness needs no Noetherian hypothesis here; adding one would weaken the
reusable faithfully-flat/ind-etale interface. The pairwise theorems are tagged
because they are public ergonomic views, not private consequences.

## Exact proof-unit manifest

All three declarations above in
`ReasLib/RingTheory/Henselian/Henselization/Reduced.lean` have bodies exactly
`:= sorry`.
