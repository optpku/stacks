# Lemma 15.29.6 API rationale

This entry is a canonical recall block and adds no proof unit.

| Recalled API | Design reason |
| --- | --- |
| `LocalizedModule.Away.Cech.Koszul.extendedIso` | Gives the source-facing orientation from the extended Cech complex to the colimit of powered Koszul stages. |
| `LocalizedModule.Away.Cech.Koszul.stage` | Makes the cohomological reindexing of each powered Koszul complex explicit. |
| `LocalizedModule.Away.Cech.Koszul.step` | Owns the complementary-product transition between consecutive stages. |
| `LocalizedModule.Away.Cech.Koszul.system` | Packages those transitions as the direct `Nat`-indexed system used by the source. |
| `LocalizedModule.Away.Cech.Koszul.cocone` | Records the explicit stage-to-Cech comparison maps and their naturality. |
| `LocalizedModule.Away.Cech.Koszul.colimitComparison` | Exposes the actual comparison morphism from the colimit. |

The chapter does not replace the direct system with the distinct adic inverse
system. All subset, denominator, transition, and comparison data remain in the
owner and are not hidden behind an existential witness.
