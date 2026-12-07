# Lemma 15.25.7 API rationale

This entry recalls two local essential-finiteness owner theorems and adds no
proof unit.

| Recalled API | Design reason |
| --- | --- |
| `Algebra.EssFinitePresentation.ofFlatEssFiniteTypeLocalValuationRing` | Algebra clause, preserving the local-map and flatness assumptions. |
| `Module.FinitePresentation.ofFiniteFlatEssFiniteTypeLocalValuationRing` | Module clause, preserving finiteness over `B` and flatness over `A` without choosing a neighborhood presentation. |

`IsLocalRing B` and `IsLocalHom (algebraMap A B)` are retained in both
statements because the essential-finite-type descent is local; they are not
artifacts of the chapter proof.
