# API Rationale: Lemma 15.116.14

| Recalled API | Design reason |
|---|---|
| `KummerArtinSchreier.Ramification.isGalois` | The quotient extension is packaged as Galois before splitting into ramification cases. |
| `KummerArtinSchreier.Ramification.classification` | The classification theorem gives an exhaustive ramification alternative on the canonical quotient presentation. |
| `KummerArtinSchreier.Ramification.trivialOrUnramified` | The nonramified branch is isolated so callers can consume its disjunction without unpacking the full classification. |
| `KummerArtinSchreier.Ramification.totallyRamified` | The totally ramified branch receives a direct theorem with its exact valuation hypotheses. |
| `KummerArtinSchreier.Ramification.inseparableResidue` | The remaining case exposes the inseparable residue phenomenon separately from total ramification. |
| `KummerArtinSchreier.Ramification.HasInseparableResidue` | Inseparable residue behavior is a named proposition because it recurs in descent and elimination statements. |

The Galois fact, exhaustive classification, and individual branches are deliberately distinct.
The named residue predicate records a mathematical property rather than selecting a residue-field
element or extension model.
