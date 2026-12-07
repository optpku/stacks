# API Rationale: Lemma 15.87.5

| Recalled API | Design reason |
|---|---|
| `CategoryTheory.IsDerivedLimit.homShortExact` | Milnor short exact sequence obtained by applying represented Hom to a supplied derived-limit witness. |
| `CategoryTheory.IsDerivedLimit.homTower` | Explicit inverse system of represented Hom groups. |
| `CategoryTheory.IsDerivedLimit.shiftedHomTower` | Shifted tower forming the `R1` term. |

The two towers are concrete data and the short exact sequence is attached to an explicit
`IsDerivedLimit` witness, avoiding any global choice of a derived-limit object.
