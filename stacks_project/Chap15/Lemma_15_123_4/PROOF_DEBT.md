# API Rationale: Lemma 15.123.4

| Recalled API | Design reason |
|---|---|
| `PerfectDerived.TorNegOneZero.nonemptyDeterminant` | A perfect object with Tor amplitude in `[-1, 0]` admits determinant data, stated by nonemptiness because representative choices are not canonical. |
| `PerfectDerived.TorNegOneZero` | The Tor-amplitude predicate is a named property independent of a chosen two-term representative. |
| `PerfectDerived.TorNegOneZero.Determinant` | The determinant bundle keeps the line, canonical element, and representative comparison coherent. |
| `PerfectDerived.TorNegOneZero.Determinant.det` | The determinant element is exposed as data inside the chosen bundle. |
| `PerfectDerived.TorNegOneZero.Determinant.line` | The associated invertible line is a separate projection used by Picard and vanishing arguments. |
| `PerfectDerived.TorNegOneZero.Determinant.rankZero_iff` | Rank zero is characterized in the determinant model, linking Tor amplitude to existence behavior of the canonical element. |
| `PerfectDerived.TorNegOneZero.Determinant.map_canonicalElement` | The determinant map preserves the canonical element, fixing transport normalization. |
| `PerfectDerived.TorNegOneZero.Determinant.representativeIso_hom_canonicalElement` | The representative isomorphism sends the concrete complex element to the derived determinant element. |

Tor amplitude is proposition-valued; determinant bundles are chosen only locally through a
nonemptiness theorem.  Line, element, rank criterion, and representative compatibility are separate
projections and laws so no representative complex becomes globally canonical.
