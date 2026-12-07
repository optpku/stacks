# API Rationale: Lemma 15.90.7

| Recalled API | Design reason |
|---|---|
| `KoszulComplex.Cohomology.H1.span_le_annihilator` | Coefficient-uniform statement that the generated ideal annihilates degree-one Koszul cohomology. |

The conclusion is attached to the invariant cohomology owner rather than to one chosen relation
presentation, so arbitrary coefficient modules reuse the same API.
