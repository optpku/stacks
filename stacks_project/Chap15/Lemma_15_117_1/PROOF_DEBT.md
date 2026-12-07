# API Rationale: Lemma 15.117.1

| Recalled API | Design reason |
|---|---|
| `IsSolutionFor.of_finite_extension` | A solution over a finite extension descends through the canonical finite DVR extension interface. |
| `IsSolutionFor` | The conclusion uses the common branchwise solution predicate, ensuring compatibility with the preceding Epp infrastructure. |

The descent theorem is property-level and does not choose a new normalization branch or finite
field model.  The facade therefore needs no chapter-specific data API.
