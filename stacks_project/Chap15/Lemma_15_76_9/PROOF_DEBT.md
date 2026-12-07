# API Rationale: Lemma 15.76.9

| Recalled API | Design reason |
|---|---|
| `DerivedCategory.QuotientLifting.exists_finiteProjective` | Henselian-quotient specialization yielding a bounded-above finite-projective lift with the required termwise freeness. |

The henselian and quotient hypotheses remain explicit owner parameters; no lifted representative is
selected in the source facade.
