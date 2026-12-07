# API Rationale: Lemma 15.91.19

| Recalled API | Design reason |
|---|---|
| `LocalizedModule.Away.BeauvilleLaszlo.finiteProjective_iff_baseChange_and_localizedAway_of_glueingPair` | The combined finite-projective criterion is the source result and deliberately does not assume that the module was already glueable. |
| `LocalizedModule.Away.BeauvilleLaszlo.flat_iff_baseChange_and_localizedAway_of_glueingPair` | The flat criterion is recalled alongside it because finite projectivity is assembled from finite generation and flatness over the same two branches. |

Both statements use the canonical target-first tensor orientation and the generic explicit ring map.
Keeping flatness as an independent owner theorem avoids duplicating its proof inside the
finite-projective criterion and preserves reuse for nonfinite modules.
