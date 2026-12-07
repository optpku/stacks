# API Rationale: Lemma 15.107.5

| Recalled API | Design reason |
|---|---|
| `typed specialization of IsGeometricallyUnibranch.StrictHenselization.iff_uniqueMinimalPrime` | The source check states the intrinsic geometric class through unique minimal prime of any chosen strict Henselization. |
| `IsGeometricallyUnibranch.StrictHenselization.uniqueMinimalPrime` | The forward theorem exposes the concrete consequence needed for branch counting. |
| `IsGeometricallyUnibranch.StrictHenselization.of_uniqueMinimalPrime` | The converse recovers the intrinsic class from the chosen strict-Henselization property. |

Strict Henselization remains explicit data; geometric unibranchness is the invariant proposition.
Atomic directions coexist with the equivalence for direct construction and rewriting.
