# Lemma 15.52.2 integration

The chapter directly recalls the essentially-finite-type owner and has no local proof debt.

| Recalled API | Design reason |
|---|---|
| `IsQuasiExcellentRing.of_essFiniteType` | This is the exact localization-of-finite-type permanence statement. The base ring is explicit because it is not determined by the target type. |
| `IsExcellentRing.of_essFiniteType` | The excellence companion combines quasi-excellence and catenarity permanence without introducing a hidden base-ring instance. |
