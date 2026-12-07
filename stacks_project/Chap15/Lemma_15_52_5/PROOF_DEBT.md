# Lemma 15.52.5 integration

The chapter directly recalls the quasi-excellent-to-Nagata owner and has no local proof debt.

| Recalled API | Design reason |
|---|---|
| `IsQuasiExcellentRing.nagataRing` | The theorem remains universe-polymorphic, so it can be used when the J-2 test universe differs from the ring universe. |
| `IsQuasiExcellentRing.toNagataRing` | The instance is deliberately same-universe because `NagataRing R` cannot determine an otherwise free universe parameter. |
