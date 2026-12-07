# Proposition 15.50.10 integration

This facade directly recalls the essentially-finite-type transfer theorem and has no local proof
debt.

| Recalled API | Design reason |
|---|---|
| `IsGRing.of_essFiniteType` | The theorem is explicit rather than a global target instance because the target ring does not determine the G-ring base or the algebra map witnessing essential finite type. |
