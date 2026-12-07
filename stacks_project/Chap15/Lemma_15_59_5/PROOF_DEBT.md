# Lemma 15.59.5 integration

This facade recalls the three independently useful two-out-of-three projections and has no local
proof debt.

| Recalled API | Design reason |
|---|---|
| `IsKFlat.obj₃_of_distinguished` | This projection targets the third vertex when the first two are K-flat, matching one source clause without requiring consumers to permute the triangle. |
| `IsKFlat.obj₂_of_distinguished` | The second-vertex projection is separate because its hypotheses use the first and third vertices and triangle rotation would add avoidable transports. |
| `IsKFlat.obj₁_of_distinguished` | The first-vertex projection completes the symmetric interface and directly consumes K-flatness of the second and third vertices. |
