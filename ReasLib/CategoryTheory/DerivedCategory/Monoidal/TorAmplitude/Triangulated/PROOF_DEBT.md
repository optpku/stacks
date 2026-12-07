# Proof Debt: Triangulated Tor-Amplitude

Each row is one proposition-valued theorem or instance.  No triangle, tensor functor, or
comparison map is selected by these statements.

| Owner module | Proof unit | Required mathematical content |
|---|---|---|
| `TorAmplitude/Triangulated` | `TorAmplitude.Lower.obj₃_of_distinguished` | Tensor the triangle with each degree-zero test object and apply the third-vertex `IsGE` theorem. |
| `TorAmplitude/Triangulated` | `TorAmplitude.Lower.obj₂_of_distinguished` | Tensor the triangle with each degree-zero test object and apply the middle-vertex `IsGE` theorem. |
| `TorAmplitude/Triangulated` | `TorAmplitude.Lower.obj₁_of_distinguished` | Tensor the triangle with each degree-zero test object and apply the first-vertex `IsGE` theorem. |
| `TorAmplitude/Triangulated` | `TorAmplitude.Upper.obj₃_of_distinguished` | Tensor the triangle with each degree-zero test object and apply the third-vertex `IsLE` theorem. |
| `TorAmplitude/Triangulated` | `TorAmplitude.Upper.obj₂_of_distinguished` | Tensor the triangle with each degree-zero test object and apply the middle-vertex `IsLE` theorem. |
| `TorAmplitude/Triangulated` | `TorAmplitude.Upper.obj₁_of_distinguished` | Tensor the triangle with each degree-zero test object and apply the first-vertex `IsLE` theorem. |
| `TorAmplitude/Triangulated` | `torAmplitudeGE_isTriangulatedClosed₂` | Package the lower middle-vertex theorem as extension closure. |
| `TorAmplitude/Triangulated` | `torAmplitudeLE_isTriangulatedClosed₂` | Package the upper middle-vertex theorem as extension closure. |
| `TorAmplitude/Triangulated` | `torAmplitudeIn_isTriangulatedClosed₂` | Combine lower and upper extension closure for a fixed interval. |
| `TorAmplitude/Triangulated` | `finiteTorDimension_containsZero` | Give a zero object an arbitrary Tor-amplitude interval using vanishing tensor tests. |
| `TorAmplitude/Triangulated` | `finiteTorDimension_isTriangulatedClosed₂` | Enlarge two finite intervals to one common interval and apply the middle-vertex theorem. |
| `TorAmplitude/Triangulated` | `finiteTorDimension_isTriangulated` | Assemble zero, shift, isomorphism, and extension stability. |
| `TorAmplitude/Triangulated` | `TorAmplitude.obj₃_of_distinguished` | Combine the lower and upper third-vertex bounds for Lemma 15.67.5 (1). |
| `TorAmplitude/Triangulated` | `TorAmplitude.obj₂_of_distinguished` | Combine the lower and upper middle-vertex bounds for Lemma 15.67.5 (2). |
| `TorAmplitude/Triangulated` | `TorAmplitude.obj₁_of_distinguished` | Combine the lower and upper first-vertex bounds for Lemma 15.67.5 (3). |

The lower and upper namespaces are separate because triangle rotations shift the two endpoints in
parallel but many clients need only one side. The three interval theorems are convenience
combinations. The six closure instances package these proposition-valued facts for generic
triangulated-object-property infrastructure.

## Proof-unit manifest

All fifteen declarations in
`ReasLib/CategoryTheory/DerivedCategory/Monoidal/TorAmplitude/Triangulated.lean`
listed above have body exactly `:= sorry`.
