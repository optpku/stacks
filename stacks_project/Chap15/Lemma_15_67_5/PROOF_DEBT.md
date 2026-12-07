# Lemma 15.67.5 integration

This facade recalls interval Tor-amplitude propagation through triangles and shifts; it introduces
no triangle, shift isomorphism, instance, or proof body.

| Recalled API | Design reason |
|---|---|
| `TorAmplitude.obj₃_of_distinguished` | The third-vertex theorem incorporates the required endpoint shift on the first vertex and avoids manual triangle rotation. |
| `TorAmplitude.obj₂_of_distinguished` | The middle-vertex direction has unshifted common endpoints and is separately named for direct source use. |
| `TorAmplitude.obj₁_of_distinguished` | The first-vertex direction owns its asymmetric shifted interval, preventing repeated sign and endpoint arithmetic. |
| `DerivedTensor.hasTorAmplitudeIn_shift_iff` | The shift equivalence centralizes translation of both interval endpoints and supports rewriting in either direction. |
| `DerivedTensor.hasFiniteTorDimension_shift_iff` | Finite Tor dimension is shift-invariant without retaining a chosen interval, so it has a dedicated weaker equivalence. |
