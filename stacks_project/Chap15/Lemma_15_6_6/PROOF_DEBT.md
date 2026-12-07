# Lemma 15.6.6 API

This leaf is a source recall of the shared fibre-product right-adjoint surjectivity API.

| Recalled API | Design reason |
|---|---|
| `CategoryTheory.ModuleCat.Pullback.map_surjective` | States the exact source result at the map level: surjectivity of both components implies surjectivity after applying the canonical fibre-product right adjoint. |
| `CategoryTheory.ModuleCat.Pullback.rightAdjoint` | Makes the concrete functor occurring in the theorem visible without retaining the former chapter-local duplicate implementation. |

The situation `S` remains the only explicit source parameter.  The component objects, morphism,
and surjectivity evidence belong to the polymorphic owner theorem and are intentionally not fixed
by this recall.  No local instance or notation is introduced.

The former chapter-internal kernel presentation and quotient-normalization proof units are not
declarations of the current main file.  Their stale manifest was removed when the source became a
direct owner recall.

This file contains only tagged `#check` commands, so it introduces neither `:= sorry` proof units
nor concrete data.
