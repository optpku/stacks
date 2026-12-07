# API Rationale: Definition 15.113.6

| Recalled API | Design reason |
|---|---|
| `Ideal.wildInertia` | Wild inertia is an intrinsic subgroup of inertia and is therefore owned by the ideal-level ramification API. |
| `Ideal.tameInertia` | Tame inertia is defined as the quotient by wild inertia, making its quotient structure explicit to all consumers. |
| `Ideal.tameExtension` | The subgroup inclusion and quotient projection are exposed as the canonical short exact `GroupExtension`, so group-theoretic arguments do not reconstruct the wild/tame sequence. |
| `integralClosure.Tame.character` | The character gives the canonical action of inertia on the one-dimensional cotangent residue space. |
| `integralClosure.Tame.quotientHom` | The quotient homomorphism states directly that the character descends to tame inertia. |
| `integralClosure.Tame.character_ker` | The kernel theorem characterizes wild inertia without making the defining subgroup depend on a chosen quotient presentation. |
| `integralClosure.Tame.character_surjective` | Surjectivity isolates the roots-of-unity realization of tame inertia for later cardinality and cyclicity arguments. |
| `integralClosure.Tame.quotientHom_bijective` | The bundled bijectivity result is the strongest reusable classification statement and supplies both inverse directions uniformly. |

The definition facade separates intrinsic subgroup and quotient data from the character used to
study them.  This prevents later theorems from depending on implementation details of the quotient
construction.
