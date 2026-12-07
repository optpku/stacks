# API Rationale: Lemma 15.3.2

| Recalled API | Design reason |
|---|---|
| `ShortComplex.ShortExact.stablyFree_X₂` | In a short exact sequence, stable freeness of the endpoints yields stable freeness of the middle term. |
| `ShortComplex.ShortExact.stablyFree_X₃` | The quotient term receives its corresponding two-out-of-three theorem under the required projective hypotheses. |
| `ShortComplex.ShortExact.stablyFree_X₁` | The submodule term completes the symmetric short-exact interface. |

The three positional theorems are separate so each direction exposes exactly the hypotheses needed
for that term and no chosen splitting.
