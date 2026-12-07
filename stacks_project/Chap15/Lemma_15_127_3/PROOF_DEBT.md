# API Rationale: Lemma 15.127.3

| Recalled API | Design reason |
|---|---|
| `DerivedCategory.exists_exactPairing_iff_isPerfect` | Perfectness is characterized by existence of an exact pairing, a basis-free duality formulation. |
| `DerivedCategory.isLeftDualizable_iff_isPerfect` | The categorical dualizability criterion connects perfect complexes to the ambient monoidal category. |
| `DerivedCategory.Perfect.Duality.leftDualIso` | The canonical perfect dual is identified with any categorical left dual, avoiding competing dual models. |

Existence of a pairing, dualizability, and comparison of dual objects are separate levels.  Pairings
and dual witnesses are noncanonical, while their comparison to the standard perfect dual is
canonical up to the named isomorphism.
