# API Rationale: Interlude 15.113.5.1

| Recalled API | Design reason |
|---|---|
| `integralClosure.Tame.character` | The tame character is the canonical multiplicative invariant of inertia on the cotangent line, so it belongs to the reusable tame-ramification namespace rather than this calculation. |
| `integralClosure.Tame.quotientHom` | Factoring the character through tame inertia records the mathematically relevant quotient and hides quotient-lift bookkeeping from callers. |
| `integralClosure.Tame.quotientHom_mk` | The quotient-map evaluation rule is exposed separately so computations can simplify representatives without unfolding the quotient construction. |
| `integralClosure.Tame.quotientHom_bijective` | Bijectivity packages the classification of tame inertia by roots of unity and lets later code obtain either injectivity or surjectivity without reproving the structure theorem. |

The facade recalls the minimum computational interface for the tame character.  The character,
its quotient factorization, the representative formula, and the structural bijectivity theorem are
kept separate because downstream arguments consume them at different abstraction levels.
