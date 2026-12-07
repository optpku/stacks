# API Rationale: Lemma 15.5.4

| Recalled API | Design reason |
|---|---|
| `ModuleCat.Pullback.rightAdjoint` | The pullback-module construction is bundled as the right adjoint to scalar extension. |
| `ModuleCat.Pullback.adjunction` | The adjunction packages unit, counit, and hom-set equivalences coherently. |

Functor data and its adjunction law are separated so categorical consumers can use either without
unfolding module triples.
