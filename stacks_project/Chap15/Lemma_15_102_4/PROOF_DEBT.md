# API Rationale: Lemma 15.102.4

| Recalled API | Design reason |
|---|---|
| `CategoryTheory.DerivedCategory.IdealPower.ExtImage.restriction` | The canonical derived Ext map from an adic submodule stage is exposed before any image-bound hypotheses. |
| `CategoryTheory.DerivedCategory.IdealPower.ExtImage.ImageBound` | The pointwise predicate isolates containment of one map's range in the prescribed shallower ideal-power stage. |
| `CategoryTheory.DerivedCategory.IdealPower.ExtImage.EventuallyBounded` | One cutoff for all deeper stages is the invariant asymptotic statement used in pro-arguments. |
| `CategoryTheory.DerivedCategory.IdealPower.ExtImage.eventuallyBounded_of_isPseudoCoherent` | Pseudo-coherence plus target finiteness produces the eventual bound without adding unrelated boundedness assumptions. |
| `typed specialization of CategoryTheory.DerivedCategory.IdealPower.ExtImage.eventuallyBounded_of_isPseudoCoherent` | The source check records the exact range inclusion and `n - c` indexing for a fixed derived object, module, and degree. |

Map data, a one-stage bound, and the eventual predicate are separate layers.  This lets callers use
the restriction map without Noetherian hypotheses and lets later proofs compose the asymptotic
property without unpacking an existential at every stage.
