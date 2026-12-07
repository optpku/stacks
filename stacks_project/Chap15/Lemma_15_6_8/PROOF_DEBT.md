# API Rationale: Lemma 15.6.8

| Recalled API | Design reason |
|---|---|
| `ModuleCat.flat S.Bprime` | Flat modules over the pullback ring are the source subcategory for descent. |
| `ModuleCat.Flat S.Bprime` | The bundled flat-module category supplies categorical objects and morphisms. |
| `ModuleCat.Pullback.Flat.property` | The compatibility property characterizes triples arising from flat pullback modules. |
| `ModuleCat.Pullback.Flat.Category` | Compatible flat triples are bundled as the target category. |
| `ModuleCat.Pullback.Flat.baseChangeFunctor` | Base change sends a flat pullback module to its compatible pair of legs. |
| `ModuleCat.Pullback.Flat.rightAdjointFunctor` | The pullback construction is restricted to the compatible flat subcategory. |
| `ModuleCat.Pullback.Flat.rightAdjoint_mem` | The right adjoint lands in flat modules, the closure theorem needed for the restriction. |
| `ModuleCat.Pullback.Flat.unit_isIso` | The adjunction unit is an isomorphism on flat modules, giving full faithfulness. |
| `ModuleCat.Pullback.Flat.baseChangeFunctor_isEquivalence` | The final equivalence packages flat-module descent across the surjective pullback. |

Predicates, categories, functors, closure, unit isomorphism, and equivalence are distinct categorical
layers.  All are derived from the canonical pullback adjunction.
