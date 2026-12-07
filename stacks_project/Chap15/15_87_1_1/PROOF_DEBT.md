# API rationale: 15.87.1.1

| Recalled API | Design reason |
|---|---|
| `CategoryTheory.DerivedLimit.functor` | The canonical total right-derived inverse-limit functor is specialized to sequential abelian-group systems without a chapter-owned construction. |
| `CategoryTheory.DerivedLimit.Stage.evaluation` | Ordinary stage evaluation is owned before passage to derived categories and remains useful independently of the tower. |
| `CategoryTheory.DerivedLimit.Stage.derivedEvaluation` | Derived stage evaluation supplies each tower object while centralizing localization and representative choices. |
| `CategoryTheory.DerivedLimit.Stage.tower` | The explicit stagewise tower for one derived sequential system is reusable data separate from its functorial packaging. |
| `CategoryTheory.DerivedLimit.Stage.towerFunctor` | The functor owner supplies naturality of the tower construction rather than requiring objectwise maps to be rebuilt. |

The additional `#synth HasDerivedCategory (SequentialInverseSystem AddCommGrpCat)` is an intentional
instance smoke test: this derived category is canonical ambient structure, so the chapter neither
reinstalls it locally nor introduces notation for it.
