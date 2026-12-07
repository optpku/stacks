# API Rationale: Remark 15.7.8

| Recalled API | Design reason |
|---|---|
| `FiberProductBaseChangeSituation.relativeFpFlatModuleProperty` | Relative finitely presented flat modules are selected by a reusable source-category property. |
| `FiberProductBaseChangeSituation.relativeFpFlatQuotientProperty` | The quotient-compatible refinement records the extra descent condition separately. |
| `FiberProductBaseChangeSituation.relativeFpFlatPullbackProperty` | Pullback systems carry their own relative fp-flat property. |
| `FiberProductBaseChangeSituation.relativeFpFlatPullbackQuotientProperty` | The quotient refinement on systems matches the source-side subcategory. |
| `RelativeFpFlatQuotient.baseChangeFunctor` | Base change is restricted to the quotient-compatible fp-flat categories. |
| `RelativeFpFlatQuotient.fiberProductFunctor` | The fiber-product construction provides the inverse-direction functor. |
| `RelativeFpFlatQuotient.baseChangeFunctor_obj_hom` | The object-level hom formula exposes the canonical comparison used in calculations. |
| `RelativeFpFlatQuotient.fiberProductUnderFunctor_obj_hom` | The inverse functor's object map receives its corresponding formula. |
| `RelativeFpFlatQuotient.baseChange_isEquivalence` | The equivalence packages the complete quotient-compatible descent theorem. |

Source and target properties, functors, formulas, and equivalence are distinct layers.  Quotient
compatibility is explicit rather than hidden inside flatness.
