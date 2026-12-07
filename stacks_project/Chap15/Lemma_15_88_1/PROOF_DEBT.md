# API rationale: Lemma 15.88.1

| Recalled API | Design reason |
|---|---|
| `ModuleSystem.DerivedLimit.ringedModuleDerivedInverseLimitFunctor` | The canonical total right-derived functor is the mathematical data owner; the facade only preserves its established unqualified export. |
| `ModuleSystem.DerivedLimit.homology_isZero_of_one_lt` | Higher-derived-limit vanishing above degree one is a focused theorem independent of any representative computation. |
| `ModuleSystem.DerivedLimit.isDerivedLimit_of_object` | This theorem gives the Milnor derived-limit presentation for the fixed-limit-ring stage tower without redefining that tower in the chapter. |
| `ModuleSystem.DerivedLimit.rightAcyclic_of_isMittagLeffler` | The varying-ring Mittag-Leffler condition is isolated as the reusable right-acyclicity criterion. |
| `ModuleSystem.DerivedLimit.exists_termwiseRightAcyclic_representative` | The representative stays existential in `Prop`, so no global complex is selected by statement-stage proof debt. |
| `ModuleSystem.DerivedLimit.computes_of_termwiseRightAcyclic` | A supplied termwise acyclic representative computes the derived functor, keeping the fixed-model theorem separate from existential availability. |

The exports `ringedModuleLimitTower`, `ringedModuleInverseLimitFunctor`, and
`ringedModuleDerivedInverseLimitFunctor` preserve existing call sites while ownership stays in the
neutral leaf. The scoped `R lim(K)` notation transparently expands to that functor application and
introduces no second construction.
