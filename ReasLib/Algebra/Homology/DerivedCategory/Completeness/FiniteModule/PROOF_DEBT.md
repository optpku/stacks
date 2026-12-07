# Derived-complete finite-module API proof debt

`FiniteModule.lean` is the derived-category-facing owner for the finite
reduction consequences of ordinary adic completeness.  All declarations here
are propositions and therefore use `:= sorry` at the statement stage; no
module structure or completion object is manufactured by a placeholder.

## API rationale

| Declaration | Reuse | Design reason |
| --- | --- | --- |
| `ModuleCat.IsDerivedCompleteWithRespectTo.isAdicComplete_of_finite_quotient` | 5/5 | This is the source-facing bridge from derived completeness to the canonical `IsAdicComplete` predicate.  The finite quotient remains an explicit typeclass input because it is the reusable algebraic hypothesis, while the derived-completeness proof stays an ordinary argument. |
| `ModuleCat.IsDerivedCompleteWithRespectTo.moduleFinite_over_adicCompletion_of_finite_quotient` | 5/5 | The conclusion is finiteness of the original module over `AdicCompletion I A`, using the named `IsAdicComplete.completedModule` action.  The temporary completeness binding is a source adapter for instance inference; it is deliberately not exported as a global module instance. |
| `ModuleCat.IsDerivedCompleteWithRespectTo.moduleFinite_adicCompletion_of_finite_quotient` | 4/5 | This companion states finiteness for the canonical ordinary completion itself.  Keeping it separate avoids conflating finiteness of `M` over the completed ring with finiteness of `AdicCompletion I M`, which have different downstream carriers. |

The leaf imports `CompleteModule` directly and has no chapter dependency.  The
three statements expose only canonical predicates (`IsAdicComplete` and
`Module.Finite`); no quotient representative, chosen lift, or local notation
is part of the public API.

## Proof-unit manifest

| File | Declaration | Proof body | Status |
| --- | --- | --- | --- |
| `ReasLib/Algebra/Homology/DerivedCategory/Completeness/FiniteModule.lean` | `ModuleCat.IsDerivedCompleteWithRespectTo.isAdicComplete_of_finite_quotient` | `:= sorry` | pending |
| `ReasLib/Algebra/Homology/DerivedCategory/Completeness/FiniteModule.lean` | `ModuleCat.IsDerivedCompleteWithRespectTo.moduleFinite_over_adicCompletion_of_finite_quotient` | `:= sorry` | pending |
| `ReasLib/Algebra/Homology/DerivedCategory/Completeness/FiniteModule.lean` | `ModuleCat.IsDerivedCompleteWithRespectTo.moduleFinite_adicCompletion_of_finite_quotient` | `:= sorry` | pending |

## Source-facing checks

`stacks_project/Chap15/Lemma_15_95_5.lean` is a check-only facade.  Its
full-type checks preserve the two labeled source clauses and separately check
finiteness of `AdicCompletion I M` and the core
`IsAdicComplete.moduleFinite_of_finite_quotient` theorem.  The local
`completedModule` instance is installed only while elaborating those expected
types; no competing global action is exported.
