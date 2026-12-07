# Complete-module API proof debt

`CompleteModule.lean` owns the canonical action of `AdicCompletion I R` on an
already `I`-adically complete `R`-module.  The data are explicit; only the
scalar-compatibility and finiteness propositions remain deferred during the
statement stage.

## API rationale

| Declaration | Reuse | Design reason |
| --- | --- | --- |
| `IsAdicComplete.completedModule` | 5/5 | The completed-ring action is transported through the canonical equivalence `AdicCompletion.ofLinearEquiv I M`.  It is a named data owner rather than an existentially chosen action.  The definition is only a local instance in this leaf because a global instance would compete with `AdicCompletion.module` when the carrier is itself a completion. |
| `IsAdicComplete.completionLinearEquiv_map_smul` | 5/5 | Scalar compatibility is separated from the equivalence data as a proposition-valued proof unit.  This keeps the action and both directions of the equivalence concrete while isolating the only non-definitional law. |
| `IsAdicComplete.completionLinearEquiv` | 5/5 | This is the bundled linear equivalence over the completed coefficient ring.  Its functions are exactly `AdicCompletion.ofLinearEquiv I M` and its inverse, so no representative or inverse witness is selected. |
| `IsAdicComplete.moduleFinite_of_finite_quotient` | 5/5 | The conclusion is finiteness over the completed ring, not merely over `R`.  Noetherianity and finite reduction modulo `I` are retained because they are the algebraic inputs used by the derived-complete consumer; ordinary adic completeness supplies the canonical action. |

`completedModule` is intentionally marked `implicit_reducible`: downstream
typeclass goals may unfold the named action without exporting a competing
global instance.  The local instance declaration in the owner is therefore a
documented definitional-equality pin, not an additional public datum.

The public imports are split by role.  Mathlib's adic-completion algebra leaf
provides the canonical completed-ring action on `AdicCompletion I M`, while
`ReasLib.RingTheory.AdicCompletion.Finite` owns the finite-quotient criterion.
Neither dependency imports a chapter file.

## Concrete-data audit

`#print axioms IsAdicComplete.completedModule` reports no `sorryAx`.
`IsAdicComplete.completionLinearEquiv` inherits `sorryAx` only from the
Prop-valued scalar-compatibility field; its forward map, inverse map, and
underlying completed-ring action are explicit.

## Proof-unit manifest

| File | Declaration | Proof body | Status |
| --- | --- | --- | --- |
| `ReasLib/RingTheory/AdicCompletion/CompleteModule.lean` | `IsAdicComplete.completionLinearEquiv_map_smul` | `:= sorry` | pending |
| `ReasLib/RingTheory/AdicCompletion/CompleteModule.lean` | `IsAdicComplete.moduleFinite_of_finite_quotient` | `:= sorry` | pending |

The derived-category consumer
`ReasLib/Algebra/Homology/DerivedCategory/Completeness/FiniteModule.lean`
uses these owners directly.  Its source-facing `let` installs ordinary adic
completeness only long enough to select this named action; it does not create a
second module structure owner.
