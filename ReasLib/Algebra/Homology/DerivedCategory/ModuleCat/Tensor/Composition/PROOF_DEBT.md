# Data Audit: Three-ring composition of derived tensor change of rings

This leaf owns the explicit comparison data for tag `08YU`. It has no local proof placeholder.

## API design reasons

| Owner API | Design reason |
|---|---|
| `DerivedTensor.ChangeOfRings.rightFactor` | Names the transported middle factor tensor the final factor, preventing repeated nested scalar-extension expressions. It is an abbreviation of canonical owners. |
| `compIso` | Keeps the ambient fixed-right model `T` explicit and composes projection formula, scalar-extension composition, and associativity isomorphisms. This avoids installing a model through typeclass search. |
| `compIsoApp` | Is the objectwise component of `compIso`, so functor and object comparisons share one data owner. |
| `baseChangeIso` | Reorients the same comparison into the source's base-change formula without adding a new theorem or model. |
| `interchangeIso` | Adds the canonical derived braiding and associator to expose the signed interchange form. Its sign convention therefore remains tied to the generic braiding owner. |

The three ring maps and three derived objects are explicit because they determine the routes. The
aligned universe and commutative-ring boundary match the current ModuleCat facade. Local `DTP` and
`Ext` notations are implementation-only type-expression shorthands.

## Proof-unit and axiom audit

There are no `:= sorry` declarations in
`ReasLib/Algebra/Homology/DerivedCategory/ModuleCat/Tensor/Composition.lean`. Every functor
isomorphism is an explicit composition of existing canonical isomorphisms. It may inherit upstream
coherence proof debt, but no non-`Prop` declaration is selected by `sorry` in this leaf.
