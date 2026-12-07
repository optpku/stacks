# Finite fibre-product module API

## API design reason

`CategoryTheory.ModuleCat.Pullback.rightAdjoint_finite` states precisely the closure property
needed by consumers of the shared fibre-product right adjoint.  Its inputs are the existing
pullback situation `S`, a pullback-module triple `X`, and explicit finiteness proofs for the two
components.  The conclusion applies `Module.Finite` directly to the canonical right-adjoint
object, so no second fibre-product model or comparison equivalence is introduced.

The finiteness proofs are ordinary explicit hypotheses rather than temporary instances.  They
belong to the particular object `X`, and this form lets callers pass local evidence without
installing ambient typeclass pins.  No Noetherian, projective, flat, or finite-presentation
hypothesis is required; componentwise finite generation and the surjective pullback situation are
the exact mathematical boundary.

The leaf imports Mathlib's finiteness predicate because it occurs in the public type and the
shared surjective-pullback adjunction because it owns both `S` and the right adjoint.  It defines no
local notation or instance.

## Proof-unit manifest

`CategoryTheory.ModuleCat.Pullback.rightAdjoint_finite` in
`ReasLib/Algebra/Category/ModuleCat/ChangeOfRings/PullbackAdjunction/Finite.lean` has body exactly
`:= sorry`.

The declaration is proposition-valued and the leaf introduces no concrete data.  Private-overlay
compilation reports the expected theorem axiom set
`[propext, sorryAx, Classical.choice, Quot.sound]`.
