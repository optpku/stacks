# Proof debt: algebra-hom lifting squares

This leaf keeps algebra lifting data independent of an ambient target algebra
instance.  The explicit algebra map `π` is part of every declaration because
the same carrier pair can admit several base-compatible maps.

## API design reasons

| Declaration | Role and reason | Proof status |
| --- | --- | --- |
| `AlgHom.HasLift` | Prop-valued existence of a base-compatible algebra lift.  The witness is genuinely existential; no global chosen lift is exposed. | definition, no proof placeholder |
| `AlgHom.toLiftingSquare` | Concrete underlying `RingHom.LiftingSquare`, with upper/lower maps fixed by the algebra structures and input homomorphisms.  Its commutativity law is proved directly, so the data owner has no `sorryAx`. | explicit data |
| `AlgHom.HasLift.toRingSquare` | One-way forgetful bridge from algebra lifts to ring-square lifts.  The converse is intentionally absent because a ring lift need not respect the fixed base algebra. | `:= sorry` |

The public surface stays at `CommSemiring`/`Semiring` generality and does not
introduce an `Algebra B' B` instance, which would select the wrong datum.

## Proof-unit manifest

1. `AlgHom.HasLift.toRingSquare` --
   `ReasLib/RingTheory/AlgHom/Lifting.lean`.
