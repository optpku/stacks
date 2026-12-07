# Proof Debt: Local Rings in Directed Ring Colimits

This leaf owns the local-ring properties of canonical directed-colimit maps.
It distinguishes canonical typeclass facts from compatibility evidence and
chosen comparison maps, which remain explicit mathematical inputs.

## API design

| Declaration | Role and design reason | Assumption boundary |
| --- | --- | --- |
| `Ring.DirectLimit.colimitLocalRing` | Installs the canonical local-ring structure on the colimit, allowing downstream local-ring API to work without a repeated local instance. | Requires a nonempty directed coherent system of local rings whose transition maps are local. |
| `Ring.DirectLimit.ofLocal` | Registers locality of the canonical map from a selected stage. The explicit stage already witnesses nonemptiness of the index. | Requires directedness, system coherence, and locality of all transition maps; the stage ring itself need not be separately restated as local in the public type because locality of the transitions is the operative input. |
| `Ring.DirectLimit.lift_compatible_of_comp` | Bridges bundled equalities of ring homomorphisms to the pointwise compatibility shape consumed by `Ring.DirectLimit.lift`. Both forms occur naturally, so this adapter prevents repeated coercion extensionality at call sites. | No directedness or locality is needed for this purely formal compatibility conversion. |
| `Ring.DirectLimit.lift_isLocalHom` | Proves locality for the induced lift from pointwise-compatible local stage maps. It does not require a local-ring structure on the stages or target, because `IsLocalHom` is the precise unit-reflection property used. | Nonempty directed indexing is needed to reason about representatives; compatibility is explicit and each `g i` is a canonical typeclass premise. |
| `Ring.DirectLimit.lift_isLocalHom_of_comp` | Supplies the bundled-composition companion to `lift_isLocalHom`, matching the common categorical presentation of a compatible cocone. | Has the same mathematical assumptions as the pointwise theorem and delegates only the compatibility-shape conversion. |
| `Ring.DirectLimit.toLimitHom_isLocalHom` | Makes locality of the stage map transported through an explicit ring equivalence available to typeclass search. The selected equivalence stays an ordinary argument, so no choice-dependent algebra structure becomes global. | Assumes locality of the canonical stage map and no local structure on the comparison target. |

The two lift theorems are deliberately retained rather than merged into one
large statement: callers should not need to convert between pointwise and
bundled compatibility merely to use the local-hom conclusion.

## Proof-unit manifest

All bodies below are statement-stage proof debt and are exactly `:= sorry` in
`ReasLib/RingTheory/DirectLimit/Local.lean`.

1. `Ring.DirectLimit.colimitLocalRing`
2. `Ring.DirectLimit.ofLocal`
3. `Ring.DirectLimit.lift_compatible_of_comp`
4. `Ring.DirectLimit.lift_isLocalHom`
5. `Ring.DirectLimit.lift_isLocalHom_of_comp`
6. `Ring.DirectLimit.toLimitHom_isLocalHom`
