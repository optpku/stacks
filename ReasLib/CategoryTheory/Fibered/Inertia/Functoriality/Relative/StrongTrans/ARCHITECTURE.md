# Relative inertia strong transformations

The relative strong-transformation directory is a specialization boundary for the pseudo-comma
inertia pseudofunctor.  Its public maps are inherited from the neutral relative action.

## Three owners

* `Forget/Construction.lean` owns the comparison between relative inertia followed by forgetting
  and the pseudo-comma left-endpoint projection.
* `IdentitySection/Construction.lean` is the compatibility aggregate for the comparison between
  the left-endpoint projection followed by the neutral identity section and relative inertia.
  `IdentitySection/Construction/Component.lean` owns its public component, naturality, and
  verticality data; `IdentitySection/Construction/StrongTrans.lean` keeps the coherence witnesses
  private and owns the bundled strong transformation.
* `ToInertia/Construction.lean` owns the universe-changing comparison to absolute inertia of the
  left endpoint.

Each owner has a separate `Computations` leaf.  The leaf exposes `app`, forward and inverse
components, and identity underlying arrows so downstream proofs never need to unfold the
`StrongTrans` record.  Tags `042H`, `04Z3`, and `04Z5` distinguish the three semantic routes while
keeping all of them discoverable from the chapter-facing API.

## Why the split is necessary

The `StrongTrans` record contains Type-valued component and naturality isomorphism data together
with Prop-valued `2`-cell, identity, and composition coherence.  The former must be owned by the
neutral relative constructions; the latter may remain proof debt in the private implementation
namespace.  Combining them into one large source-facing definition would make a consumer unfold
coherence to use a simple objectwise identity, and would also obscure which assumptions are
actually mathematical.

The `toInertia` route is intentionally not an instance: its codomain changes universe and typeclass
search should not select it as a canonical map.  Likewise, forgetful and identity-section
transformations are named definitions, not global instances, to avoid loops between the relative
action and its endpoint projections.

## Import route

Use `Relative/Action/Construction` for the map owner, the relevant `StrongTrans/*/Construction`
file for bundled data, and the matching `Computations` file for readouts.  For the neutral section,
consumers needing only the explicit comparison may import `IdentitySection/Construction/Component`,
while consumers constructing or inspecting the bundled transformation may import
`IdentitySection/Construction/StrongTrans`.  The historical `IdentitySection/Construction` path
re-exports both leaves.  The aggregate files only re-export those layers.  A proposed new lemma
should first be checked against
`Relative/ToInertia` or `Relative/Action`; if it merely projects an existing field, add it to a
computation leaf instead of introducing another wrapper.
