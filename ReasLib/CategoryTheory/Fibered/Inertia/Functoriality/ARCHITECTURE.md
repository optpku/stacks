# Inertia functoriality architecture

The functoriality directory is the action layer for inertia.  Its owner order is intentional:

```text
neutral construction
  -> local hom-functor and 2-cell action
  -> identity/composition comparison isomorphisms
  -> pseudofunctor and typed specializations
```

## One action, several views

`Map/Construction.lean` owns the map induced by an invertibly commuting square of based functors.
The absolute map is only the specialization with the right leg `𝟭 C`; it reuses the relative map
and its square comparison.  This prevents the absolute and relative APIs from drifting apart.
`NatTrans/Construction.lean` then turns a based natural transformation into a based 2-cell.  Its
`component`, `component.naturality`, and `component.isHomLift` declarations are the semantic owner
of the construction; `mapFunctor` and `mapIso` are derived interfaces, not alternate maps.

The same action is exposed in three useful forms:

* `map` is the object/1-cell operation for consumers that already have a square;
* `mapFunctor` is the functor on a single hom category and is the smallest interface for local
  natural-transformation arguments;
* `pseudofunctor` packages all hom actions and comparison isomorphisms for bicategorical use.

Keeping these forms separate matters for reuse.  A proof about one map should not need the global
pseudofunctor, while a pseudofunctor consumer must see exactly the same `map` and `map₂` owners.

## Comparison data versus laws

`Comparison/Identity` and `Comparison/Composition` own the Type-valued comparison isomorphisms
`mapIdIso` and `mapCompIso`. Their construction leaves retain the objectwise `app` data and the
naturality/verticality laws required to assemble each based isomorphism; the computation leaves
expose packaged components and underlying-arrow formulas. Both forward and inverse objectwise
components have direct `IsHomLift` witnesses. The split is not cosmetic: a downstream proof can
import only the comparison family it needs, and proof debt remains in Prop-valued laws rather than
being hidden in a chosen functor.

`Strict.lean` is a presentation bridge from the strict pseudofunctor to the ordinary
`Pseudofunctor` API.  It does not define a second action.  The implementation helper in
`Pseudofunctor.lean` is private; only `strictPseudofunctor` and `pseudofunctor` are public owners.

## Relative action and typed bridges

`Relative/Action` repeats the same three-layer split for the pseudo-comma category.  The relative
map is the neutral owner; its `map₂` component and local `mapFunctor` are the reusable readouts.
`Relative/ToInertia` owns the comparison to absolute inertia, including both directions of its
`Iso` naturality.  Cartesian, groupoid, setoid, and set leaves only add preservation properties or
type-specific bridges.  They must delegate to these neutral declarations rather than reconstructing
the pseudo-comma object or its action.

The typed Groupoids/Setoids/Sets action computation files are therefore readout bridges.  Their
`map`, `map₂`, `mapFunctor`, and `mapIso` tags (`04Z4`) identify the public route for consumers, but
the declarations remain thin specializations of `BasedCategory.Inertia.map` and
`BasedCategory.Inertia.map₂`.  This is why a typed consumer can import its own leaf while a proof
about the underlying action can stay at the neutral owner.

At the local-hom boundary, each typed `mapFunctor.map` component and both directions of
`mapIso` expose the same three readouts: the component itself, its underlying arrow, and its
`IsHomLift` witness. These are theorem-level projections of the existing `map₂` owner, so a
consumer assembling a typed natural isomorphism or modification does not need to unfold either
the local hom functor or the global pseudofunctor.

The same rule applies to comparison verticality. The generic
`FiberedCategoryOver.TwoCell.app.isHomLiftId` family is the common support owner, while each typed
`mapIdIso` and `mapCompIso` leaf exposes forward and inverse `hom.app.isHomLift` bridges. A caller
assembling a typed modification therefore does not need to descend through `toBasedNatTrans`, but
the typed leaf still introduces no new comparison datum.

The forgetful and identity-section strong-transformation owners follow the same direction rule:
their component namespaces expose both `naturality` and `invNaturality`, and both
`component.isHomLift` and `component.inv.isHomLift`. The pseudo-comma specializations repeat only
these laws at their bundled endpoint boundary; they do not introduce another forgetful or section
functor.

The typed naturality leaves for Cartesian, Groupoids, Setoids, and Sets import their corresponding
map `Construction` owner and the neutral naturality construction. The set-fibred leaf lifts the
neutral cell with the generic induced-bicategory `isoMk/toAmbient` bridge rather than introducing
a Sets-specific `BasedFunctorIso` alias. Typed strong-transformation constructions import only the
neutral forget/identity-section construction leaves, so no owner layer reaches a computation
aggregate through a compatibility root.

## Parameters, namespaces, and imports

Base categories and universe levels are implicit wherever Lean can infer them.  A fixed universe is
made explicit only in a bridge whose codomain is a bundled `FiberedCategoryOver`; this is a
definitional-equality boundary, not mathematical input.  Canonical category instances remain
ambient instance parameters.  No local `letI` is used to recreate the inertia action: a recurring
canonical instance belongs at the neutral owner.

Import `Map/Construction` or `NatTrans/Construction` for data, the matching `Computations` leaf for
formulas, and `Pseudofunctor` only for bicategorical coherence.  The aggregate files preserve old
import paths but do not add aliases.  New declarations should be placed at the lowest layer whose
assumptions express their meaning.

## 2026-08-06: relative readouts are bridge metadata

The relative action leaves now tag the application, underlying-arrow, naturality, extensionality,
and comparison-whiskering readouts with `04Z4`; the relative-to-absolute leaves use `04Z5`.  These
tags do not make a second owner.  They make the exact formulas discoverable from a pseudo-comma
consumer while the Type-valued maps and comparison isomorphisms remain owned by the construction
files above.  In particular, `pseudofunctor.obj`, `pseudofunctor.map`, and `pseudofunctor.map₂`
are computational bridges, not new actions.  This keeps a proof that starts with a relative
component at the neutral `map₂.component` API, and lets a chapter-facing proof import only the
small computation leaf it needs.

The forward and inverse `toInertiaIso` naturality statements are both recorded because an
equivalence consumer commonly changes direction during cancellation.  Omitting the inverse
formula would force downstream proofs to unfold an `Iso`, which is a sign that the comparison API
is at the wrong abstraction boundary.

## Strong transformations are packaging, not new maps

`StrongTrans/Forget` and `StrongTrans/IdentitySection` package the already-owned forgetful map and
identity section into bicategorical strong transformations.  Their `component` and
`naturalityIso` declarations are the data owners; the `strongTrans` declarations only supply the
three coherence fields required by `Pseudofunctor.StrongTrans`.  The coherence proofs stay private
because they are implementation obligations, while the public component/naturality readouts are
tagged for consumers that need to move between the bundled and objectwise views.

The relative versions use the same pattern.  A relative `forget.strongTrans` is not a second
forgetful map, and `identitySection.strongTrans` is not a second section.  The universe-changing
`toInertia.strongTrans` is the one exception in presentation: its target is explicitly the
left-endpoint pseudofunctor followed by absolute inertia, so the fixed universe in its type records
a genuine codomain boundary rather than an extra user parameter.  This is why the long projection
expression remains in the strong-transformation type, while ordinary component statements infer
the ambient instances and do not expose a new explicit instance argument.

The folder-level rationale is recorded in `StrongTrans/ARCHITECTURE.md` and
`Relative/StrongTrans/ARCHITECTURE.md`; those documents are the review entry points when a new
packaged transformation is proposed.

## Review rule

For each proposed statement, first ask whether it is a projection or specification of an existing
owner.  If so, add the smallest computation/bridge lemma.  If it introduces a new Type-valued map,
keep that map at the neutral layer and expose its Prop-valued laws separately.  Only a statement that
genuinely uses cartesian or stack hypotheses should be introduced in a typed or chapter-facing leaf.
