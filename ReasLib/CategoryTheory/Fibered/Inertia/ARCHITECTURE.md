# Inertia architecture

Inertia is organized as a refinement chain rather than a collection of chapter-specific copies:

```text
BasedCategory.Inertia
  -> CartesianBasedFunctor.Inertia
  -> FiberedCategoryOver.Inertia
  -> Groupoids / Setoids / Sets and stable stack consumers
```

The detailed owner decisions are kept next to the corresponding directories:
[`Functoriality/ARCHITECTURE.md`](Functoriality/ARCHITECTURE.md),
[`DiagonalComparison/ARCHITECTURE.md`](DiagonalComparison/ARCHITECTURE.md), and
[`Square/ARCHITECTURE.md`](Square/ARCHITECTURE.md).  The top-level file records the cross-directory
rules; a leaf document records why its own split and import boundary exist.

`ReasLib.CategoryTheory.Fibered.Inertia` is the comprehensive aggregate for this subtree. It owns
no declarations: focused consumers should still import `Based`, `ToInertia`, `Functoriality`,
`DiagonalComparison`, `Square`, or a property-selected root directly. The aggregate exists so a
consumer that genuinely needs the whole inertia stack does not have to reconstruct an incomplete
list of roots.

## Neutral owner first

The generic `CategoryTheory.RelativeInertia` construction in
`ReasLib/CategoryTheory/Inertia/Relative.lean` is the first owner.  It already owns the kernel
condition, forgetting functor, neutral section, and the faithful-equivalence instance.  The based
pseudo-comma construction owns objects, maps, natural transformations, and identity/
composition comparisons.  It only remembers the base and the chosen vertical automorphism, so it
can be reused for any category over `C`.  Cartesian and fixed-fibration leaves add preservation
properties and endpoint projections; they do not redefine the pseudo-comma object.

Consequently, a new statement about an unbased relative inertia should be added to the generic
`Inertia` module first.  A statement that mentions only a based square belongs in `Based`; only a
statement using cartesian, groupoid, setoid, or stack hypotheses belongs in the corresponding typed
leaf.  This three-step test is the main guard against copying a textbook formula into several
namespaces.

The fibredness API follows the same direction.  `RelativeInertia.Projection.Fibered.ofCartesian`
and `.self` are neutral proposition-valued readouts; `BasedCategory.Inertia.Projection.Fibered`
and `FiberedCategoryOver.RelativeInertia.Projection.Fibered` are specializations/instances for
the two bundled presentations.  The neutral theorems are deliberately not global instances: the
cartesian functor is not recoverable cheaply from an arbitrary projection metavariable, so putting
them in typeclass search would create loops and obscure the owner.  Callers that already have the
functor can use the theorem directly, while bundled object construction gets the dedicated
specialization instance.

The `Groupoids`, `Setoids`, and `Sets` layers are property-selected full-subcategory bridges.
For example, the setoid closure and the criterion
`RelativeInertia.forget.isEquivalence_iff_inSetoids` are consequences of the neutral projection and
faithfulness owners.  They are not alternate definitions of inertia.

The source tags on the neutral fields (`Inertia.obj`, `Inertia.aut`, `Inertia.Hom.hom`,
`Inertia.Hom.naturality`, and `RelativeInertia.mapAut_eq_one`) are metadata on one canonical owner.
They make the semantic carrier and its kernel/intertwining equations discoverable from a chapter
recall without introducing source-shaped aliases in typed inertia folders.

The same metadata now covers the neutral category instance, `homMk`/`isoMk` constructors, and the
underlying-arrow projections.  These are the actual entry points used by downstream consumers;
tagging only the carrier would leave the formal source-to-library audit incomplete.  The tags are
attributes on the existing declarations, not aliases or additional wrapper objects.

## Cross-source meaning

The [Wikipedia inertia-stack entry](https://en.wikipedia.org/wiki/Inertia_stack) describes
inertia as parametrizing an object together with an automorphism and the transitions between such
pairs.  The nLab free-loop/inertia viewpoint gives the same groupoid in the groupoid-valued case.
`CategoryTheory.Inertia` therefore owns exactly `(X, α : Aut X)`, and its morphisms own the
intertwining equation `α.hom ≫ f = f ≫ β.hom`.  This equation is the formal version of conjugacy
for invertible arrows; the paired `hom.naturality` and `hom.invNaturality` readouts keep both
orientations usable downstream.

`RelativeInertia F` adds only the kernel condition `F.mapAut X.obj X.aut = 1`.  Diagonal
self-intersection and free-loop descriptions are comparison theorems built over this owner, not
competing carrier definitions.  This choice keeps ordinary category, fibred category, and stack
consumers on one neutral object while allowing the geometric models to be imported only when
needed.

## Why the leaves are split

Construction, map computations, `2`-cell computations, comparison isomorphisms, and strong
transformations have different import costs.  Keeping them in focused leaves makes a common
consumer import only the formula it needs and avoids making a simple fibre calculation depend on
the whole pseudofunctor package.

The 04Z6 bilimit owner is universe-polymorphic inside one homogeneous based-category bicategory:
`BasedCategory.RelativeInertia.Square.cone.isBilimit`. Its cone projections have direct
`pt`/`fst`/`snd`/`iso` computations, but the statement does not claim a bridge with independently
sized source and target. Generic pseudo-pullback cones and the heterogeneous based comparison data remain
available below that boundary; a future resize theorem must transport the actual cone and
universal property rather than hide the mismatch behind an alias.

`Cartesian/Stable` is a universe-stabilized endpoint for applications that need a single total
universe.  Its `cartesianForget` owner remains in `Cartesian/Forget`; stable computation files
re-export that owner rather than silently creating a second forgetful functor.  This import
direction is an intentional consumer boundary.

## Instance and generalization rule

Canonical `Faithful`, `InGroupoids`, and `InSetoids` facts are instances at their neutral owner.
Temporary local instances are acceptable only when they pin a genuinely noncanonical choice or
definitional equality.  If a downstream file repeatedly rebuilds a canonical inertia instance,
the missing bridge belongs here.

The faithful relative-inertia equivalence is exposed as the reusable instance
`BasedCategory.RelativeInertia.forget.isEquivalenceOfFaithful` (tag `04ZM`).  It lives beside the
neutral identity-section construction, rather than in a stack-specific file: faithfulness is a
property of the based functor and does not require a site, a stack, or a fixed total-category
universe.  Stack-facing statements therefore consume this instance through typeclass search
instead of rebuilding an inverse section locally.

## 2026-08-06: closure and square boundaries

- Projection fibredness is now split into `Projection/Fiberedness/{Relative,Based,FiberedCategory}`.
  The neutral theorem, based absolute instances, and `FiberedCategoryOver` specialization therefore
  have independent owners; `Projection/Fiberedness.lean` remains an aggregate.  Bundled object
  construction imports only the `FiberedCategory` leaf, so object clients do not pay for unrelated
  based or aggregate checks.
- Groupoid-, setoid-, and set-fibred closure now have focused `Closure/{Projection,Object}` leaves;
  setoid equivalence criteria live in `Closure/Equivalence`.  The projection leaves own the
  faithful/groupoid/setoid closure facts, while object leaves own only the proposition-valued
  full-subbicategory witness.  This keeps the neutral `Faithful` and `IsFibered` statements
  general and prevents typed wrappers from becoming competing data owners.
- The relative-inertia square routes now separate `Routes/ObjectComputations` and
  `Routes/MorphismComputations`.  `Square.Comparison` exposes both `comparisonIso.naturality` and
  `comparisonIso.invNaturality`, together with the reusable
  `comparisonIso.app.{hom,inv}.isHomLift` witnesses; these are semantic equations, not
  implementation aliases.  The bilimit aggregate explicitly exports the comparison layer so a
  consumer entering through `Square.Bilimit` sees the complete cone API.
- Focused imports were checked after the split: all new leaves and aggregates, the square consumer,
  the Chap04 discovery entry, and the full Chap04 aggregate pass `lake lean`. Remaining output
  is limited to the expected statement-stage `sorry` warnings; no `axiom` or `by sorry` was added.

## 2026-08-06: typed naturality boundaries

- Cartesian, groupoid-fibred, setoid-fibred, and set-fibred relative-to-absolute naturality now
  each have `Naturality/{Construction,Computations}` leaves. The construction leaf owns the single
  typed `naturalityIso`; the computation leaf owns the based projection, both objectwise
  components, both verticality witnesses, and both underlying-arrow readouts. The old
  `Naturality.lean` paths remain thin aggregates, so no public declaration was renamed or
  duplicated.
- The typed computation leaves depend directly on the neutral
  `Functoriality.Naturality.Construction` owner. A consumer that only needs component formulas
  therefore avoids importing unrelated neutral readouts, while all four typed surfaces remain
  symmetric and independently checkable.
- The neutral naturality construction now exports the semantic equations
  `naturalityIso.naturality` and `naturalityIso.invNaturality`, together with the paired
  `naturalityIso.component.{hom,inv}.isHomLift` witnesses. These replace private assembly-only
  access without introducing a second comparison or any wrapper alias.
- Ordinary based-inertia action computations are now split into
  `Functoriality/Computations/Action/{Objects,TwoCell,LocalAction}`. The object/`1`-cell leaf,
  packaged `2`-cell leaf, and local-hom leaf each point directly at the canonical `Inertia` owner;
  the old `Action.lean` path remains an aggregate. No `map_id`/`map_comp` aliases were added.

## 2026-08-06: neutral comparison readouts

- The neutral `RelativeInertia.toInertia` comparison now tags its projection, object,
  automorphism, and arrow computations (`04Z5`). These are direct readouts of the canonical
  pseudo-comma map, so downstream arguments can rewrite at the neutral layer instead of unfolding
  a fixed-fibration wrapper. Identity-section projection bridges are tagged similarly (`04Z3`).

## 2026-08-06: diagonal-comparison inverse API

- The neutral diagonal-comparison Unit and Counit now expose inverse-oriented naturality and
  objectwise inverse `IsHomLift` statements. The base expressions are exactly the existing
  projection owners, so the new statements do not introduce transport choices or typed
  specialization wrappers. Forward and inverse objectwise `Iso` use is now symmetric at the
  neutral layer.
- The pseudo-comma relative-to-absolute comparison now exposes both the forward and inverse
  `toInertiaIso` naturality equations, including objectwise forms. The relative action's
  `map₂.component.naturality` and `map₂.component.isHomLift` are public semantic owners, so
  downstream code can reason about a component without unfolding the packaged `map₂`.
- The relative pseudo-comma action is likewise split into
  `Relative/Action/{Objects,TwoCell,LocalAction}` and matching computation leaves. The old
  `Construction` and `Computations` paths remain aggregates; a consumer can import only the
  square map, the `2`-cell readouts, or the hom-functor formulas. The computation layer includes
  packaged component `IsHomLift` and symmetric `mapIso.hom/inv.app` readouts.
- Relative-diagonal computations now include the canonical `comparisonIso` readout and the strict
  functor equations `relativeDiagonal.fst` and `relativeDiagonal.snd`. The explicit comparison
  inverse also exports the inverse automorphism intertwining law
  `diagonalComparison.inverse.map.invNaturality`; these are direct projections/equations for the
  existing owners, not new wrappers.
- Identity and composition comparisons now expose inverse-component `IsHomLift` witnesses at both
  the neutral based-inertia and pseudo-comma relative-inertia layers. The specialized
  `pseudoComma.toInertiaIso` computation leaf also exposes its forward/inverse packaged components
  as the neutral `naturalityIso.component`, together with direct verticality for both directions.
  These statements close the inverse-facing API without duplicating any comparison datum.
- Neutral and pseudo-comma forgetful/identity-section strong transformations now expose inverse
  component naturality and inverse `IsHomLift` alongside their existing forward laws. This makes
  the two directions equally usable in fiber and modification constructions while retaining one
  canonical section/forgetful owner.

## 2026-08-06: typed verticality boundary

- Verticality of an arbitrary bundled `2`-cell is owned by
  `FiberedCategoryOver.TwoCell.app.isHomLiftId` and its Groupoids/Setoids/Sets counterparts in the
  corresponding `Hom/TwoCell` leaf. This is the reusable property-level API; inertia does not own
  a second proof mechanism.
- Typed relative-to-absolute naturality and typed absolute identity/composition comparisons expose
  paired `hom.app.isHomLift` and `inv.app.isHomLift` bridges at their own component namespaces.
  These statements keep downstream code at the typed endpoint while pointing to the same neutral
  comparison data. No comparison isomorphism, typeclass instance, or alias is duplicated.
- `Projection.Objects` now re-exports `Based.Computations`. This is the intentional public boundary
  for consumers that start from a bundled inertia object and then need the neutral total-category
  formulas for `RelativeInertia.forget` or `Inertia.forget`; the focused construction leaf remains
  available when those computations are not needed.
- Relative square-map computations now use the neutral naming vocabulary uniformly:
  `map.toFunctor`, `map.obj.underlying`, `map.obj.aut`, and `map.hom` in the Cartesian,
  Groupoids, Setoids, and Sets endpoints. The names distinguish the selected inertia object from
  its underlying base object while avoiding typed-only suffixes.
- The direct comparison leaves remain small and independently importable. Their aggregate paths
  export the paired bridges, and the Chap04 discovery file checks the generic and all four typed
  surfaces so import-boundary regressions are visible.
