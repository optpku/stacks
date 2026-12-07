# Pseudopullback architecture

The bicategory pseudopullback subtree has a neutral universal-property layer and a separate
stack/fibration specialization.  The dependency direction is:

```text
PseudoPullbackCone + bilimit universal property
  -> projection equivalence and comparison data
  -> Fibered/Stack pseudopullback criteria
  -> Chap08 source recalls
```

## Readable morphism layers

The readable `PseudoPullbackCone` morphism surface follows the generic varying-apex
`PseudoCone` owner rather than defining a second square-map structure. Its focused import graph is:

```text
Hom/Basic -> Hom/Construction -> Hom/Computations
    |
    +----> Hom/Functoriality -> Hom/Bilimit
```

`Hom/Basic` owns the induced bicategory and the semantic projections
`map`, `fac`, `fstFac`, `sndFac`, `baseFac`, `fstIso`, `sndIso`, `baseIso`, and `map₂`.
Here `baseFac` is exactly the central `WalkingCospan.one` component of the generic comparison;
`baseIso` merely packages that cell in the locally groupoidal case. `Hom/Construction` adds only
`homMk` and `hom₂Mk`, while `Hom/Computations` supplies their reduction, reconstruction,
compatibility, and extensionality laws. `Hom/Functoriality` owns the normalization
`toPseudoConePseudofunctor`, its object/map/`2`-cell and identity/composition readouts, and the
biequivalence instance. `Hom/Bilimit` is the sole readable owner of
`isBiterminal_iff_isBilimit`, matching the Stacks `003Q` formulation in a locally groupoidal
bicategory.

The unsuffixed `PseudoPullback.Hom` path is an aggregate only. A downstream map construction
normally imports `Hom.Construction` or `Hom.Computations`; a consumer needing only cone-map
projections imports `Hom.Basic`, and biterminality arguments import `Hom.Bilimit`. The generic
`PseudoCone.{map,fac,homMk,facApp,map₂,hom₂Mk}` surface now lives in the neutral
`Limits/PseudoCone/Hom` leaf. The readable layer imports that owner directly; the historical
`Bilimit/PseudoCone` path is a pure aggregate and carries no declarations.

## Walking-cospan cone layers

The readable four-field PseudoPullbackCone data and its walking-cospan normalization follow the
same Stacks 003O/003Q boundary:

PseudoPullback/Cone
    -> PseudoPullback/PseudoCone/Construction
    -> PseudoPullback/PseudoCone/Computations
    -> PseudoPullback/PseudoCone/Bilimit

Cone owns only the explicit apex, two projections, and invertible comparison cell. Construction
owns the concrete toPseudoCone and ofPseudoCone maps plus private walking-cospan coherence.
Computations owns their vertex, generator, and round-trip readouts. Bilimit owns the
presentation-level PseudoPullbackCone.IsBilimit abbreviation and the ofPseudoCone universal
property bridge; the neutral Yoneda predicate remains PseudoCone.IsBilimit in
Limits/Bilimit/Basic. The historical PseudoPullback/PseudoCone.lean path imports these leaves only
and declares no compatibility aliases. Consumers that need only square data or normalization now
import the corresponding leaf instead of loading finality and all computation readouts.

## Universal-map comparison cells

The three walking-cospan vertices have symmetric downstream readouts. For a chosen universal map,
`lift.{fstIso,sndIso,baseIso}` expose the two projection comparisons and their common-target
comparison, while `lift.hom.{fstFac,sndFac,baseFac}` identifies the readable cone morphism with
those cells. For a changed cospan, `mapCospan.{fstIso,sndIso,baseIso}` gives the same three cells;
`mapCospan.map₂.base` computes the central component of a cospan modification, and the identity and
composition comparison isomorphisms have matching `.hom_base`/`.inv_base` formulas.

All these declarations project one existing generic `PseudoCone` comparison. They introduce no
choice and no parallel coherence datum. This complete three-vertex API is what lets 02XA-style
cospan transport and 0H1A-style pasted rectangles rewrite without unfolding walking-cospan
components or private assembly terms.

## Projection equivalences

`Bicategory.PseudoPullbackCone.sndEquivalence` and `fstEquivalence` are the generic owners.  They
use `Bicategory.Equivalence.OnHom` on one cospan leg and the bilimit apex equivalence to transport
that data to the opposite projection.  The standard cones, their bilimit instances, and `.inv`
readouts are tagged together because downstream calculations commonly need the inverse map rather
than the proposition that an equivalence exists.  The focused
`ProjectionEquivalence/Computations` leaf adds atomic
`ofLeftEquivalence.iso.{hom,inv}` and `ofRightEquivalence.iso.{hom,inv}` rules, so a downstream
2-cell calculation does not need to unfold a composite `Iso` or repeat `Iso.trans`/`Iso.symm`
reductions.

This layer is deliberately independent of sites, stacks, and chosen cleavages.  A theorem whose
statement only mentions a bicategory, a cospan, and a bilimit belongs here even if its first use is
in a stack chapter.  `Fibered/Stack/PseudoPullback/Equivalence` then supplies the fixed stack
predicate and fully-faithful/local-essential-surjectivity bridges.

## Data versus properties

The bilimit cone owns its apex and projections; `IsBilimit` and `Equivalence.OnHom` are proposition
interfaces.  The generic construction changes only the forward morphism along a named projection
isomorphism, so it does not introduce a second inverse choice.  Consumers should use the named
`.inv` readouts instead of unfolding the local assembly terms.

## API and naming rule

The role namespace `PseudoPullbackCone` is shorter and more informative than a flat name containing
the bicategory, cone, projection, and equivalence words repeatedly.  Projection direction is a
lowercase leaf (`fstEquivalence`/`sndEquivalence`) and computations sit below that owner.  No
consumer should need a local `letI` for a canonical bilimit instance; if a proof needs one, check
that the cone's `IsBilimit` field is exposed at the owner boundary first.

## Left-leg diagonal closure

[Stacks Lemma 4.31.14 (04YR)](https://stacks.math.columbia.edu/tag/04YR) is a theorem about any
`(2, 1)`-category with `2`-fibre products, not specifically about `Cat`.  The neutral owner should
therefore live under `PseudoPullback.LeftLegDiagonal`.  For a bilimit cone `P` and chosen bilimit
cones on `P.snd, P.snd` and `f, f`, the focused leaves expose:

1. the cospan transformation with endpoint maps `P.fst`, base map the opposite leg, and both
   comparison cells induced by `P.iso`;
2. the induced apex map through `PseudoPullbackCone.mapCospan`;
3. both relative diagonal lifts and the canonical `2`-isomorphism comparing their composites;
4. the resulting readable square and its `IsBilimit` instance.

`LeftLegDiagonal/Construction` owns the explicit cospan transformation, `mapCospan` map, relative
diagonal lifts, and their projection isomorphisms.  `Presentation` owns the common cone, both
vertexwise strong-trans presentations, the two lift-uniqueness comparisons, and the final square;
`Computations` exposes the component and inverse readouts, while `Bilimit` owns the represented
stability theorem.  The primary `square.isBilimit` conclusion is deliberately stronger than the
Stacks presentation and works in an arbitrary bicategory; under
`[IsLocallyGroupoid B]`, `square.isBiterminal_of_isBilimit` recovers the source-facing `(2,1)` form.

The current `CategoricalPullback.CatCommSqOver.LeftLegDiagonal` is an explicit `Cat`
specialization with independent universes.  It remains a useful concrete facade, but is not the
generic owner and does not duplicate the neutral universal-property data.  All non-`Prop` maps in
the neutral construction are supplied by `P`, `Q`, `R`, bicategory coherence, and the existing
`PseudoPullbackCone.lift`/`lift.uniqueIso` owners; deferred `sorry` fields are only naturality or
bilimit proofs.

## Changed-cospan cone morphisms

Changing a cospan is an action on the already-defined readable cone data. It must not introduce a
second square-morphism carrier: the apex `1`-cell and `2`-cell come from the neutral
`PseudoPullbackCone.map`/`map₂` owners, while the comparison is conjugated through the explicit
`changeCospan.presentation` isomorphism. The focused dependency graph is:

```text
ChangeCospan.Presentation + PseudoPullback.Hom.Construction
  -> ChangeCospan/Hom/Construction -> Hom/Computations
  -> Functoriality/{Identity,Composition} -> Pseudofunctor
```

`ChangeCospan/Presentation/Construction` owns the concrete readable/generic cone comparison and
the induced `changeCospan.presentation.modification.iso`; `Presentation/Computations` exposes only their vertex and
component formulas. `Hom/Construction` then owns the concrete `changeCospan.fac`, `map`, and `map₂`
data, including the private component/naturality assembly needed by the constructors. It imports
`PseudoPullback.Hom.Construction` directly for `homMk` and `hom₂Mk`; no accidental dependence on the
readable projection equations is required. `Hom/Computations` contains only the six proposition-
valued component/apex readouts. The old `ChangeCospan/Hom.lean` and `Presentation.lean` paths are
pure aggregates, so a downstream functoriality or pseudofunctor construction can import the data
owner without paying for all readouts. This follows the Stacks 003O distinction between compatible
`1`-/`2`-cell data and the separate finality layer in 003Q; 04YR-style diagonal/base-change
statements therefore consume the action and presentation APIs without inheriting a
universal-property witness.

The modification action has a separate three-layer chain:

```text
Modification/Construction -> Modification/Functoriality -> Modification/Computations
```

`Modification/Construction` owns the concrete readable `changeCospan.modification.map` component
(identity apex and the conjugated comparison cell). `Modification/Functoriality` owns its identity and reversed
vertical-composition laws, while `Modification/Computations` owns the component/apex readouts.
Those laws are intentionally not pulled into a constructor-only import. The resulting direction is
the colax/contravariant direction forced by the cospan modification, rather than an accidental
covariant action.

Finally, `TransformationFunctor/{Construction,Computations}` packages the modification action as
`changeCospan.transformation.functor` between the two transformation hom-categories, with the
invertible comparison at `.iso`; its construction leaf depends only on the
modification functoriality owner, and its computation leaf contains the object/map and natural-
isomorphism readouts. The readable pseudofunctor itself is split as
`Pseudofunctor/{Basic,Computations}`. The contravariant action on cospan modifications is further
isolated under `Pseudofunctor/Modification/{Construction,Computations}`. Their subleaves are
`Construction/{Component,StrongTrans}` and `Computations/{Action,StrongTrans}`: the component leaf
owns the concrete readable action and naturality isomorphism, the strong-trans leaf only assembles
coherence, and the two computation leaves expose the corresponding readouts. This prevents a
client that only needs the ordinary changed-cospan pseudofunctor from importing
modification-action coherence.

## Universal map functoriality and transport

`MapCospan/Basic` is the single owner of the induced apex `1`-cell from a cospan transformation;
`Uniqueness` owns the comparison with the selected bilimit lift and its uniqueness isomorphism,
while `Projections` exposes the left, right, and central walking-cospan components. The optional
`MapCospan/Functoriality` leaf packages the action on cospan transformations and modifications as a
hom-category functor. Its `Computations` leaf records the comparison specification and projection
formulas, and the nested `Functoriality/{Identity,Composition}` leaves contain only the corresponding
coherence comparisons. Thus a statement needing only the universal map does not import the
functoriality or coherence layer.

The generic pseudofunctor transport of readable cones follows the same boundary:
`Transport/PseudoPullbackCone/Pseudofunctor/Basic` owns the data and coherence assembly, while
`Computations/{Object,Map,Coherence}` exposes respectively object fields, `1`-/`2`-cell actions,
and identity/composition comparison cells. These leaves transport all three walking-cospan
vertices, including the central `baseFac`; downstream code can therefore use the neutral
`PseudoCone` action without unfolding private presentation isomorphisms.

At the shape-independent `PseudoCone` level, `Postcompose/Functoriality/Composition` additionally
exposes `mapDiagram.map₂.whiskerLeft` and `mapDiagram.map₂.whiskerRight`. These are the two
pseudofunctor-style `2`-cell compatibility formulas for the universal-map composition comparison;
they are the neutral source for horizontal modification pasting and are not duplicated in
`MapCospan`.

## Induced and symmetric presentations

`FullSubbicategory/{Basic,Bilimit}` separates the deterministic lift of an ambient cone from the
transferred bilimit property. `LocallyInduced/{Basic,Computations,Bilimit}` then separates the
forgetful cone pseudofunctor, its object/action/coherence readouts, and the criterion that a
bilimit remains a bilimit after restricting the hom categories. `LocallyInduced/Lift` is the
choice-free bridge for lifting an ambient cone into the induced bicategory, while
`LocallyInduced/Computations/Lift` owns its compact forgetful round-trip rewrite. The historical
`Induced.lean` and `LocallyInduced.lean` paths are aggregates only; the locally induced criterion
is intentionally not hidden in the lift-data leaf.

`Symmetry/{Basic,Bilimit}` owns readable leg exchange and preservation of bilimits; the locally
groupoidal bridge is isolated in `Symmetry/Biterminal`. The pith restriction is similarly split
into `Pith/Basic`, `Pith/Bilimit`, and the data-level `Pith/Symmetry` computation, with the
biterminal characterization isolated in `Pith/Biterminal`. `ProjectionEquivalence/{Left,Right}`
keeps the two directional projection equivalences separate; the right-hand presentation is
derived through the generic swap, so it does not introduce a second concrete comparison owner,
while `fstEquivalence.homIso` mirrors the left-direction projection alignment.

These layers mirror the Stacks distinction between compatible square data and finality: see
[003O](https://stacks.math.columbia.edu/tag/003O),
[003Q](https://stacks.math.columbia.edu/tag/003Q),
[02XA](https://stacks.math.columbia.edu/tag/02XA), and
[04YR](https://stacks.math.columbia.edu/tag/04YR).

## Hom-property closure

`Bicategory.HomProperty.IsClosedUnderIsomorphisms` bundles the pair-indexed
`ObjectProperty.IsClosedUnderIsomorphisms` instances. Its `prop_of_iso`, `prop_iff_of_iso`,
`prop_of_isIso`, and `prop_iff_of_isIso` lemmas form the complete transport surface, matching
mathlib's object-property API. Concrete locally induced owners (fibred categories over a base,
relative representability, and tight pseudo-comma morphisms) register one bundled instance; users
therefore write a single `[Q.IsClosedUnderIsomorphisms]` assumption instead of rebuilding a
per-endpoint family in every downstream declaration.
