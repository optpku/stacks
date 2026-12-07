# Cospan Equivalence Architecture

The walking-cospan equivalence API is split by mathematical role.  The root
`Cospan/Equivalence.lean` remains a compatibility aggregate; focused consumers should import the
smallest leaf that owns the data they use.

| Layer | Owner | Role |
| --- | --- | --- |
| Basic | `Equivalence/Basic.lean` | Three vertex equivalences and the component comparison isomorphisms, assembled as generic `PointwiseEquivalence`. |
| Components | `Equivalence/Components.lean` | Vertexwise inverse/unit/counit computations for `pointwiseEquivalence`. |
| Construction | `Equivalence/Construction.lean` | `equivalenceOfComponents`, `pointwiseEquivalenceMk`, and `equivalenceMk`. |
| Computations | `Equivalence/Computations.lean` | Endpoint evaluation, forward/inverse component readouts, and canonical mate comparisons. |

The non-`Prop` input is exactly the three vertex equivalences plus the two generating comparison
cells (or, for an already assembled transformation, the three comparison isomorphisms to its
components).  Inverse naturality is delegated to the neutral generic mate API, so this layer does
not introduce a second inverse-transformation owner.

This matches the Stacks Project presentation of a 2-fibre product/cospan: the data are maps to the
common target together with an invertible comparison, and the universal property is expressed by
the induced transformation and its componentwise equivalence rather than by a bespoke packaged
witness.  See [Tag 003Q](https://stacks.math.columbia.edu/tag/003Q) and [Tag
003O](https://stacks.math.columbia.edu/tag/003O).

The bundled cospan constructor imports `Equivalence/Construction`; bundled coherence imports the
computation layer through its constructor owner.  This keeps constructor-only downstream files
from loading all readout equations while preserving the old root import path.

## Transformation hom architecture

The generator-level strong-transformation API has the focused dependency chain

```text
Cospan.Basic -> Hom.Basic -> Hom.Construction -> Hom.Computations
                                      \            /
                                       \-- aggregate Hom
```

`Cospan.Basic` is the neutral owner of `CospanTransform` and its semantic projections
`left`, `right`, `base`, `leftIso`, and `rightIso`.  `Hom.Basic` adds the canonical `id` and
`comp` operations.  `Hom.Construction` owns the explicit finite walking-cospan assembly
`CospanTransform.mk`; its five non-`Prop` inputs are the complete vertex and generator data.
`Hom.Computations` owns `mk_*`, `id_*`, `comp_*`, and `mk_components`, so a consumer that only
constructs a transformation does not load the full readout theorem family.  The unsuffixed
`Cospan/Hom.lean` path is a pure compatibility aggregate.

This organization mirrors the neutral cospan data and comparison-cell presentation used in the
Stacks Project's 2-fibre-product tags [003O](https://stacks.math.columbia.edu/tag/003O) and
[003Q](https://stacks.math.columbia.edu/tag/003Q): construction data, component computations,
and the universal-property layer are separate interfaces.  Bundled cospan and diagonal
construction consumers import `Hom.Construction`; projection-only consumers can stay at
`Cospan.Basic`.

## Modification architecture

The generator-level modification API has the focused dependency chain

```text
Cospan.Basic -> Modification.Basic -> Modification.Construction -> Modification.Computations
                                             \                           /
                                              \-- aggregate Modification
```

`Modification.Basic` owns the three modification component projections, the two generator
naturality equations (including inverse orientation), `ext`, and the canonical `id`/`comp`
operations.  `Modification.Construction` confines the finite walking-cospan case split to the
explicit `Hom.mk` owner.  `Modification.Computations` owns `mk_*`, identity/composition component
readouts, and `mk_components`; these are proposition-valued interfaces and do not add component
data.  The unsuffixed `Cospan/Modification.lean` path remains a compatibility aggregate.

The hom-category/evaluation layer imports `Modification.Basic`; isomorphism, bundled facade,
mapping, and swap constructors import `Modification.Computations` when they use `mk`, `id`, or
`comp`.  This keeps projection-only consumers from loading finite assembly and readout equations
while preserving the old public names and types.

The modification-isomorphism facade follows the same boundary:

```text
Modification.Category + Modification.Construction
  -> Modification/Iso/Construction -> Modification/Iso/Computations
```

`Modification/Iso/Construction` owns `CospanTransform.Hom.isoMk` from the three component
isomorphisms and the two forward generating squares. `Iso/Computations` exposes the six forward/
inverse component readouts. Inverse naturality and inverse laws remain proof fields of the one
canonical isomorphism; they are not copied into a second constructor. The historical
`Modification/Iso.lean` path is an aggregate only, so a consumer that needs the isomorphism data but
not its endpoint equations can stop at `Iso.Construction`.

## Mapping architecture

The componentwise pseudofunctor action follows the same walking-cospan generator split, now with
the `1`-cell and `2`-cell actions exposed independently:

```text
Hom.Construction -> Map.Basic -> Map.Computations
Modification.{Basic,Construction} -> Map.Modification -> Map.Functoriality
                                      \                         /
                                       \-- aggregate Map
```

`Map.Basic` owns the concrete `CospanTransform.map` construction: the three mapped vertex
`1`-morphisms and the two pasted comparison isomorphisms are explicit.  `Map.Computations` owns
the five component/comparison readouts.  `Map.Modification` is the `2`-cell action owner for
`CospanTransform.Hom.map`, including its three component readouts and identity/vertical-
composition laws; it imports the smallest modification construction leaves needed by the map.
`Map.Functoriality` assembles `map.functor` and `map.iso` from those two actions and exposes their
object/morphism/component readouts.  Identity and composition comparison isomorphisms are split
into `Map/Coherence/Construction` (the explicit `map.idIso`/`map.compIso` data) and
`Map/Coherence/Computations` (their twelve endpoint-cell readouts).  Pseudofunctor
identity/composition functoriality remains in the nested
`Map/Functoriality/{Identity,Composition}` leaves.  Both unsuffixed `Cospan/Map.lean` and
`Map/Coherence.lean` paths are pure compatibility aggregates.

This is the source-facing 1/2-cell mapping pattern of Stacks Tag [003O](https://stacks.math.columbia.edu/tag/003O): a cospan map carries endpoint maps and invertible generator comparisons, and a modification carries one cell at each endpoint subject to the two generating squares.
