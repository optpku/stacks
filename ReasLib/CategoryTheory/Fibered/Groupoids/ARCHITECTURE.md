# Categories fibred in groupoids architecture

This directory is the bundled specialization of the intrinsic predicate
`Functor.IsFibered.InGroupoids`.  Results that only inspect a projection or its fibers belong to
the intrinsic layer; results that need objects and morphisms in a fixed owner bicategory belong
under `FiberedCategoryOver.Groupoids`.

## Predicate and bundled owner

The intrinsic predicate records fibredness together with groupoid fibers and is universe-flexible.
The bundled full subbicategory supplies a stable object type, morphisms, `2`-cells, pullbacks, and
two-fibre products.  A theorem should quantify over the predicate when no bicategorical packaging
is used, then provide a thin bundled specialization when that materially improves downstream use.
This avoids making equal total-category universes an accidental hypothesis of a fiberwise fact.

## Strictification has three views

`Functor.IsFibered.InGroupoids.Strictification.existsPresheafModel` is the source-faithful,
heterogeneous statement: it returns an explicit strict `Grpd`-valued presheaf and an equivalence
over the base.  The bundled theorem of the same leaf accepts an existing owner object without
rebuilding its projection.

`existsSplitModel` is the invariant same-owner interface.  It is preferable for later
bicategorical constructions because it returns a target in the same owner plus an actual
equivalence and the split-in-groupoids property.  Its saturated universe assumption is genuine:
it closes the owner under the base objects and arrows needed by the strict presentation.

`Pseudofunctor.CoGrothendieck.realizationEssSurj` packages the same mathematics as a property of
the realization pseudofunctor.  It is not a fourth construction and introduces no new choice;
it is the form consumed by general biequivalence infrastructure.  The `02ZA` tags connect these
complementary owner views to the source remark.

## Import rule

The root `Fibered/Groupoids` file is a compatibility aggregate.  New code should import the leaf
that owns its datum or property, especially `Strictification`, `Hom`, `Pullback`, `Diagonal`, or
`LocalEquivalence`, so unrelated bicategorical machinery does not become a hidden dependency.

## Diagonal layers

`Diagonal/Construction` owns the universal lift `Hom.diagonal` and the comparison, first-leg, and
second-leg isomorphisms.  `Diagonal/Computations` contains only their vertex-component equations.
`Diagonal/Equivalence` owns the fibrewise criterion and the 04Z7 full-faithfulness criterion.
The unsuffixed `Groupoids.Diagonal` path is an import-only aggregate; it introduces no second
diagonal or compatibility alias.  A consumer that needs only the canonical map can therefore avoid
the categorical-pullback and fibrewise-equivalence imports carried by the criterion leaf.
