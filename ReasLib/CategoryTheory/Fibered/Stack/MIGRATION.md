# Chap08 shared-library boundary

## Status

Chap08 has been migrated to ReasLib.  Each source-facing file directly imports the narrow
ReasLib leaf that owns its mathematics and then attaches the Stacks label to `#check` entries.
The chapter files do not own parallel definitions or proof infrastructure.

The dependency direction is one way:

```text
Mathlib -> ReasLib -> stacks_project/Chap08
```

No ReasLib leaf may import a chapter file.  A chapter entry should import a leaf, not rely on a
large umbrella module or recreate an instance locally.

## Why this boundary

The migration is not only a file move.  The shared layer is arranged so that the mathematical
owner is reusable independently of Chap08, while the chapter keeps the source wording visible as
tagged recall statements.  In particular, neutral based/fibred data comes before fixed-universe
and groupoid/setoid specializations; properties are separated from noncanonical witnesses; and
construction, computation, naturality, and coherence are independently importable.  These choices
make a statement's reuse quality reviewable: a compiling wrapper is still rejected when it hides
source assumptions, duplicates an owner, or forces downstream `letI`/choice reconstruction.

Detailed rationale is kept beside the owners:

- [Fibred architecture](../ARCHITECTURE.md)
- [Stack predicates and stackification](ARCHITECTURE.md)
- [Inverse-image choices](InverseImage/ARCHITECTURE.md)
- [Inherited topology](../InheritedTopology/ARCHITECTURE.md)
- [Pushforward localization](../Pushforward/ARCHITECTURE.md)
- [Isomorphism two-fibre product](../YonedaEvaluation/TwoFibreProduct/ARCHITECTURE.md)
- [Inertia refinement](../Inertia/ARCHITECTURE.md)
- [Descent families](../../Sites/Family/ARCHITECTURE.md)

## Owner layers

The reusable API is divided by mathematical responsibility:

| Mathematics | ReasLib owner family |
|---|---|
| descent data and pullback | `CategoryTheory/Sites/Descent/Family` |
| stack and prestack predicates | `CategoryTheory/Fibered/Stack` |
| bundled stacks over a site | `CategoryTheory/Fibered/Stack/Over` |
| stacks in groupoids, setoids, and sets | `Stack/InGroupoidsOver`, `Stack/InSetoidsOver`, `Stack/InSetsOver` |
| fibrewise isomorphism classes and associated stacks | `Fibered/Setoids/AssociatedSets`, `Stack/InSetoids/FiberIsoClassPresheaf` |
| stackification | `Stack/Stackification` |
| inherited topology | `Fibered/InheritedTopology` and `Stack/InheritedTopology` |
| gerbes and bands | `Fibered/Gerbe` |
| two-fibre-product actions | `Fibered/BasedCategory/Cospan`, `Fibered/PseudoPullback`, and the property-selected `Fibered/TwoFibreProduct` leaves |
| pullback, pushforward, and inverse image | `Fibered/Pullback`, `Fibered/Pushforward`, `Fibered/Pushforward/Hom`, and `Stack/InverseImage` (with choice owner in `Stack/InverseImage/Existence`) |
| representable and slice stacks | `Fibered/Representable` and `Stack/Slice` |

Import the most specific leaf containing the declaration.  Umbrella files are convenience
imports, not declaration owners.

## Canonical public vocabulary

The stable owners used by chapter consumers are:

```text
IsPrestack.OnSite
IsStack.OnSite
IsStack.InGroupoids
IsStack.InSetoids
IsStack.InSets
StackOver
StackOver.Groupoids
StackOver.Setoids
StackOver.Sets
FiberedCategoryOver
CartesianBasedFunctor
BasedCospanTransform
```

Literal textbook presentations are companion APIs, not competing roots.  In particular:

- `CategoryOfElements.isSheaf_iff_stackInSets` is the source-facing criterion.
- `StackOver.Sets.sheafEquivalence` is the functorial sheaf/stack equivalence.
- `Equivalence.restrictFullSubbicategory` is the generic object-property restriction bridge.
- `StackOver.Sets.Restrict.equivalence` compares the direct and nested presentations of stacks
  in sets.
- `StackOver.Setoids.associatedSets` and `StackOver.Setoids.toAssociatedSets.naturalityIso` are
  the bundled associated-stack owners; their neutral fibrewise-component and naturality APIs
  remain in `FiberedCategoryOver.Setoids`.
- `StackOver.InverseImage.canonical` is the named choice boundary for consumers that need an
  actual inverse-image object; `canonical_spec` exposes its defining stackification property.
  `StackOver.InverseImage.ComparisonChoice` is the corresponding owner for comparisons of two
  presentations, with `comparisonIso_spec` and `comparisonIso_unique` exposing choice-independence
  without unfolding `Classical.choice`.
- `BasedCospanTransform.Bicategorical.mapIdIso` and `.mapCompIso` are the neutral coherence
  bridges used by both full-subbicategory and locally-induced two-fibre-product actions.
- `FiberedCategoryOver.Pushforward.CartesianHom.functor` owns the universe-polymorphic
  pushforward-pullback Hom action; `Pushforward.homFunctor` is its stable-universe bicategorical
  specialization.

## Adding or changing a chapter entry

1. Put reusable data, predicates, and atomic lemmas in the narrow ReasLib owner.
2. Give key ReasLib declarations their Stacks tag, computation API, and an axiom audit for
   non-`Prop` data.
3. Keep the Chap08 file as a direct import plus labeled `#check` declarations.
4. Do not add compatibility aliases unless they express a genuinely different mathematical
   presentation.
5. Do not rebuild inferable instances with `letI`; add a canonical shared instance or an
   explicit-proof constructor such as `ofProjectionWith` when the certificate is noncanonical.
6. Put generic based-functor, cospan, and object-property data below their neutral owners before
   adding a full-subbicategory, locally-induced, or stack specialization.
7. Check the affected leaf and chapter file independently with `lake env lean`; do not use the
   chapter as the implementation owner.
