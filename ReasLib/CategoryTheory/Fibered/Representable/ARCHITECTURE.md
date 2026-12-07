# Representable stack architecture

The slice projection `Over.forget U` is the canonical representable fibred category.  The
site-dependent statement is a property of its represented presheaf, not a new construction of a
category of elements:

```text
Presheaf.IsSeparated/IsSheaf (yoneda.obj U)
  -> IsPrestack/IsStack.OnSite J (Over.forget U)
  -> StackOver.Sets / StackOver
```

## Why the proof is an explicit argument

`representableStack J U hU` stores a `StackOver.Sets`, whose carrier and projection are canonical
data and whose stack field is propositional.  The sheaf proof `hU` is therefore an explicit
construction argument.  Making it a global instance would create competing proof paths and would
make the chosen bundled value depend on ambient typeclass state.  Consumers should use the
`total`, `p`, `toSets`, and `toGroupoids` readouts; they do not need to inspect the proof field.

The ordinary `stack` view is a forgetful companion, not a second representable owner.  The
discrete-fibration instance is attached only to the resulting projection, where it is canonical
and useful to downstream fiber calculations.

## Cross-source meaning and the subcanonical route

The [nLab category-of-elements entry](https://ncatlab.org/nlab/show/category%20of%20elements)
identifies a presheaf with a discrete fibration whose fibre over `U` is its value at `U`; its
[Grothendieck-construction entry](https://ncatlab.org/nlab/show/Grothendieck%2Bconstruction)
specializes a representable presheaf to the slice projection `C / U ⥤ C`.  This is exactly the
carrier split used here: `FiberedCategoryOver.Sets.slice U` owns the category and projection,
while `StackOnSite.iff_isSheaf` adds only the site-dependent descent property.  The
category-of-elements equivalence for an arbitrary sheaf remains in `Stack/CategoryOfElements`, so
the representable leaf does not duplicate either construction.

The independent definition of a
[subcanonical coverage](https://ncatlab.org/nlab/show/subcanonical%2Bcoverage) says that every
representable presheaf is a sheaf.  Mathlib already exposes this implication as
`GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable`; a subcanonical-site consumer can
pass that theorem directly to `representableStack`.  ReasLib deliberately does not add a second
`representableStackOfSubcanonical` wrapper: it would select no new data, weaken visibility of the
actual sheaf premise, and duplicate an existing Mathlib bridge.  A specialized constructor should
be added only if a real downstream consumer needs a different bundled endpoint or computation
rule.

## Import boundary

This leaf depends on the generic stack predicates and the set-valued slice owner.  It does not
depend on Chap08.  A consumer that only needs the criterion should import this file; a consumer
that needs descent equivalences should import the separate `Stack/CategoryOfElements` leaf.
