# Fibred shared library architecture

This directory is the reusable owner for constructions whose data is a category over a base,
or a functor preserving the relevant cartesian structure.  It is organized by mathematical
responsibility, not by the section number in the Stacks Project.  The intended dependency
direction is

```text
Mathlib -> ReasLib/CategoryTheory -> stacks_project/Chap08
```

No file below this directory imports a chapter file.  A chapter entry is a source-facing recall
or a small bridge; it is not a second owner of a definition, a choice, or a computation theorem.

## Why the layers are ordered this way

### Neutral data first

`BasedCategory`, `BasedFunctor`, `CartesianBasedFunctor`, and the neutral `Inertia` and
`PseudoPullback` namespaces do not require a fixed universe presentation or a selected cleavage.
They are the best owners for statements that will recur in algebraic geometry, higher category
theory, or a different universe context.  `FiberedCategoryOver` and its `Groupoids`, `Setoids`,
and `Sets` subcategories are specializations and bridges, not competing definitions.

This ordering prevents a textbook statement about one fixed fibration from becoming the global
API.  It also makes the generalization visible: if a theorem only uses a cartesian based functor,
the owner should not quantify over a stronger `FiberedCategoryOver` instance merely because the
chapter notation did.

### Properties are separate from witnesses

Predicates such as `BasedFunctor.PreservesStronglyCartesian`,
`CartesianBasedFunctor.Homwise.IsLocalEquivalence`, `IsStack.OnSite`, and
`Presheaf.IsSheafification` are proposition-level interfaces.  Concrete functors, comparisons,
quasi-inverses, and sections remain separate data owners.  This lets a consumer use one property
without constructing an unrelated package, and avoids encoding a proof-only condition as dummy
data.

### Choices are explicit at the noncanonical boundary

Cleavages, inverse images, localization lifts, and Hom quasi-inverses are not canonical in the
generality used here.  Choice structures therefore expose the selected data and their `_spec`,
comparison, and computation API.  A proposition-valued existence theorem is not silently turned
into a public `Classical.choice` definition.  Conversely, canonical typeclass facts are exported
as instances so downstream files do not rebuild them with `letI`.

### Leaves follow proof use

Construction, computation, naturality, and coherence are split into focused leaves.  An aggregate
module is only an import convenience.  The split is intentional: a downstream proof usually needs
an object/map formula but not a full pseudofunctor equivalence, and importing the latter should not
be required to access the former.

## Review test for a chapter statement

Use this order when reviewing a new or migrated entry:

1. **Meaning:** all source objects, directions, quantifiers, and side conditions are present.
2. **Reuse:** use an existing Mathlib/ReasLib owner when its assumptions and conclusion match;
   keep a source-faithful bridge when they do not.
3. **Level:** move a statement down to the neutral owner if it does not use the specialization;
   move it up only when the stronger structure is mathematically essential.
4. **Granularity:** expose data, object/map/cell formulas, and naturality separately so later
   proofs can reuse the smallest fact.
5. **Ergonomics:** namespace names should describe one role, ordinary arguments should infer, and
   local instance reconstruction should be a signal to improve the owner rather than a consumer
   requirement.

A statement that merely compiles but fails one of these tests is not considered integrated.  In
particular, a wrapper that repeats a chapter label without adding a reusable mathematical fact is
not an acceptable owner.

## Focused design notes

- [Stack layer](Stack/ARCHITECTURE.md) explains predicates, stackification, and source-facing
  specializations.
- [Based-category boundary](BasedCategory/ARCHITECTURE.md) explains the neutral wrapper and its
  canonical projection instances.
- [Cleavage and reindexing](Cleavage/ARCHITECTURE.md) explains explicit lift choices and the few
  intentionally proof-local instance pins.
- [Categorical pullback](CategoricalPullback/ARCHITECTURE.md) explains why the explicit induced
  cleavage is retained beneath the canonical fibredness instance.
- [Fibred pullback](Pullback/ARCHITECTURE.md) separates the topology-free object, its action, and
  later stack-preservation specializations.
- [Full subcategories](FullSubcategory/ARCHITECTURE.md) separates choice-free closure predicates
  from noncanonical small-model existence.
- [Categories fibred in groupoids](Groupoids/ARCHITECTURE.md) separates the intrinsic predicate,
  bundled bicategory, and the three strictification interfaces.
- [Cartesian descent-data actions](CartesianBasedFunctor/DescentData/ARCHITECTURE.md) explains
  the explicit/chosen layers and why cover specialization does not belong under `Stack`.
- [Inherited topology](InheritedTopology/ARCHITECTURE.md) records the distinction between an
  arbitrary precoverage and a Grothendieck-topology specialization.
- [Pushforward](Pushforward/ARCHITECTURE.md) records localization and explicit choice boundaries.
- [Inverse image](Stack/InverseImage/ARCHITECTURE.md) records the objectwise and pseudofunctorial
  choice layers.
- [Isomorphism two-fibre product](YonedaEvaluation/TwoFibreProduct/ARCHITECTURE.md) records the
  canonical source and its computational model.
- [Inertia](Inertia/ARCHITECTURE.md) records the neutral-to-stable refinement chain.
- [Representable stacks](Representable/ARCHITECTURE.md) records the explicit proof boundary for
  slice-represented stacks.
- [Gerbes](Gerbe/ARCHITECTURE.md) records the choice-independent fiber-class owner and its
  coverwise bridge API.
- [Descent families](../Sites/Family/ARCHITECTURE.md) records the site-generic family owner.
