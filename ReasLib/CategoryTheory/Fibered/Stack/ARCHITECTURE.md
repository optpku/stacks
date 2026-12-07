# Stack layer architecture

The stack subtree packages local descent properties over a site while keeping the underlying
fibred-category API reusable.  Its public boundary is deliberately layered:

```text
neutral CartesianBasedFunctor properties
  -> IsPrestack/IsStack predicates
  -> StackOver full subbicategories
  -> groupoid/setoid/set specializations
  -> stackification and inverse-image choices
```

## Predicate and witness separation

`IsPrestack.OnSite` and `IsStack.OnSite` express descent properties without choosing a stack
presentation.  `CartesianBasedFunctor.Homwise.IsLocalEquivalence` and
`LocallyEssentiallySurjective` are independent property owners; their conjunction is what
`IsLocalEquivalence` means.  This is preferable to a single large source-shaped record because a
consumer may need only full faithfulness, only local essential surjectivity, or a criterion in a
different fibre category.

The natural-language baseline agrees with this split: Wikipedia's [stack](https://en.wikipedia.org/wiki/Stack_%28mathematics%29)
and [prestack](https://en.wikipedia.org/wiki/Prestack) descriptions separate the Hom-sheaf
condition from effective descent.  ReasLib therefore lets Mathlib's pseudofunctor predicates own
those clauses and adds only the projection-level fibredness field; it does not re-encode a second
category-valued sheaf condition in the chapter namespace.

The defining-condition readouts `IsPrestack.OnSite.iff_prestack` and
`IsStack.OnSite.iff_stack` keep the projection wrapper transparent once the mathematically prior
fibredness instance is fixed.  This avoids a public `letI` merely to form `fiberPseudofunctor p`.
The named instance `IsStack.OnSite.toPrestack` implements the semantic implication "effective
descent implies descent of morphisms", so a stack consumer can request the Hom-sheaf API without
reconstructing the canonical fibre pseudofunctor.

`IsStackification` packages exactly the two semantic obligations needed by the chapter use:
the map is a local equivalence and its target is a stack.  It does not store a redundant copy of
the functor, a presentation of descent data, or a vacuous field.  The fields are tagged and can be
used by instance search; source files can still inspect the predicate through the named fields.

## Sheafification has two clauses

`Presheaf.IsSheafification J f` is defined as
`J.W f ∧ Presheaf.IsSheaf J Q`.  The first clause records that `f` is the prescribed
sheafification comparison; the second records the property of its target.  Keeping both clauses
matters for reuse: a map into a sheaf is not automatically a sheafification map, and a `W`-map is
not enough to identify the target as a sheaf.  The projections `.mem_W` and `.isSheaf`, together
with `isSheafification_iff`, are the small consumer API.

## Why the fixed subcategories are companions

`StackOver`, `StackOver.Groupoids`, `StackOver.Setoids`, and `StackOver.Sets` are full
subbicategory views of the neutral predicate.  They provide convenient hom constructors,
forgetful functors, and equivalence transport, but do not redefine stackness or fibrewise
properties.  A theorem should live in the lowest owner whose hypotheses state its meaning; a
fixed-universe theorem is added only as a bridge when it improves elaboration for a real consumer.

The specialization boundaries and their import routes are recorded in
[`InGroupoidsOver/ARCHITECTURE.md`](InGroupoidsOver/ARCHITECTURE.md),
[`InSetoidsOver/ARCHITECTURE.md`](InSetoidsOver/ARCHITECTURE.md), and
[`InSetsOver/ARCHITECTURE.md`](InSetsOver/ARCHITECTURE.md).  In particular, the concrete carrier,
maps, and two-cells remain owned by the neutral groupoid/setoid/set layers; these directories add
the fibre-shape proof and tagged projection lemmas.  Fixed-base pullback for groupoid stacks is a
further assumption-bearing layer documented in
[`InGroupoidsOver/Pullback/Pseudofunctor/ARCHITECTURE.md`](InGroupoidsOver/Pullback/Pseudofunctor/ARCHITECTURE.md).

## Choice and coherence

An inverse-image stack and a quasi-inverse on a Hom category are noncanonical.  They are collected
in `StackOver.InverseImage.PseudofunctorChoice`; identity/composition coherence is a separate
`CoherentPseudofunctorChoice` layer.  This makes the dependency on choices auditable and prevents a
global default from polluting typeclass search.  The associated comparison and computation leaves
are importable without importing the whole pseudofunctor package.

Stackification has the same boundary.  `Stackification.lift` is a construction from an explicit
`IsStackification` witness, while `liftIsoUnique` and `precomp_isEquivalence` are separate
proposition/coherence results.  The `LiftChoice` and `ComparisonChoice` owners package the repeated
lift/comparison data without changing the predicate; their `of` constructors are deterministic,
and `liftChoice`/`comparisonChoice` are explicitly noncanonical convenience values.  Downstream
code should use these fields and specifications rather than unfolding a choice term.  The closure and pushforward route rationale is recorded in
[`Stackification/ARCHITECTURE.md`](Stackification/ARCHITECTURE.md), with the focused Hom route in
[`Stackification/Pushforward/ARCHITECTURE.md`](Stackification/Pushforward/ARCHITECTURE.md).

## Associated groupoids

`Functor.IsStronglyCartesian.projection` is the neutral wide-subcategory construction retaining
the strongly cartesian morphisms.  `projection_isStackOnSite` supplies the site-level stack
property, while `projection_isStackInGroupoids` adds the groupoid-fiber refinement.  The bundled
`StackOver.associatedGroupoid` and its `map`/`inclusion` API are thin fixed-stack bridges; they do
not define a second associated-groupoid construction.  This order matters for reuse: a theorem
about the restriction of a projection should import the neutral strongly-cartesian leaf and need
not carry a `StackOver` presentation, whereas a chapter consumer can use the bundled readouts
without rebuilding the inclusion or a local stack instance.

## Consumer rule

Import the narrow leaf that owns the needed predicate or computation.  If a consumer has to write
`letI` for a canonical fibre/stack fact, or has to unpack a hidden choice to obtain an object/map
formula, treat that as an owner/API defect and add a named bridge at this layer.

## Wiki cross-check: site and sheaf layers

The independent descriptions of a Grothendieck topology on
[Wikipedia](https://en.wikipedia.org/wiki/Grothendieck_topology) and
[nLab](https://ncatlab.org/nlab/show/Grothendieck%2Btopology) are sieve-level: identity,
pullback stability, and local character are the axioms, while covering families are only a way to
present generating sieves.  This is why `Precoverage.stronglyCartesianTopology` is the lower
owner and `Functor.inheritedTopology` is only its `J.toPrecoverage` specialization.  The API does
not expose a family-specific construction as if it were already a Grothendieck topology.

The ordinary sheaf baseline is likewise kept visible.  The category-of-elements equivalence in
`Stack/CategoryOfElements` starts from `Presheaf.IsSheaf` and changes only the presentation to a
set-fibred stack; its carrier, projection, and morphism are inherited from the discrete
Grothendieck construction.  This matches the wiki formulation of a sheaf as compatible local
sections with unique gluing and prevents set-valued statements from being recoded as ad hoc stack
objects.

The representable slice case is intentionally documented separately in
`../Representable/ARCHITECTURE.md`: its sheaf proof is an explicit construction input, while the
slice carrier and discrete-fibration data remain canonical.

The other Chap08 presentation boundaries have folder-level rationale in
[`Pullback/ARCHITECTURE.md`](Pullback/ARCHITECTURE.md),
[`TwoFibreProduct/ARCHITECTURE.md`](TwoFibreProduct/ARCHITECTURE.md), and
[`Slice/ARCHITECTURE.md`](Slice/ARCHITECTURE.md).
