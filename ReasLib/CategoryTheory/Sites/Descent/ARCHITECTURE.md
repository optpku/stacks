# Descent architecture

The descent subtree is organized by the mathematical owner of a construction, not by the
number of the Stacks Project entry that first mentions it.  The dependency direction is:

```text
Mathlib Pseudofunctor.DescentData
  -> ReasLib Descent.Basic
  -> Family.DescentDatum
  -> Family.{Overlap,Overlap.Choice,Presentation,Pullback,Canonical}
  -> IndexedFunctor / HomPresheaf / HomSheaf
  -> stacks_project/Chap08 recall blocks
```

The chapter is therefore a consumer and cross-reference surface.  It must not become a second
owner of descent data, overlap choices, or pullback functors.

## Canonical versus chosen presentations

`Pseudofunctor.DescentData` is the representation-independent owner.  It stores the indexed
objects and the compatibility morphisms over arbitrary common test objects, so it does not need
pairwise or triple pullbacks to be part of the datum.  `DescentDatum` is the small fixed-target
family specialization of that owner.

The textbook presentation chooses all pairwise and triple overlaps.  That presentation is kept in
`SemiRepresentableFamily.Over.OverlapPresentation` and `DescentDatum.Chosen`.  The latter is an
adapter to Mathlib's `DescentData'`, and `Chosen.equivalence` is the only comparison needed to
move between the two views.  This prevents a chosen pullback object from leaking into the
canonical descent-data type, while still giving source-faithful consumers the literal overlap
notation.

There are two distinct existence interfaces:

* `nonemptyOfHasOverlaps` and `nonemptyOfPullbacks` state existence without selecting a public
  witness; they are appropriate for proposition-level arguments.
* `Overlap.Choice.ofHasOverlaps` constructs concrete pairwise, middle, and outer-lift data from
  pullback instances.  It is the owner for computations whose result depends on that choice.

A consumer should use the second route only when a morphism or object is genuinely choice
dependent.  Turning every `Nonempty` result into a global `Classical.choice` definition would make
the API unstable and would hide the source of non-definitional equalities.

## Leaf responsibilities

| Leaf | Responsibility | Why it is separate |
| --- | --- | --- |
| `Basic` | evaluation, component isomorphisms, and generic descent-data calculations | works for Mathlib's owner without family or topology assumptions |
| `Family/DescentDatum` | fixed-target families, canonical functor, effectiveness | adds only the family and cleavage data actually used |
| `Family/Overlap` | overlap predicates and explicit presentations | keeps pullback existence and presentation data visible |
| `Family/Overlap/Choice` | selected triple overlaps and computation readouts | contains noncanonical data and its specs in one place |
| `Family/Presentation` | chosen-overlap `DescentData'` adapter and equivalence | source-facing packaging without a duplicate category |
| `Family/Pullback` | pullback functors, object/map formulas, and comparison isos | uses the canonical Mathlib `pullFunctor` directly |
| `Family/Canonical` | canonical datum on a chosen overlap and its comparison | a bridge theorem, not a new descent-data owner |
| `IndexedFunctor` | transport along indexed functors | does not require a fixed overlap presentation |
| `HomPresheaf` | canonical Hom-presheaf actions and endpoint changes | keeps local-surjectivity and sheaf layers out of basic Hom data |
| `HomSheaf` | sheafified/localized Hom actions | imports the presheaf layer and only then adds sheaf hypotheses |

Aggregates such as `Descent.Family`, `Descent.IndexedFunctor`, `Descent.HomPresheaf`, and
`Descent.HomSheaf` are import conveniences.  A downstream file should import the narrow leaf
that owns the formula it rewrites.

The indexed-functor split and its explicit-proof/typeclass boundary are documented in
[`IndexedFunctor/ARCHITECTURE.md`](IndexedFunctor/ARCHITECTURE.md).

## Generalization and assumptions

The family pullback API asks for
`[∀ i, HasPullback (𝒰.obj i).hom f]`, rather than a global `[HasPullbacks C]`.  The displayed
family and displayed base map are the only pullbacks consumed by the construction; requiring all
pullbacks in `C` would unnecessarily exclude useful local situations.  The topology enters only
in covering predicates and sheaf conclusions, never in the neutral pullback formula.

Likewise, overlap equality is not identified with sieve equality: presieve calculations remain in
the family/base-change leaves, while `Family.Covering` owns the conversion to generated sieves and
the precoverage stability theorem.  This keeps the direction of implication explicit and avoids
silently strengthening a statement merely because a topology is available.

## Tags and discoverability

The `stacks` attribute is a cross-reference index, not an ownership marker.  Source recall blocks
retain the source tag, and the neutral ReasLib declaration that actually supplies the mathematics
gets the same tag.  The command-level `@[stacks TAG] #check` in a recall block is used for imported
Mathlib owners (`pullFunctorObj`, `pullFunctor`, `pullFunctorIso`, and `presheafHom`): Mathlib's
cross-reference attribute cannot mutate an imported declaration's doc string in this toolchain.
ReasLib therefore tags its local computation and bridge declarations, while the chapter check
records the exact canonical owner.  This avoids both editing `.lake` dependencies and introducing
an alias solely for metadata.  Generated structure fields such as overlap projections and local
gerbe conditions are tagged separately when they are direct consumer entry points.

## Naming, instances, and proof debt

The namespace path follows the data role: `DescentDatum.Pullback`,
`OverlapPresentation`, and `DescentDatum.Chosen`.  Computations are lower-camel-case leaves such
as `functorOfHom_obj_obj`; a long name is retained only when each segment identifies a distinct
mathematical projection.  Canonical `HasPullback`, cleavage, and stack facts are instances owned by
the corresponding neutral layer.  A local `letI` in a consumer is a signal to check the owner
first; it is not a substitute for a missing reusable instance.

All declarations are statement-stage interfaces.  Proof placeholders may remain in proposition
fields, but concrete overlap objects, maps, and functors are named explicitly.  This lets future
proofs replace a long textbook proof with a short use of the canonical owner without changing the
data model.

## Review checklist

When adding a chapter item, check the following in order:

1. Does Mathlib already own the exact notion and assumptions?
2. If the source uses a chosen presentation, is it an adapter rather than the root owner?
3. Are object, map, comparison, and coherence facts split into independently importable leaves?
4. Are all displayed pullback and covering assumptions present, but no stronger global ones?
5. Can a consumer import ReasLib directly and avoid local choice reconstruction?

If the answer to the last question is no, improve the owner or add a focused bridge before adding
another chapter-shaped declaration.
