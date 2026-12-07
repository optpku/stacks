# Inverse-image architecture

Inverse image is the first stack operation in Chap08 whose objectwise value is genuinely
noncanonical.  The API therefore separates a chosen object from the property that characterizes
it and from the coherence needed to make all choices pseudofunctorial.

## Object layer

`StackOver.InverseImage` records the target stack, its source choice, and the comparison map.  The
comparison and local-equivalence predicates are reusable without choosing a global family.  A
consumer that needs one actual inverse-image stack uses the named choice owner and its
`canonical_spec` readout; it does not inspect `Classical.choice`.
The existence and choice boundary is concentrated in `InverseImage/Existence`: `nonempty` keeps a
caller-supplied projection choice explicit, while `canonical` and `canonical_spec` provide the
ordinary finite-limit default and its defining stackification fact.

## Hom layer

Precomposition with the comparison is an equivalence only after a quasi-inverse on the relevant
Hom category has been selected.  `PseudofunctorChoice.quasiInverse` stores precisely that datum.
The neutral heterogeneous `CartesianBasedFunctor.PushforwardHom` construction owns the map and its
comparison isomorphism; `StackOver.InverseImage` only supplies the stack-specific endpoints.

The object-level comparison has the same explicit choice boundary as stackification:
`StackOver.InverseImage.ComparisonChoice` stores the target equivalence, its equivalence proof,
and the comparison isomorphism.  `ComparisonChoice.of` is deterministic, while `ofExists` is the
single existential-elimination primitive; `comparisonChoice` and `canonical.comparisonChoice` are
thin convenience specializations.  `comparisonIso_spec` and `comparisonIso_unique` provide choice
independence, so a consumer does not repeat `Classical.choose` on `comparisonUnique`.

There are five application-facing routes, distinguished by what the caller already owns:

1. `StackOver.InverseImage.Cartesian.pointwiseMapHom` is the canonical heterogeneous choice.  It
   uses the registered equivalence of the pushforward Hom functor and selects its standard
   `Functor.asQuasiInverse`.
2. `StackOver.InverseImage.Cartesian.mapHom` keeps that quasi-inverse explicit.  Use it for
   heterogeneous endpoint universes or when comparing two choices.
3. `StackOver.InverseImage.mapHom` is the direct fixed-owner construction.  It takes the
   Prop-valued pushforward inversion family and the Type-valued quasi-inverse to precomposition
   with the stackification comparison as separate inputs.
4. `StackOver.InverseImage.mapHom.ofHomQuasiInverse` starts instead from a quasi-inverse of the
   canonical forward `homFunctor`.  Presentation and choice leaves compare this route with the
   direct construction.
5. `StackOver.InverseImage.PseudofunctorChoice.mapFunctor` is the global-choice route.  It reuses
   the selected inverse-image objects and Hom quasi-inverses for every pair of stacks; a
   `CoherentPseudofunctorChoice` then supplies the identity and composition comparisons needed by
   `StackOver.InverseImage.pseudofunctor`.

These are complementary interfaces to the same Hom equivalence, not five independent inverse
image definitions.  Their object/map formulas, comparison isomorphisms, and choice isomorphisms
remain under the datum they compute.

## Coherence layer

`CoherentPseudofunctorChoice` adds identity and composition isomorphisms and their coherence laws.
Keeping it separate has two benefits: propositions about one inverse image do not import a full
pseudofunctor, and a future choice can be replaced without changing the object/Hom APIs.  The
computations (`obj`, `map`, `map₂`, `mapId`, and `mapComp`) live in focused leaves so downstream
proofs can import only the formula they rewrite with.

The two comparison isomorphisms (`mapId`, `mapComp`) are Type-valued choice data; whiskering,
associator, and unitor equations are Prop-valued specifications.  They are tagged as individual
fields so a consumer can depend on exactly the coherence law it needs without treating the whole
structure as an opaque package.

`PseudofunctorChoice` is the global data boundary: for every stack it stores an inverse-image
object and for every pair it stores a Hom quasi-inverse.  `CoherentPseudofunctorChoice` extends
that datum with identity/composition comparisons and laws; it is required only to assemble
`StackOver.InverseImage.pseudofunctor`.

This explicit split is also forced by the independent natural-language account of inverse image:
[nLab's inverse-image entry](https://ncatlab.org/nlab/show/inverse%2Bimage) describes the
sheaf-level operation as a left adjoint built from Kan extension and sheafification, while the
site-morphism entry emphasizes that a site functor induces a geometric morphism only after the
appropriate exactness/flatness hypotheses.  Those statements give pointwise functors and
equivalences; they do not choose identity/composition comparison isomorphisms for a global
pseudofunctor.  ReasLib therefore exposes the pointwise API freely and keeps the coherence fields
explicit, rather than adding a purported canonical global choice with no mathematical source.

## Import routing

Import `Comparison/Cartesian/MapHom` for the heterogeneous canonical/explicit Hom action,
`Comparison/MapHom/Direct` for the fixed-owner construction,
`Comparison/MapHom/OfHomQuasiInverse` for the alternate presentation, and `Pseudofunctor` only
when a coherent global action is needed.  The `Comparison` aggregate is convenient for source
recalls but should not be the default dependency of a focused downstream proof.

The more detailed route rationale is kept in
[`Comparison/ARCHITECTURE.md`](InverseImage/Comparison/ARCHITECTURE.md).

## Generalization test

When a statement mentions only a cartesian functor, its owner belongs below the stack specialization
in the neutral comparison leaves.  When it uses stackness, retain `IsStack.OnSite` explicitly.
Do not replace a source-specific comparison by an equivalence assertion unless the source really
uses the equivalence; the map and its specification are often the more reusable statement.
