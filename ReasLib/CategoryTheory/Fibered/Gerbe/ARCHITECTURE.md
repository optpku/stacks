# Gerbe architecture

The gerbe API is a refinement of the stack-in-groupoids API, not a second presentation of a
gerbe.  Its owner chain is:

```text
IsStack.InGroupoids
  + local fiber-class surjectivity/injectivity
  -> IsGerbe
  -> coverwise criteria and constructors
  -> bands and automorphism-sheaf refinements
```

## Choice-independent owner

`CategoryTheory.IsGerbe` stores the canonical proposition that the fiberwise isomorphism-class
presheaf is locally terminal.  The two fields
`fiberClassesLocallySurjective` and `fiberClassesLocallyInjective` are the neutral, reusable
conditions; they do not depend on a chosen cleavage or representatives of isomorphism classes.
The `toStackInGroupoids` field is kept separate so a consumer can use either the descent property
or the local gerbe conditions independently.

The source-facing statements `locallyInhabited` and `locallyIsomorphic` are bridges to coverwise
language.  `iff_coverwise` and `of_coverwise` are the only introduction/elimination pair needed;
they do not replace the canonical owner with a large conjunction.  This keeps later proofs
fine-grained: a theorem about local connectedness can use the injective field without carrying
the inhabitedness hypothesis.

This owner was also checked against the independent natural-language formulations in
[nLab, gerbe](https://ncatlab.org/nlab/show/gerbe),
[nLab, gerbe as a stack](https://ncatlab.org/nlab/show/gerbe%2B%28as%2Ba%2Bstack%29), and
[Wikipedia, Gerbe](https://en.wikipedia.org/wiki/Gerbe).  Their "stack in groupoids, locally
nonempty and locally connected" formulation is exactly the `iff_coverwise` surface.  nLab's
equivalent connected-object formulation uses the sheafification of fiberwise components; that is
why the root owner is the locally terminal fiber-isomorphism-class presheaf rather than a chosen
cover or a global object.

## Why the fields are tagged

The class tag identifies Definition 8.11.1, but downstream files often use the generated field
declarations directly.  The fields therefore carry the same source tag with semantic descriptions.
Cross-reference metadata improves discoverability only; it does not create aliases or affect
typeclass search.

## Reuse and proof boundary

`FiberIsoClassPresheaf` owns the presheaf and its local properties.  Gerbe-specific files consume
that API and add only the stack-in-groupoids premise.  Bands then refine automorphism sheaves and
comparison data; raw comparison structures remain available for prestacks, while gerbe hypotheses
provide the choice-independence theorems.  Concrete sections, covers, and comparison isomorphisms
are explicit data, whereas existence and compatibility laws remain propositions.  A consumer should
not reconstruct either the presheaf or a local `letI` for stackness by hand.

### Band choice boundary

`Band.Comparison` is the neutral data owner.  The unique compatible-isomorphism theorem is
packaged as `Band.Comparison.compatibleIso` with `compatibleIso_spec` and
`compatibleIso_unique`, so comparison transport does not require repeated existential elimination.
For workflows that need a Type-valued comparison object, `Band.Choice` stores exactly a global
sheaf and its comparison under the neutral prestack hypotheses; `Band.Choice.ofComparison` is the
preferred deterministic constructor, while `Band.Choice.ofExists` is the explicit proposition-to-
data boundary.  The Gerbe convenience value `IsGerbe.bandChoice` is deliberately documented as
noncanonical and should be consumed through `bandChoice_spec` and `Band.Choice.comparisonIso*`,
never by unfolding its `Classical.choice`.

This separation keeps proof debt in Prop-valued existence theorems and lets downstream code thread
an independently supplied comparison when a construction must remain computationally transparent.
It also avoids adding a second `IsBand` field to the data owner: `Band.Choice.isBand` derives the
predicate from the stored comparison once the Gerbe hypotheses are present.

### Scope of the current band owner

The current owner intentionally models the abelian statement of Lemma 8.11.8: one global
`AddCommGrpCat`-valued sheaf and compatible isomorphisms to all local automorphism sheaves.  A
general (possibly nonabelian) band is usually local group-sheaf data with outer, rather than strict,
comparison maps and a descent cocycle.  That is a different object layer, so it is not silently
encoded by `Band.Comparison`; it should be added only when a chapter item or a downstream consumer
needs the outer-sheaf construction.  This keeps the current `Band.Choice` fine-grained and
faithful to 8.11.8 instead of presenting an abelian specialization as a universal band API.

The distinction is also visible in the nLab discussion: an `A`-gerbe admits functorial
identifications with automorphism sheaves, whereas the band of a general `G`-gerbe is controlled
by outer-automorphism data.  Thus `Band.Comparison` is correctly named and reusable for the
abelian comparison problem, but it is intentionally not advertised as a complete nonabelian band
formalization.
