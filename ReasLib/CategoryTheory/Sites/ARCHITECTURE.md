# Sites architecture

The site library separates neutral categorical data, coverage predicates, topology-generated
properties, and sheaf-level consequences.  The intended dependency direction is:

```text
category/functor data -> precoverage -> Grothendieck topology -> sheaves/topoi -> chapter recalls
```

A declaration belongs at the lowest layer that contains its hypotheses.  In particular, a
pullback identity should not import a topology, and a sheaf conclusion should not be encoded as a
stronger premise on a neutral family object.

## High-use subtrees

* [Descent](Descent/ARCHITECTURE.md) owns canonical and chosen descent-data interfaces, overlap
  choices, indexed transport, and Hom-presheaf/sheaf actions.
* [Fixed-target families](Family/ARCHITECTURE.md) owns the family carrier, base change, covering
  predicates, and presieve/sieve bridges independently of descent.
* `Precoverage` and `InheritedTopology` own stability and topology generation; they are imported
  by a descent consumer only when a covering or sheaf statement is actually used.
* `Topos` owns left-exact adjunctions and site-morphism comparisons.  Proof-carrying comparison
  presentations expose their fields as named specs rather than hiding a chosen isomorphism.

## Morphism-of-sites convention

`IsMorphismOfSites J K u` deliberately implements the representably-flat convention used by
SGA 4, the Stacks Project, and Mathlib's sheaf-pullback API: `u` is continuous and representably
flat.  The [nLab morphism-of-sites entry](https://ncatlab.org/nlab/show/morphism%2Bof%2Bsites)
uses a more general covering-flat and cover-preserving definition and explicitly notes that
representable flatness is stronger in general.  These are not silently conflated.

For the common stronger convention, the library reuses Mathlib rather than adding another
coverage predicate.  `IsMorphismOfSites.iff_coverPreserving` is the thin bridge to
`CoverPreserving J K u ∧ RepresentablyFlat u`, using Mathlib's equivalence between continuity and
cover preservation under representable flatness.  It takes no extra typeclass argument, so a
consumer can use an ordinary proposition-level witness without installing a local instance.  A
consumer that already has a site-morphism instance can use the fine-grained
`IsMorphismOfSites.coverPreserving` readout; conversely,
`IsMorphismOfSites.of_coverPreserving` consumes a cover-preserving witness together with the
canonical `[RepresentablyFlat u]` instance.  Here `CoverPreserving` is deliberately the
sieve-level Mathlib predicate; a covering-family presentation belongs in a pretopology bridge,
not in a second site-morphism class.  A
genuinely covering-flat owner should be added only together with a reusable covering-flat theory
and an actual consumer; weakening the existing class would break the exactness contract used by
sheaf and stack inverse images.

## Design reasons

The same family of arrows is useful in ordinary category theory, descent, Cech constructions, and
topos arguments.  Keeping the family and its base-change formulas topology-free maximizes reuse.
Conversely, retaining an explicit topology in a source-facing bridge is appropriate when the
conclusion is a covering-sieve or sheaf condition; those bridges should be thin and should reuse
the neutral owner.

The source tag index is maintained at both levels: a chapter `#check` preserves the textbook
reference, while the ReasLib owner and its important generated fields carry the tag.  This makes
library-integration quality auditable without treating tags as a reason to duplicate declarations.

Import the narrowest leaf in downstream developments.  Unsuffixed files are aggregates for
convenience, not semantic owners.
