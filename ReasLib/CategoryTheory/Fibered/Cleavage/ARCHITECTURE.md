# Cleavage and reindexing architecture

Cleavages are explicit choices of cartesian lifts.  This subtree keeps the choice-dependent
construction separate from the choice-independent properties and from the selected-cleavage
convenience layer.

## Choice boundary

`Functor.Cleavage` owns the raw lift, reindexing object, reindexing map, and their factorization
specifications.  The map is characterized by its universal property; downstream code should use
`reindexMap.fac`, `reindexMap.unique`, and the object/map readouts rather than unfold the chosen
factor.  `ChosenCleavage` supplies a canonical project-wide choice only where a real endpoint
requires one.

## Why some local instances remain

`Cleavage/SliceSection` contains a few proof-local `letI` bindings for
`IsHomLift A.hom (obj ... A).hom` and the corresponding strongly-cartesian fact.  These are not
missing canonical instances: the two arrows have endpoints related by an equality in an
over-category, not by definitional equality.  The bindings are used only to feed Mathlib's
typeclass-indexed `IsHomLift.fac'`/strong-cartesian universal property.  Making them global would
either fail to unify the endpoint indices or introduce a search rule for arbitrary chosen lifts.

The concrete lift and its proof are still named at the owner (`cartesianHom.isHomLift` and
`cartesianHom.isStronglyCartesian`), so a future explicit-proof API can remove a local pin without
changing the mathematical data.  A consumer should not reproduce these pins; it should import the
`SliceSection` computation or comparison leaf.

## Generalization rule

Statements that use only the cartesian universal property belong below a selected cleavage.  A
statement that genuinely compares two choices should expose the comparison isomorphism and its
independence specification, rather than selecting a second global cleavage or adding a wrapper
around the same reindexing functor.
