# Descent-family architecture

`SemiRepresentableFamily` is the site-generic owner for an indexed family of arrows with one fixed
target.  It is intentionally independent of stacks, sheaves, and a chosen topology, because the
same family/overlap/base-change pattern appears in ordinary descent, sheafification, and later
geometric constructions.

## Data model

`SemiRepresentableFamily.Over U` stores the index type and the actual slice objects.  The
`ofArrows` constructor is the concrete data entry point; `presieve`, `sieve`, and overlap leaves
are views or derived structures.  We do not make a presieve the root owner, since doing so loses
the indexed component maps needed by base change.

Morphisms retain both the reindexing map and the component morphisms in the slice.  This is the
smallest data that supports composition, refinement, overlap, and later descent maps.  Conditions
such as compatibility or covering are propositions attached in their own leaves, so a family can
be reused before any topology is chosen.

## Overlap and base change

`Family/Overlap` derives pairwise overlap data from the same family owner; it does not introduce a
second family structure.  `Family/BaseChange` transports the explicit components along a base
map and exposes object/map readouts.  Its `baseChange_toPresieve` and `baseChange_toSieve`
theorems also own the presentation-independent calculations.  These formulas stay in the base
change leaf because they use neither a coverage nor a topology; importing `Family/Covering` just
to rewrite a sieve would put the dependency boundary at the wrong mathematical level.

All base-change declarations require only
`[∀ i, HasPullback (𝒰.obj i).hom f]`.  A global `[HasPullbacks C]` would be convenient but
mathematically stronger, and would exclude categories in which only the displayed family can be
pulled back along the displayed map.  The local binder also matches the data actually consumed
by `Presieve.ofArrows_pullback`.

`Family/Covering` keeps two notions deliberately distinct: `CombinatoriallyEquivalent` compares
the displayed arrows componentwise after reindexing in both directions (Stacks Definition 7.8.2),
while `TautologicallyEquivalent` compares explicit slice reindexings and only guarantees equality of
generated sieves.  Equality of generated presieves is intentionally weaker and is not used as the
definition of combinatorial equivalence.  The `isCovering_toPrecoverage_iff` bridge converts the
family-level precoverage predicate to the site-level sieve predicate, and
`IsCovering.baseChange` provides the corresponding consumer-facing transport theorem for every
`Precoverage.IsStableUnderBaseChange`.  A Grothendieck topology enters only through the canonical
`J.toPrecoverage` instance; `baseChange_toSieve_mem` is the direct sieve-level specialization.
This avoids forcing downstream proofs to repeat the same conversion or to silently replace
presieve equality by sieve equality.

The source tags on these shared declarations are cross-reference associations, not ownership by
Chap08.  The family and its calculations remain neutral ReasLib API, while the chapter file is a
recall site.  Helper tags are useful only when they identify the concrete owner chain needed to
use a source result; they must not justify a duplicate chapter-shaped alias.

## Review rule

Preserve the source's fixed target, index variance, and arrow direction.  Generalize away from a
topology or a stack only when the statement does not use it.  Keep explicit family data concrete;
defer only compatibility and universal-property proofs.  A consumer should be able to import the
family leaf without importing Chap08 or rebuilding a local representation.
