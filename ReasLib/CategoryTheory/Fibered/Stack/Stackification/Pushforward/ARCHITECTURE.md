# Stackification pushforward architecture

This directory is the neutral bridge between localized pushforward and inverse-image
stackification.  It is intentionally organized as a three-step route:

```text
pushforward comparison
  -> pullbackComparison
  -> PushforwardHom.functor
  -> explicit quasi-inverse mapFunctor
```

`Pullback.lean` owns the cartesian comparison from a source into the pullback of a chosen
pushforward target.  `Hom.lean` composes precomposition by a stackification with the canonical
pushforward/pullback Hom functor and proves the resulting equivalence under target stackness.
`Map.lean` transports morphisms through a caller-supplied `Functor.QuasiInverse`; its
`comparisonIso`, `choiceIso`, and `isoOfComparison` declarations are the reusable specification
API.

## Why the quasi-inverse is explicit

The forward Hom functor is canonical, but an inverse functor is not.  Keeping the quasi-inverse as
an explicit argument makes choice dependence visible and lets two presentations be compared by a
named natural isomorphism.  It also prevents a global inverse from entering typeclass search.  The
construction stores no hidden carrier or witness; only the comparison and choice laws are
propositional fields.

## Universe and owner policy

The `CartesianBasedFunctor` layer is the primary owner because source and target total categories
can have independent universes.  A fixed `FiberedCategoryOver` theorem belongs in the parent
`Stackification` file only when a real bundled consumer needs it.  It is a specialization, not a
second implementation.  Consequently the long fixed-universe binders should not be copied into
new heterogeneous declarations; use the neutral namespace and let Lean infer ordinary ambient
instances.

The pushforward projection choice remains explicit because it selects actual localized category
data.  Pullback/equalizer and preservation assumptions remain instance parameters because they are
ambient categorical structure.  There are no proof-local `letI` blocks in this directory; repeated
ones downstream indicate a missing shared owner.

## Import routing

* Import `Pullback` for only the comparison and its based/total computations.
* Import `Hom` for the Hom equivalence and no chosen inverse.
* Import `Map` when an explicit quasi-inverse, choice comparison, or uniqueness statement is
  needed.
* Import the parent `Stackification` aggregate only for broad source-facing recalls.

This routing keeps chapter files as recall blocks and makes the same API available to later
chapters without depending on Chap08.
