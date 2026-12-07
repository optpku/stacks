# Categorical-pullback architecture

This directory owns the reusable fibred structure carried by a categorical pullback.  The
chapter statement that base change preserves fibredness is only the property-level endpoint;
downstream comparison and coherence arguments also need the selected lift data that produces
that instance.

## Explicit cleavage before chosen cleavage

`Cleavage.liftBaseMap`, `liftSource`, `liftHom`, and `lift` construct the pullback lift from an
arbitrary cleavage on the right leg.  Their component readouts are public because later fiber
comparisons should compute with the same selected arrow instead of comparing unrelated choices.
`Functor.Cleavage.ofRight` packages this construction, while `ofRight.isFibered` forgets the
choice and exposes only the property.

The explicit layer is the neutral owner.  It is usable when a cleavage is part of the input, in
constructive developments, and when definitional control of reindexing matters.  It must not be
replaced by the global `IsFibered` instance: the latter proves existence but does not remember
which lift downstream comparison maps use.

## Canonical specialization

`Cleavage.chosen` specializes the explicit construction to Mathlib's selected cleavage for a
fibred right leg.  The `reindexObj`, `cartesianHom`, `reindexMap`, and `reindex` declarations are
projections of that one owner, not fresh `Classical.choice` definitions.  Their object/map and
factorization lemmas form the stable consumer API.  This separation keeps proof fields deferred
without hiding non-Prop data behind an existential package.

`Left.isFibered` is the canonical property instance used by typeclass search.  It sits after the
data layer intentionally: consumers needing only fibredness get a small interface, while
reindexing and coherence consumers can import the exact chosen data rather than rebuild a local
cleavage with `letI`.

## Names, tags, and imports

The namespace path carries the construction context, so leaves use short role names such as
`lift`, `chosen.reindex`, `fst`, `snd`, and `fac`.  The `04WB` attributes on the owner chain record
that these declarations support the corresponding source result; they do not create a second
chapter-specific definition.  Dependencies continue in one direction:

```text
Mathlib categorical pullback + ReasLib cleavage -> this directory -> Chap08 recall
```

Construction, fiber comparison, indexed-functor comparison, reindexing coherence, and stack
closure remain separate leaves.  Import the smallest leaf containing the datum or property used
by the proof.
