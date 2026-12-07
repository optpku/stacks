# Proof debt: finite-etale reduction

The leaf keeps Mathlib's `CommAlgCat.FiniteEtale` as the data owner.  It adds
only the quotient reduction functor and the henselian equivalence instance,
so finite-etale objects are not duplicated under a chapter namespace.

## API design reasons

| Declaration | Role and reason | Proof status |
| --- | --- | --- |
| `CommAlgCat.FiniteEtale.reduction` | Concrete base-change functor along `A -> A ⧸ I`; an `abbrev` preserves definitional equality with Mathlib's canonical functor and introduces no chosen data. | data, no proof debt |
| `CommAlgCat.FiniteEtale.reduction_isEquivalence` | Henselian-pair equivalence instance.  It is an instance because equivalence is canonical for this functor and downstream categorical code expects typeclass search to find it. | `:= sorry` Prop instance |

The statement intentionally has no local-ring hypothesis: henselian pairs,
not only henselian local rings, control finite-etale reduction.

## Proof-unit manifest

1. `CommAlgCat.FiniteEtale.reduction_isEquivalence` --
   `ReasLib/RingTheory/Henselian/FiniteEtale.lean` -- establish the quotient
   reduction equivalence for a henselian pair.
