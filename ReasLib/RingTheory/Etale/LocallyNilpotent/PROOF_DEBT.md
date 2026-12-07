# Locally nilpotent etale reduction: API design and proof debt

## API design reason

`CommAlgCat.Etale.reduction_isEquivalence_of_isLocallyNilpotent` is attached to the canonical
reduction functor and returns `Functor.IsEquivalence`, leaving any quasi-inverse to category theory's
standard choice mechanism. The ideal and local-nilpotence proof are explicit because they select
the quotient and are not suitable typeclass inputs. No finite, Noetherian, or local-ring
hypothesis is added; this distinguishes the result from the finite-etale henselian equivalence.

## Exact proof-unit manifest

1. `CommAlgCat.Etale.reduction_isEquivalence_of_isLocallyNilpotent` --
   `ReasLib/RingTheory/Etale/LocallyNilpotent.lean` -- body exactly `:= sorry`.
