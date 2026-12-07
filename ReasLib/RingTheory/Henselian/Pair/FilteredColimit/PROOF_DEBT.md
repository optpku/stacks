# Filtered colimits of pair Henselizations: API design and proof debt

This leaf owns tag `0A04`: the chosen pair-Henselization left adjoint preserves filtered
colimits.

## API design reason

`RingPairCat.pairHenselization_preservesFilteredColimits` is a global instance because preservation
is canonical functor structure and is expected to be found by category-theoretic typeclass search.
It is phrased for `PreservesFilteredColimits` rather than one selected diagram, maximizing reuse
and following directly from the left-adjoint owner. The right-adjoint witness used to select the
left adjoint is local to this file, preventing a duplicate global instance. No extra universe,
finiteness, or smallness hypotheses are exposed beyond Mathlib's predicate.

## Exact proof-unit manifest

`RingPairCat.pairHenselization_preservesFilteredColimits` is in
`ReasLib/RingTheory/Henselian/Pair/FilteredColimit.lean`, has body exactly `:= sorry`, and should
follow from the standard theorem that left adjoints preserve colimits, specialized to filtered
diagrams.
