# Zero-locus invariance of pair Henselization: API design and proof debt

This leaf owns tag `0F0L`: chosen Henselization rings depend only on the closed subset cut out by
the distinguished ideal.

## API design reason

`RingPairCat.henselizationRing_existsUnique_algEquiv_of_zeroLocus_eq` returns an `∃!` algebra
equivalence compatible with the two unit maps. The existence form is deliberate: the zero-locus
equality does not provide definitional equality of the ideals, so selecting an equivalence before
the proof is available would put `sorryAx` in non-Prop inverse data. Uniqueness is retained because
it is the canonicality statement needed for later coherence. The equality `hV` is explicit
selected evidence, and no radical-equality or Noetherian assumption is added.

## Exact proof-unit manifest

`RingPairCat.henselizationRing_existsUnique_algEquiv_of_zeroLocus_eq` is in
`ReasLib/RingTheory/Henselian/Pair/Radical.lean`, has body exactly `:= sorry`, and should transport
the universal property across equality of zero loci and then use the Henselization adjunction for
existence and uniqueness.
