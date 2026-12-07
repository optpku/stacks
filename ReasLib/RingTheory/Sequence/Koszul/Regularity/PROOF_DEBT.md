# Koszul regularity: API design and proof debt

This owner defines module-valued and ring-valued finite-family Koszul
regularity and records the reusable product, quotient, concatenation, and
change-of-generators results used throughout Chapter 15.30.

## API design reasons

| Declaration | Design reason | Proof/data status |
| --- | --- | --- |
| `RingTheory.Sequence.koszulComplexOnTensorLeft` | Names termwise left tensoring of the canonical family Koszul complex, the common object behind both module predicates. | Transparent complex data inheriting the lower differential law. |
| `RingTheory.Sequence.IsKoszulRegularOn` | Defines module Koszul regularity as vanishing of every positive homology object, preserving the textbook quantifier. | Transparent Prop abbreviation. |
| `RingTheory.Sequence.IsH1RegularOn` | Defines the weaker condition using exactly degree-one homology. | Canonical Prop definition. |
| `RingTheory.Sequence.isZero_koszulComplexOnTensorLeft_homology_iff` | Identifies tensoring by the regular module with the original family complex. | `:= sorry`. |
| `RingTheory.Sequence.IsKoszulRegularSequence` | Specializes the module predicate to the regular module instead of duplicating its definition. | Transparent Prop abbreviation. |
| `RingTheory.Sequence.isKoszulRegularSequence_iff` | Gives the direct ring-valued homology-vanishing form. | `:= sorry`. |
| `RingTheory.Sequence.IsH1RegularSequence` | Specializes `IsH1RegularOn` to the regular module. | Transparent Prop abbreviation. |
| `RingTheory.Sequence.isH1RegularSequence_iff` | Gives the direct degree-one homology form. | `:= sorry`. |
| `RingTheory.Sequence.IsH1RegularOn.snoc_mul` | Encodes the product-of-last-elements closure for module `H1` regularity. | `:= sorry`. |
| `RingTheory.Sequence.IsKoszulRegularOn.snoc_mul` | Provides the parallel all-positive-homology result as its own atomic API. | `:= sorry`. |
| `RingTheory.Sequence.IsH1RegularSequence.inf_span_eq_mul_of_quotient` | Owns the basic intersection/product identity at a named quotient family. | `:= sorry`. |
| `RingTheory.Sequence.IsH1RegularSequence.append_of_quotient` | States the forward concatenation theorem with a quotient-regular tail. | `:= sorry`. |
| `RingTheory.Sequence.IsH1RegularSequence.quotient_tail` | States the converse tail theorem independently for downstream use. | `:= sorry`. |
| `RingTheory.Sequence.IsH1RegularSequence.of_span_eq` | Transports regularity between same-length families generating the same ideal. | `:= sorry`. |
| `RingTheory.Sequence.IsH1RegularSequence.iff_of_span_eq` | Packages the symmetric same-span criterion so callers do not prove both directions. | `:= sorry`. |
| `RingTheory.Sequence.IsKoszulRegularSequence.append_of_quotient` | Gives the Koszul-regular concatenation theorem at the canonical `Fin.append` family. | `:= sorry`. |
| `RingTheory.Sequence.IsKoszulRegularSequence.quotient_tail` | Extracts a Koszul-regular quotient tail when the prefix and concatenation are regular. | `:= sorry`. |
| `RingTheory.Sequence.IsKoszulRegularSequence.append_iff_quotient` | Combines the two directions when prefix regularity is fixed. | `:= sorry`. |
| `RingTheory.Sequence.IsKoszulRegularSequence.of_span_eq` | Records same-length, same-ideal invariance for Koszul regularity. | `:= sorry`. |
| `RingTheory.Sequence.IsKoszulRegularSequence.iff_of_span_eq` | Exposes that invariance as an iff. | `:= sorry`. |
| `RingTheory.Sequence.IsWeaklyRegular.isKoszulRegularOn` | Bridges Mathlib's ordered-list predicate to the finite-family predicate using `List.get`. | `:= sorry`. |
| `RingTheory.Sequence.IsRegular.isKoszulRegularOn` | Supplies the corresponding stronger regular-list bridge without requiring callers to forget regularity manually. | `:= sorry`. |
| `RingTheory.Sequence.isH1RegularOn_of_isKoszulRegularOn` | Projects all-positive homology vanishing to degree one. | `:= sorry`. |
| `RingTheory.Sequence.isH1RegularSequence_of_isKoszulRegularSequence` | Provides the regular-module specialization. | `:= sorry`. |

The same-length hypothesis in the span transport API is essential: it fixes
the number of Koszul generators. Quotient tails use the canonical
`Ideal.Quotient.mk` and `Fin.append`; no quotient presentation or reindexing
data is selected. The module universe is kept equal to the ring universe at
this layer because the current monoidal `ModuleCat` construction is
universe-homogeneous.

## Concrete-data audit

The only non-Prop declaration is `koszulComplexOnTensorLeft`, an explicit
functorial image of the family Koszul complex. Its `sorryAx` is inherited from
the lower complex's differential-square law. All remaining declarations are
Prop predicates or theorem statements; no witness, map, instance, or notation
is introduced by their proof debt.

## Exact proof-unit manifest

The following 19 declarations in
`ReasLib/RingTheory/Sequence/Koszul/Regularity.lean` have bodies exactly
`:= sorry`:

1. `RingTheory.Sequence.isZero_koszulComplexOnTensorLeft_homology_iff`
2. `RingTheory.Sequence.isKoszulRegularSequence_iff`
3. `RingTheory.Sequence.isH1RegularSequence_iff`
4. `RingTheory.Sequence.IsH1RegularOn.snoc_mul`
5. `RingTheory.Sequence.IsKoszulRegularOn.snoc_mul`
6. `RingTheory.Sequence.IsH1RegularSequence.inf_span_eq_mul_of_quotient`
7. `RingTheory.Sequence.IsH1RegularSequence.append_of_quotient`
8. `RingTheory.Sequence.IsH1RegularSequence.quotient_tail`
9. `RingTheory.Sequence.IsH1RegularSequence.of_span_eq`
10. `RingTheory.Sequence.IsH1RegularSequence.iff_of_span_eq`
11. `RingTheory.Sequence.IsKoszulRegularSequence.append_of_quotient`
12. `RingTheory.Sequence.IsKoszulRegularSequence.quotient_tail`
13. `RingTheory.Sequence.IsKoszulRegularSequence.append_iff_quotient`
14. `RingTheory.Sequence.IsKoszulRegularSequence.of_span_eq`
15. `RingTheory.Sequence.IsKoszulRegularSequence.iff_of_span_eq`
16. `RingTheory.Sequence.IsWeaklyRegular.isKoszulRegularOn`
17. `RingTheory.Sequence.IsRegular.isKoszulRegularOn`
18. `RingTheory.Sequence.isH1RegularOn_of_isKoszulRegularOn`
19. `RingTheory.Sequence.isH1RegularSequence_of_isKoszulRegularSequence`

