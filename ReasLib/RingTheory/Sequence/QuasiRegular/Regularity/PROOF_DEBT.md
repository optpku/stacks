# Quasi-regularity implications: API design and proof debt

This leaf connects regular, Koszul-regular, and `H1`-regular inputs to the
associated-graded quasi-regularity predicates.

## API design reasons

| Declaration | Design reason |
| --- | --- |
| `RingTheory.Sequence.IsRegular.isQuasiRegular` | Keeps the general list/module implication next to the quasi-regular predicate and allows a coefficient module in an independent universe. |
| `RingTheory.Sequence.IsH1RegularOn.isQuasiRegular` | Gives Stacks `062I` directly for a finite family converted to `List.ofFn`. |
| `RingTheory.Sequence.IsKoszulRegularOn.isQuasiRegular` | Factors through the stronger Koszul predicate without forcing callers through two named implications. |
| `RingTheory.Sequence.IsKoszulRegularSequence.isQuasiRegular` | Supplies the regular-module specialization. |
| `RingTheory.Sequence.IsQuasiRegularSequence.append_of_quotient_h1Regular` | Owns the quotient-tail concatenation theorem in the list-valued quasi-regular formulation. |
| `RingTheory.Sequence.IsQuasiRegularSequence.of_span_eq` | Transports same-length quasi-regular families along equality of generated ideals. |
| `RingTheory.Sequence.IsQuasiRegularSequence.iff_of_span_eq` | Makes symmetry of the same-span result explicit. |
| `RingTheory.Sequence.isQuasiRegularSequence_of_isH1RegularSequence` | Bridges an arbitrary list through its canonical `List.get` finite family. |

Finite-family APIs use `List.ofFn` only at the quasi-regular boundary because
that canonical predicate is list-based. The conversions preserve order and
length and introduce no chosen enumeration.

## Exact proof-unit manifest

All eight declarations in
`ReasLib/RingTheory/Sequence/QuasiRegular/Regularity.lean` have bodies exactly
`:= sorry`:

1. `RingTheory.Sequence.IsRegular.isQuasiRegular`
2. `RingTheory.Sequence.IsH1RegularOn.isQuasiRegular`
3. `RingTheory.Sequence.IsKoszulRegularOn.isQuasiRegular`
4. `RingTheory.Sequence.IsKoszulRegularSequence.isQuasiRegular`
5. `RingTheory.Sequence.IsQuasiRegularSequence.append_of_quotient_h1Regular`
6. `RingTheory.Sequence.IsQuasiRegularSequence.of_span_eq`
7. `RingTheory.Sequence.IsQuasiRegularSequence.iff_of_span_eq`
8. `RingTheory.Sequence.isQuasiRegularSequence_of_isH1RegularSequence`

