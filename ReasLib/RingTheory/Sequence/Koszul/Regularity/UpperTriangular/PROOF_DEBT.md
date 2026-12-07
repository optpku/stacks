# Universal upper-triangular regularization: API design and proof debt

This leaf owns all explicit data and four source conclusions of Stacks tag
`068Q`.

## API design reasons

| Declaration | Design reason | Proof/data status |
| --- | --- | --- |
| `RingTheory.Sequence.UpperTriangular.Index` | Encodes exactly the upper-triangular pairs `i <= j`, preventing below-diagonal variables from entering the polynomial ring. | Transparent subtype; no axioms. |
| `RingTheory.Sequence.UpperTriangular.Ring` | Defines the universal polynomial ring and localizes at the product of diagonal variables, making every diagonal coefficient invertible. | Transparent canonical localization data. |
| `RingTheory.Sequence.UpperTriangular.faithfullyFlat` | Registers the canonical base-change property for typeclass-driven transport. | `:= sorry`; Prop instance only. |
| `RingTheory.Sequence.UpperTriangular.smooth` | Registers smoothness independently because clients may need it without regularity. | `:= sorry`; Prop instance only. |
| `RingTheory.Sequence.UpperTriangular.matrix` | Gives every upper-triangular variable and every lower zero entry explicitly. | Explicit matrix data; no `sorryAx`. |
| `RingTheory.Sequence.UpperTriangular.matrix_apply` | Is the public pointwise specification, so consumers need not unfold `Matrix.of` or dependent subtype proofs. | `:= sorry`. |
| `RingTheory.Sequence.UpperTriangular.family` | Defines the transformed family by multiplying the displayed matrix with the scalar-extended original family. | Explicit function data; no `sorryAx`. |
| `RingTheory.Sequence.UpperTriangular.family_apply` | Exposes the finite upper-triangular sum coordinatewise. | `:= sorry`. |
| `RingTheory.Sequence.UpperTriangular.map_span_eq_span` | States generated-ideal invariance at the general family level, independent of regularity. | `:= sorry`. |
| `RingTheory.Sequence.IsKoszulRegularSequence.isRegular_upperTriangular` | Gives source clause (3), retaining the proper-ideal hypothesis needed for regularity. | `:= sorry`. |
| `RingTheory.Sequence.IsKoszulRegularSequence.map_span_eq_span_upperTriangular` | Keeps source clause (4) as a thin hypothesis-compatible companion, while the stronger family-level identity remains separately reusable. | `:= sorry`. |

## Concrete-data audit

`Index` is axiom-free. `Ring` is the displayed `Localization.Away` type, while
`matrix` and `family` have axiom output
`[propext, Classical.choice, Quot.sound]` and no `sorryAx`. The flatness and
smoothness instances are Prop fields. No matrix, localization element, or
transformed family is selected through a theorem or existential witness.

## Exact proof-unit manifest

The following seven declarations in
`ReasLib/RingTheory/Sequence/Koszul/Regularity/UpperTriangular.lean` have bodies
exactly `:= sorry`:

1. `RingTheory.Sequence.UpperTriangular.faithfullyFlat`
2. `RingTheory.Sequence.UpperTriangular.smooth`
3. `RingTheory.Sequence.UpperTriangular.matrix_apply`
4. `RingTheory.Sequence.UpperTriangular.family_apply`
5. `RingTheory.Sequence.UpperTriangular.map_span_eq_span`
6. `RingTheory.Sequence.IsKoszulRegularSequence.isRegular_upperTriangular`
7. `RingTheory.Sequence.IsKoszulRegularSequence.map_span_eq_span_upperTriangular`

