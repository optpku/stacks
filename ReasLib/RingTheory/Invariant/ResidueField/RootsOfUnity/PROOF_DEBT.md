# Proof debt: roots of unity in invariant residue fields

`Ideal.ResidueField.Invariant.rootsOfUnityHom` is the explicit composite of
the decomposition-group residue action with the canonical restriction of a
field automorphism to roots of unity.  The locally scoped residue-field
algebra is determined by the lying-over pair `(p, q)`.

## Concrete data audit

The homomorphism and every component map are explicit.  No automorphism or
inverse is selected by an existential proof; any inherited `sorryAx` is
confined to the Prop-valued laws of the residue-action owners.

## Proof-unit manifest

| Declaration | Canonical route | Proof status |
| --- | --- | --- |
| `Ideal.ResidueField.Invariant.rootsOfUnityHom_apply` | Unfold the explicit composite and reduce its evaluation to `stabilizerHom` followed by `MulEquiv.restrictRootsOfUnity`. | `:= sorry` |

The proof unit is owned by
`ReasLib/RingTheory/Invariant/ResidueField/RootsOfUnity.lean`.
