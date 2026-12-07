# Proof debt: Galois action on reduced DVR base change

This leaf owns the three 09EU facts needed to descend the right-factor Galois action through the
tensor nilradical and use it on normalization branches.

## Proof-unit manifest

| Declaration | Canonical route | Status |
| --- | --- | --- |
| `FieldExtension.TensorProduct.RightGalois.nilradicalStable` | Ring automorphisms preserve nilpotence, so the right-factor action preserves the tensor nilradical. | `:= sorry` proposition |
| `FieldExtension.TensorProduct.RightGalois.quotientSMulCommClass` | Descend the stable action with `Ideal.Quotient.action` and verify scalar commutation on quotient representatives from the fixed left tensor factor. | `:= sorry` proposition-valued class |
| `DVR.Field.BaseChange.Galois.exists_smul_eq_of_isMaximal` | A nonconjugate pair yields a fixed orbit separator; a positive power descends to the base DVR and contradicts the common contraction of maximal ideals. | `:= sorry` existence proposition |

All three deferred declarations are in
`ReasLib/RingTheory/DiscreteValuationRing/Extension/BaseChange/Galois.lean`, and each has one
immediately following `Proof strategy:` comment.

## Data audit

The unreduced action is the explicit `Algebra.TensorProduct.RightAction.action`; its reduction is
the explicit `Ideal.Quotient.action` attached to the named stability proof; and the
integral-closure action is Mathlib's induced action. This leaf defines no replacement action,
automorphism, quotient carrier, normalization branch, or chosen Galois transporter. The
transporter remains existential because it is noncanonical, and all current debt is
proposition-valued.
