# Proof debt: tame inertia of Galois integral closures

This leaf owns the residue determinant character, its tame quotient, and the
scaled tame-character API for a maximal branch of a finite Galois extension of
a discrete valuation field.

## Concrete data audit

- `integralClosure.Tame.quotientHom` is the explicit codomain restriction of
  `Ideal.Cotangent.tameResidueDet`; its proof argument only certifies membership
  in the roots-of-unity subgroup.
- `integralClosure.Tame.character` is the explicit composite with
  `QuotientGroup.mk'`; no inverse of the quotient map is selected.
- `tameCard` is `Nat.card`, and `tameScale` is the displayed natural-number
  quotient of the ramification index by `tameCard`.
- `scaledCharacter` and `scaledQuotientMap` are explicit composites with
  `rootsOfUnity.powMap`.  Bijectivity is kept as a separate Prop theorem; no
  inverse is hidden in either datum.

Thus any `sorryAx` reported for these definitions is inherited from
Prop-valued membership, kernel, or divisibility proofs, not from an unspecified
carrier or map.

## Proof-unit manifest

| Declaration | Canonical route | Proof status |
| --- | --- | --- |
| `integralClosure.Tame.det_mem_roots` | Finite inertia exponent plus `Ideal.card_inertia_eq_ramificationIdxIn`. | `:= sorry` |
| `integralClosure.Tame.tameDet_mem_roots` | Quotient representative and `Ideal.Cotangent.tameResidueDet_mk`. | `:= sorry` |
| `integralClosure.Tame.character_coe_apply` | Evaluation of the explicit codomain restriction and quotient composite. | `:= sorry` |
| `integralClosure.Tame.character_ker` | One-dimensional cotangent determinant and `Ideal.Cotangent.inertiaRepresentation_ker`. | `:= sorry` |
| `integralClosure.Tame.character_surjective` | Finite image/cardinality comparison with the ramification index. | `:= sorry` |
| `integralClosure.Tame.tameInertia_isCyclic` | First isomorphism theorem and cyclicity of roots of unity. | `:= sorry` |
| `integralClosure.Tame.ringChar_eq_base` | Characteristic transport along the injective residue-field algebra map. | `:= sorry` |
| `integralClosure.Tame.modSquareInertia_eq_wildInertia_of_isSeparable` | Generic inclusion plus vanishing of the separable residue derivation. | `:= sorry` |
| `integralClosure.Tame.wildInertia_isPGroup_of_char_ne_zero` | Associated-graded filtration in residue characteristic `p`. | `:= sorry` |
| `integralClosure.Tame.wildInertia_eq_bot_of_char_zero` | Finite-order unipotent action on the characteristic-zero filtration. | `:= sorry` |
| `integralClosure.Tame.tameInertiaCard_coprime_ringChar` | Character image in residue-field units has order prime to positive characteristic. | `:= sorry` |
| `integralClosure.Tame.tameInertiaCard_coprime_or_char_zero` | Case split on residue characteristic. | `:= sorry` |
| `integralClosure.Tame.tameInertiaCard_eq_ordCompl_ramificationIdx` | Exact-sequence cardinality, wild `p`-group, and `Nat.ordCompl`. | `:= sorry` |
| `integralClosure.Tame.character_conj_compatible` | Determinant naturality and the residue roots-of-unity action. | `:= sorry` |
| `integralClosure.Tame.quotientHom_mk` | Reduction of the explicit quotient composite. | `:= sorry` |
| `integralClosure.Tame.quotientHom_injective` | `character_ker` and equality in a quotient group. | `:= sorry` |
| `integralClosure.Tame.quotientHom_surjective` | `character_surjective` lifted through the quotient map. | `:= sorry` |
| `integralClosure.Tame.quotientHom_bijective` | Pair the injective and surjective components. | `:= sorry` |
| `integralClosure.Tame.tameInertiaCard_dvd_ramificationIdx` | `Nat.ordCompl_dvd` after the tame-card formula. | `:= sorry` |
| `integralClosure.Tame.scaledCharacter_coe_apply` | `rootsOfUnity.powMap_coe_apply`. | `:= sorry` |
| `integralClosure.Tame.scaledQuotientMap_mk` | `quotientHom_mk` under the explicit power-map composite. | `:= sorry` |
| `integralClosure.Tame.scaledQuotientMap_bijective` | Power automorphism of a finite cyclic group, composed with `quotientHom_bijective`. | `:= sorry` |
| `integralClosure.Tame.scaledCharacter_ker` | Injectivity of the scaled quotient map and `QuotientGroup.ker_mk'`. | `:= sorry` |
| `integralClosure.Tame.scaledCharacter_surjective` | Surjectivity of the quotient and scaled quotient maps. | `:= sorry` |
| `integralClosure.Tame.tameScale_spec` | `Nat.ordProj_mul_ordCompl_eq_self` and residue-characteristic factorization. | `:= sorry` |
| `integralClosure.Tame.ramificationIdxIn_eq_tameScale_mul_tameCard` | First projection of `tameScale_spec`. | `:= sorry` |
| `integralClosure.Tame.tameScale_eq_one_of_char_zero` | Characteristic-zero projection of `tameScale_spec`. | `:= sorry` |
| `integralClosure.Tame.tameScale_eq_char_pow_of_char_ne_zero` | Positive-characteristic projection of `tameScale_spec`. | `:= sorry` existential Prop |
| `integralClosure.Tame.rootsOfUnity_eq_tameCard` | Tame/wild factorization and roots-of-unity power membership. | `:= sorry` |
| `integralClosure.Tame.scaledCharacter_conj_compatible` | `character_conj_compatible` and equivariance of the power map. | `:= sorry` |

All proof units are owned by
`ReasLib/FieldTheory/Galois/IntegralClosure/Tame.lean`.
