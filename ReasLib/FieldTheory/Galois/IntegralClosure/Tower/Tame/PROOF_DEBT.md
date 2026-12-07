# Proof debt: tame characters in finite Galois towers

This manifest covers
`ReasLib/FieldTheory/Galois/IntegralClosure/Tower/Tame.lean` for Stacks tags `0BU7` and `0BU8`.
All comparison homomorphisms are explicit composites of canonical residue-field maps, tame
characters, and roots-of-unity power maps.

## Proof-unit manifest

| Declaration | Canonical route | Proof status |
| --- | --- | --- |
| `integralClosure.Tower.Tame.ramificationPower_coe_apply` | `rootsOfUnity.powMap_coe_apply` with `ramificationIdxIn_dvd`. | `:= sorry` |
| `integralClosure.Tower.Tame.character_naturality` | Cotangent-determinant functoriality along restriction, residue transport, and the ramification power formula. | `:= sorry` |
| `integralClosure.Tower.Tame.character_naturality_apply` | Evaluate `character_naturality` at an inertia element. | `:= sorry` |
| `integralClosure.Tower.Tame.quotientHom_naturality` | Quotient induction using `tameInertiaHom_mk`, `quotientHom_mk`, and pointwise character naturality. | `:= sorry` |
| `integralClosure.Tower.Tame.tamePower_coe_apply` | `rootsOfUnity.powMap_coe_apply` with `tameInertiaCard_dvd`. | `:= sorry` |
| `integralClosure.Tower.Tame.scaledCharacter_naturality` | `character_naturality`, `rootsOfUnity.powMap_comp`, and tame/ramification factorization. | `:= sorry` |
| `integralClosure.Tower.Tame.scaledCharacter_naturality_apply` | Evaluate `scaledCharacter_naturality` at an inertia element. | `:= sorry` |
| `integralClosure.Tower.Tame.scaledQuotientMap_naturality` | Quotient induction using `tameInertiaHom_mk`, `scaledQuotientMap_mk`, and pointwise scaled naturality. | `:= sorry` |

## Data audit

`ramificationPower` and `tamePower` are explicit `rootsOfUnity.powMap` constructions.
`baseCharacter`, `baseQuotientHom`, `baseScaledCharacter`, and `baseScaledQuotientMap` are explicit
composites with `integralClosure.Tower.residueMap`. No new inverse, representative, or non-Prop
witness is selected by `sorry`; deferred obligations are equalities and evaluation formulas only.
