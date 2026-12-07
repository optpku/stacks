# Proof debt: chosen direct-limit comparisons

The comparison ring equivalence is an explicit input throughout this leaf.
Different chosen presentations induce different maps and scalar actions, so
none of the resulting algebra structures is installed as a global instance.

## API design reasons

| Declaration | Role and reason | Proof status |
| --- | --- | --- |
| `Ring.DirectLimit.toLimitHom` | Concrete stage map obtained by composing the canonical colimit injection with the chosen ring equivalence. | explicit data; no `sorryAx` |
| `Ring.DirectLimit.toLimitHom_comp_map` | Compatibility with transition maps; already implemented directly from `Ring.DirectLimit.of_f`. | proved |
| `Ring.DirectLimit.toLimit_isScalarTower` | Definitional scalar-tower view using local algebra pins determined by the selected maps.  The pins stay inside the theorem and do not pollute instance search. | proved |
| `Ring.DirectLimit.toLimit_isScalarTower_of_algebraMap_eq` | Adapter for an ambient algebra action known to agree with the chosen stage map. | `:= sorry` |
| `Ring.DirectLimit.toLimitHom_inverse_isScalarTower` | Scalar tower through the inverse comparison equivalence; the inverse action is deliberately local because it depends on `e`. | `:= sorry` |
| `Ring.DirectLimit.Comparison.algebraEquiv` | Concrete algebra equivalence with the chosen ring equivalence as underlying data.  Its `sorryAx` is confined to the bundled `commutes'` proof field. | explicit data with Prop-law debt |
| `Ring.DirectLimit.Comparison.algebraEquiv_apply` | Forward computation rule shielding consumers from the local algebra instance. | `:= sorry` |
| `Ring.DirectLimit.Comparison.algebraEquiv_symm_apply` | Inverse computation rule, paired with the forward specification. | `:= sorry` |

The local `letI` blocks are intentional definitional-equality pins.  They are
not promoted to canonical instances because the chosen equivalence `e` is a
mathematical input, not recoverable from the carrier types.

## Proof-unit manifest

1. `Ring.DirectLimit.toLimit_isScalarTower_of_algebraMap_eq` --
   `ReasLib/RingTheory/DirectLimit/Comparison.lean`.
2. `Ring.DirectLimit.toLimitHom_inverse_isScalarTower` -- same file.
3. `Ring.DirectLimit.Comparison.algebraEquiv.commutes'` -- same file -- bundled
   compatibility law supplied by the inline `sorry` field.
4. `Ring.DirectLimit.Comparison.algebraEquiv_apply` -- same file.
5. `Ring.DirectLimit.Comparison.algebraEquiv_symm_apply` -- same file.
