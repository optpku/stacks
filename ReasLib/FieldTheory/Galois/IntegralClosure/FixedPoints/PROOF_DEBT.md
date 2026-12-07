# Proof debt: fixed subalgebras of a Galois integral closure

This manifest covers `ReasLib/FieldTheory/Galois/IntegralClosure/FixedPoints.lean`, the canonical
subgroup-level owner used by Stacks tag `09EH`.

## Concrete data audit

`integralClosure.FixedPoints.toFixedField` is the explicit codomain restriction of the ambient
integral-closure inclusion, and `toFixedFieldAlgebra` is its induced algebra structure.  Neither
definition chooses a carrier element or a map.  Any `sorryAx` reported by these data declarations
is inherited only from the proposition-valued proof that fixed elements land in the fixed field.

## Proof-unit manifest

| Declaration | Canonical route | Proof status |
| --- | --- | --- |
| `integralClosure.FixedPoints.mem_fixedField` | Fixed-subalgebra membership and `IntermediateField.mem_fixedField_iff`. | `:= sorry` |
| `integralClosure.FixedPoints.toFixedField_apply` | Evaluation of the explicit `AlgHom.codRestrict`. | `:= sorry` |
| `integralClosure.FixedPoints.toFixedField_injective` | Injectivity of the ambient integral-closure inclusion. | `:= sorry` |
| `integralClosure.FixedPoints.isIntegralClosure` | The canonical integral-closure characterization in `L`, restricted to `H`-fixed elements. | `:= sorry` |
