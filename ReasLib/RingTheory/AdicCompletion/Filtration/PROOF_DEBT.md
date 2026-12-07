# Proof Debt: Ideal-Power Filtration on Adic Completions

`Filtration.lean` constructs `AdicCompletion.quotientPowEquiv` explicitly from
finite-stage evaluation.  Its non-Prop data does not use `sorryAx`.  Each
remaining deferred declaration is Prop-valued.

| Proof unit | Required mathematical content |
|---|---|
| `AdicCompletion.range_ofPowSMul_eq_pow_smul` | Identify the completed ideal-power image with `ker (AdicCompletion.eval I M n)`, then use finite generation to identify that kernel with `I ^ n • ⊤`. |
| `AdicCompletion.quotientPowEquiv_mk` | Unfold the quotient transport and first-isomorphism equivalence on a completion representative. |
| `AdicCompletion.quotientPowEquiv_symm_mk` | Use `AdicCompletion.eval_apply` to identify the inverse first-isomorphism class with the class of `AdicCompletion.of I M x`. |

