# Galois integral-closure residue-field proof debt

This leaf specializes the profinite invariant residue-field API to a Galois integral closure.
It owns the `0BRK` conclusions and the `09ED` separability companions.

## Concrete data audit

`integralClosure.ResidueField.algebraOfBase` is the canonical algebra structure supplied by a
lying-over pair. It is explicit and has no independent witness choice. All declarations in the
table below are proposition-valued transports or class facts.

## Proof unit manifest

| Declaration | Proof body | Status |
| --- | --- | --- |
| `integralClosure.ResidueField.normal` | `:= sorry` | pending |
| `integralClosure.ResidueField.stabilizerHom_surjective` | `:= sorry` | pending |
| `integralClosure.ResidueField.isSeparable_iff_of_under_eq` | `:= sorry` | pending |
| `integralClosure.ResidueField.isSeparable_iff_of_maximal` | `:= sorry` | pending |
| `integralClosure.ResidueField.isGalois_of_separable` | `:= sorry` | pending |

Normality and stabilizer surjectivity specialize the profinite invariant owners using the
canonical Galois action. Separability is transported along prime orbits, and the final result
combines that hypothesis with normality to obtain `IsGalois`.
