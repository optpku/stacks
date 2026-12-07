# Regular multivariable linear forms: API design and proof debt

| Declaration | Design reason |
| --- | --- |
| `MvPolynomial.isRegular_linearForm_of_smulFamilyMap_injective` | States Stacks `068P` using the explicit coordinatewise scalar map, the algebraic hypothesis closest to the linear-form computation. |
| `MvPolynomial.isRegular_linearForm_of_awayFamilyMap_injective` | Gives the equivalent principal-open family-map formulation consumed by localization arguments, reusing the canonical Cech owner. |

The polynomial is written directly as `sum i, C (a i) * X i`; no redundant
linear-form datum or coefficient wrapper is introduced. Both declarations are
Prop-valued and require only a commutative ring and the finite index family.

## Exact proof-unit manifest

Both declarations in `ReasLib/RingTheory/MvPolynomial/LinearForm.lean` have
bodies exactly `:= sorry`:

1. `MvPolynomial.isRegular_linearForm_of_smulFamilyMap_injective`
2. `MvPolynomial.isRegular_linearForm_of_awayFamilyMap_injective`

