# Cotangent comparison across fields: API design and proof debt

| Declaration | Design reason |
| --- | --- |
| `KaehlerDifferential.baseFieldComparison` | Names the canonical degree `0` composite from base-changed differentials to differentials after changing both fields. |
| `KaehlerDifferential.finiteDimensional_ker_baseFieldComparison` | Isolates finiteness of the degree `0` kernel. |
| `KaehlerDifferential.finiteDimensional_cokernel_baseFieldComparison` | Isolates finiteness of the degree `0` cokernel. |
| `Algebra.H1Cotangent.baseFieldComparison` | Names the parallel degree `-1` composite on first cotangent homology. |
| `Algebra.H1Cotangent.finiteDimensional_ker_baseFieldComparison` | Isolates finiteness of the degree `-1` kernel. |
| `Algebra.H1Cotangent.finiteDimensional_cokernel_baseFieldComparison` | Isolates finiteness of the degree `-1` cokernel. |
| `Algebra.baseFieldComparison_eulerCharacteristic_eq_trdeg_sub_trdeg` | Packages the alternating four-term finrank expression and identifies it with the difference of the two vertical transcendence degrees. |

The comparison maps are explicit abbreviations built from canonical cotangent
maps; they are not reconstructed inside the finiteness theorems. The public
square keeps all four field universes independent. Finite type is required only
for the two vertical extensions `k -> k'` and `K -> K'`, exactly where the
finite-dimensional kernel and cokernel statements need it.

## Concrete-data audit

Both `baseFieldComparison` maps are explicit compositions and do not depend on
`sorryAx`. The five remaining declarations are Prop/typeclass proofs. No
kernel basis, quotient basis, inverse, or finite-dimensional witness is exposed
as computational data.

## Exact proof-unit manifest

The following five declarations in
`ReasLib/RingTheory/Extension/Cotangent/Field/BaseChange.lean` have bodies
exactly `:= sorry`:

1. `KaehlerDifferential.finiteDimensional_ker_baseFieldComparison`
2. `KaehlerDifferential.finiteDimensional_cokernel_baseFieldComparison`
3. `Algebra.H1Cotangent.finiteDimensional_ker_baseFieldComparison`
4. `Algebra.H1Cotangent.finiteDimensional_cokernel_baseFieldComparison`
5. `Algebra.baseFieldComparison_eulerCharacteristic_eq_trdeg_sub_trdeg`
