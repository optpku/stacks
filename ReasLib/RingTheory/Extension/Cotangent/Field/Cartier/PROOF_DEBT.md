# Cartier equality over fields: API design and proof debt

| Declaration | Design reason |
| --- | --- |
| `Algebra.H1Cotangent.finiteDimensional_of_finiteType` | Supplies the missing finite-dimensional instance for degree `-1`; degree `0` differentials already use Mathlib's canonical finite-type instance. |
| `Algebra.cartier_equality` | States the Euler-characteristic identity directly in terms of transcendence degree and the two canonical finite dimensions. |

The owner assumes only a finite-type extension of fields. Clause (1) is not
duplicated because `KaehlerDifferential.finite` already provides it. The
transcendence degree is converted with `Cardinal.toNat` and `Int.ofNat` so the
formula has the same integer codomain as subtraction of the two finranks.

Both declarations are Prop/typeclass proof content; this leaf introduces no
basis, finite spanning set, or chosen transcendence basis.

## Exact proof-unit manifest

The following two declarations in
`ReasLib/RingTheory/Extension/Cotangent/Field/Cartier.lean` have bodies exactly
`:= sorry`:

1. `Algebra.H1Cotangent.finiteDimensional_of_finiteType`
2. `Algebra.cartier_equality`
