# DVR extension residue-field proof debt

This leaf owns the residue-degree clause of Definition 15.112.1 (`09E4`) and the reusable
special-fiber bridge used by tag `0BJ6`.

## API design

`residueDegree` is the canonical finite dimension of the existing residue-field extension. The
special-fiber algebra is induced by an explicit ideal-comap proof; no quotient map or residue
field is replaced by a chosen equivalent object.

## Concrete data audit

`residueDegree` is an explicit `Module.finrank`. `specialFiberAlgebra` is the canonical
`Ideal.Quotient.algebraQuotientOfLEComap` construction. An axiom audit may report `sorryAx` only
through its proposition-valued ideal-inclusion argument; the algebra carrier and operations are
not selected by `sorry`.

## Proof unit manifest

| Declaration | Proof body | Status |
| --- | --- | --- |
| `IsExtensionOfDiscreteValuationRings.residueDegree_eq_inertiaDeg` | `:= sorry` | pending |
| `IsExtensionOfDiscreteValuationRings.residueDegree_eq_finrank` | `:= sorry` | pending |
| `IsExtensionOfDiscreteValuationRings.specialFiber_ideal_le_comap` | `:= sorry` | pending |
| `IsExtensionOfDiscreteValuationRings.specialFiber_isSeparable_of_irreducible` | `:= sorry` | pending |

The first two units identify the extension interface with Mathlib's inertia degree. The last two
construct the canonical special-fiber algebra and transport separability after the weakly
unramified maximal-ideal identification.
