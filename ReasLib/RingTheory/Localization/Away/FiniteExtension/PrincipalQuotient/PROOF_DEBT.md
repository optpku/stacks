# Proof Debt: Principal-Power Quotient Lifting

This manifest covers the one-row and functorial principal-quotient lifting owners for tags `0GLT`
and `0GLU`.

| Declaration | Remaining proof route | Debt kind |
|---|---|---|
| `CategoryTheory.CommSq.map_algebraMap_eq` | Evaluate the commuting-square morphism equality on the scalar and simplify the bundled ring-hom coercions. | `:= sorry` glue proposition |
| `Localization.Away.exists_finiteExtension_quotientIso` | Uniformly clear denominators in a finite presentation, transfer numerator relations across the deep quotient equivalence, construct the finite injective target algebra, and identify its first principal quotient and commuting reduction square. | `:= sorry` existence proposition |
| `Localization.Away.exists_functorial_finiteExtension_quotientIso` | Clear denominators simultaneously in both rows, transport the compatible numerator data through the input square, construct the map between the two lifted finite algebras, and verify all three quotient squares. | `:= sorry` existence proposition |

The two existence statements follow the source and intentionally keep their output rings and maps
existential.  No chosen lift is installed as a reusable datum.
