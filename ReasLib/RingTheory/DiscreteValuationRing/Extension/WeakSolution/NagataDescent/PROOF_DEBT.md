# Proof Debt: Nagata Descent

This manifest covers the reusable `N-2` core and its Nagata specialization for tag `0GLS`.

| Declaration | Remaining proof route | Debt kind |
|---|---|---|
| `IsExtensionOfDiscreteValuationRings.isN2Ring_of_separable_fractionRingExtension` | Split by fraction-field characteristic; use the characteristic-zero `N-1` criterion or the finite purely inseparable test, linear disjointness with the separable target fraction field, target normalization finiteness, and faithful-flat descent along the DVR extension. | `:= sorry` proposition |
| `IsExtensionOfDiscreteValuationRings.nagataRing_of_separable_fractionRingExtension` | Translate target Nagata to `N-2`, apply the core descent theorem, and translate the source `N-2` result back through the DVR Nagata equivalence. | `:= sorry` proposition |

Both declarations are canonical property implications; they select no normalization or field as
public data.
