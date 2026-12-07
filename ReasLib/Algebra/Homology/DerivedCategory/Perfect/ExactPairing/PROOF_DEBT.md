# Proof Debt: Perfect Objects and Exact Pairings

The canonical derived dual and its comparison with a chosen left dual are explicit data assembled
from `MonoidalClosed.Dual.leftDualIso`, the unit comparison, and the `RHom` closed comparison. The
deferred declarations below are proposition-valued characterizations only.

| Owner module | Proof unit | Required mathematical content |
|---|---|---|
| `Perfect/ExactPairing` | `CategoryTheory.DerivedCategory.IsPerfect.of_exactPairing` | Show that exact duality makes the represented Hom functor preserve coproducts, then use perfectness iff compactness in `D(R)`. |
| `Perfect/ExactPairing` | `CategoryTheory.DerivedCategory.isLeftDualizable_iff_isPerfect` | Identify left-dualizable objects with perfect complexes using the canonical derived dual and tensor-unit comparison. |
| `Perfect/ExactPairing` | `CategoryTheory.DerivedCategory.exists_exactPairing_iff_isPerfect` | Translate exact-pairing existence to left dualizability and apply the preceding characterization. |

## Data audit

`CategoryTheory.DerivedCategory.Perfect.Duality.leftDualIso` is an explicit composite of canonical
isomorphisms. Its local `MonoidalClosed` instance pins the selected comparison `C`; it does not
choose an isomorphism through `sorry`.
