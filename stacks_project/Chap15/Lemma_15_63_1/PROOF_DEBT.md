# Lemma 15.63.1 integration

This facade recalls the canonical Tor product, unit, scalar action, and first-variable functoriality
laws for tag `068K`; it has no local proof debt.

| Recalled API | Design reason |
|---|---|
| `CategoryTheory.ModuleCat.Tor.Product.map_mul` | Multiplicativity is a standalone naturality square so callers can rewrite products without importing a new graded-algebra-hom datum. |
| `CategoryTheory.ModuleCat.Tor.Product.map_unit` | The degree-zero unit law is separate because it has different indexing and can be used independently of positive-degree multiplication. |
| `CategoryTheory.ModuleCat.Tor.Product.map_scalar` | Second-algebra linearity is not conflated with multiplicativity and remains available for scalar-action calculations. |
| `CategoryTheory.ModuleCat.Tor.Product.map_preserves_mul_and_unit` | The paired proposition matches the source's principal claim while still avoiding construction of an unnecessary bundled homomorphism. |
| `CategoryTheory.ModuleCat.Tor.Product.mul` | The multiplication is explicit reusable data built from the existing Tor and derived-tensor owners, with model choice confined to its owner leaf. |
| `CategoryTheory.ModuleCat.Tor.Product.unit` | The canonical degree-zero unit is a separate data owner so its normalization can be used without unfolding multiplication. |

Construction and model-boundary details remain in the Tor-product debt file.
