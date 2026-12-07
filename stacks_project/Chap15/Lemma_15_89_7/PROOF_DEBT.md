# API Rationale: Lemma 15.89.7

| Recalled API | Design reason |
|---|---|
| `CategoryTheory.DerivedCategory.TensorProduct.IdealPowerTorsion.quotient_isLE_zero` | Propagates the base quotient tensor bound to every positive ideal power. |
| `CategoryTheory.DerivedCategory.TensorProduct.IdealPowerTorsion.module_isLE_zero` | Extends the bound from quotient generators to arbitrary ideal-power torsion modules. |
| `CategoryTheory.DerivedCategory.TensorProduct.IdealPowerTorsion.bounded_isLE_zero` | Devissage from torsion cohomology modules to a bounded derived object. |
| `CategoryTheory.DerivedCategory.TensorProduct.IdealPowerTorsion.bounded_isLE_zero_of_nonpositive` | Ergonomic companion taking an already packaged nonpositive input bound. |

Quotient, module, and bounded-complex stages remain separate induction interfaces.  The final
companion avoids consumers manually translating the source bound into the root hypothesis.
