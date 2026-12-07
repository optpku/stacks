# API Rationale: Remark 15.111.5

| Recalled API | Design reason |
|---|---|
| `typed specialization of FixedPoints.Quotient.map_bijective_of_isUnit_card` | The source check records bijectivity when the finite group order is a unit in the ambient ring. |
| `FixedPoints.isUnit_iff` | Unit status of the group cardinal transfers between the fixed subring and ambient ring. |
| `MulSemiringActionHom.fixedPoints_surjective_of_isUnit_card` | Averaging gives surjectivity on fixed points for a surjective equivariant map. |
| `Ideal.Quotient.FixedPoints.map_injective` | The quotient fixed-points map has an atomic injectivity criterion. |
| `Ideal.Quotient.FixedPoints.map_surjective_of_isUnit_card` | Unit cardinal supplies the independent surjectivity half. |
| `Ideal.Quotient.FixedPoints.map_bijective_of_isUnit_card` | The generic quotient-level theorem combines the two map properties. |
| `FixedPoints.Quotient.comap_ideal_eq_of_isUnit_card` | The exact contraction formula discharges injectivity for the extended fixed-subring ideal. |
| `FixedPoints.Quotient.map_injective_of_isUnit_card` | The specialized map's injectivity is directly available. |
| `FixedPoints.Quotient.map_surjective_of_isUnit_card` | Its surjectivity is kept atomic for one-sided applications. |
| `FixedPoints.Quotient.map_bijective_of_isUnit_card` | The final specialized bijectivity theorem avoids selecting an inverse equivalence. |

The averaging hypothesis is explicit `IsUnit` evidence.  Generic quotient results and the canonical
extended-ideal specialization remain separate.  Injectivity and surjectivity are atomic even though
the source asks for bijectivity.
