# API Rationale: Lemma 15.111.1

| Recalled API | Design reason |
|---|---|
| `typed specialization of MulSemiringActionHom.exists_monic_map_eq_orbit` | The source check records the monic orbit polynomial for a fixed element under a surjective equivariant map. |
| `FixedPoints.subring_isInvariant` | The fixed subring inclusion is canonically an invariant extension, supplying the structural hypothesis for orbit arguments. |
| `MulSemiringActionHom.fixedPoints` | An equivariant ring homomorphism restricts canonically to fixed subrings. |
| `MulSemiringActionHom.subtype_comp_fixedPoints` | The subtype composition formula characterizes that restricted map in the ambient rings. |
| `MulSemiringActionHom.exists_monic_map_eq_orbit` | The generic theorem owns the orbit-polynomial lift and avoids selecting preimages globally. |

The restricted map is concrete canonical data; invariance and polynomial existence are properties.
The orbit polynomial is returned existentially because lifting coefficients through a surjection is
noncanonical.
