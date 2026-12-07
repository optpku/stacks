# API Rationale: Lemma 15.111.6

| Recalled API | Design reason |
|---|---|
| `typed specialization of FixedPoints.Tensor.exists_monic_ambient` | Every fixed tensor element receives a monic polynomial over the left algebra with the exact orbit-power image. |
| `typed specialization of FixedPoints.Tensor.kernel_pow_ambient` | Elements in the ambient left-map kernel satisfy the translated power identity over the base algebra. |
| `FixedPoints.Tensor.baseChange` | The tensor product over the fixed subring is the canonical base-change ring. |
| `Algebra.TensorProduct.RightAction.action` | The group action on the right tensor factor is bundled canonically on the base change. |
| `FixedPoints.Tensor.fixedPointsMap` | The left inclusion codrestricts to fixed points as the central comparison map. |
| `FixedPoints.Tensor.exists_monic_ambient` | The ambient polynomial theorem is the direct source-facing integrality input. |
| `FixedPoints.Tensor.exists_monic` | The fixed-subring version packages the same result at the invariant codomain. |
| `FixedPoints.Tensor.kernel_pow` | The invariant-map kernel identity supplies uniform shift-power control. |

Base-change ring, action, and fixed-points map are canonical data.  Ambient and invariant polynomial
forms serve different codomains, while power identities are atomic properties used later for
spectrum and residue fields.
