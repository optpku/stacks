# Proof debt: quasi-finite residue-field fibers

The pointwise fiber-prime criteria and the finite-type three-way fiber TFAE are
fully proved. They do not inherit `sorryAx` through concrete fiber-prime data.

## Remaining proof unit

| Declaration | Role and reason | Proof status |
| --- | --- | --- |
| `Algebra.QuasiFinite.subsingletonFiber_of_forall_not_quasiFiniteAt` | Empty-fiber consequence used by the quasi-finite decomposition arguments. It is proposition-valued and independent of the pointwise fiber-prime transport API. | `:= sorry` |

The remaining proof is in
`ReasLib/RingTheory/QuasiFinite/Fiber.lean`. No concrete definition is allowed
to depend on this proof unit.
