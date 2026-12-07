# Fibers of ind-etale maps: API design and proof debt

| Declaration | Design reason |
| --- | --- |
| `Ideal.fiberToPiResidueField` | Defines the canonical ring map from a fiber to all branch residue fields using tensor-product lifts and `RingHom.pi`; it does not choose inverse data. |
| `RingHom.IndEtale.primesOver_finite_of_isNoetherianFiber` | Isolates the weakest finiteness input: only the selected fiber, rather than the entire target, is Noetherian. |
| `RingHom.IndEtale.fiberToPiResidueField_bijective_of_isNoetherianFiber` | States the decomposition as bijectivity of the canonical map and deliberately stops before constructing a `RingEquiv`. |
| `RingHom.IndEtale.primesOver_finite` | Supplies the ergonomic target-Noetherian specialization used by textbook consumers. |
| `RingHom.IndEtale.fiberToPiResidueField_bijective` | Supplies the matching target-Noetherian decomposition view. |
| `RingHom.IndEtale.residueField_isAlgebraic_and_separable` | Keeps algebraicity and separability together because both use the same canonical residue-field algebra structure induced by lies-over. |

The local residue-field `Algebra` instance is scoped to the theorem conclusion:
the chosen prime together with its lies-over equality determines it, and a
global instance could conflict with another scalar tower. The concrete map
`Ideal.fiberToPiResidueField` is checked with `#print axioms`; all inverse-like
information remains in `Function.Bijective`, a proposition.

## Exact proof-unit manifest

The following declarations in
`ReasLib/RingTheory/RingHom/IndEtale/Fiber.lean` have bodies exactly
`:= sorry`:

1. `RingHom.IndEtale.primesOver_finite_of_isNoetherianFiber`
2. `RingHom.IndEtale.fiberToPiResidueField_bijective_of_isNoetherianFiber`
3. `RingHom.IndEtale.primesOver_finite`
4. `RingHom.IndEtale.fiberToPiResidueField_bijective`
5. `RingHom.IndEtale.residueField_isAlgebraic_and_separable`

`Ideal.fiberToPiResidueField` is concrete data with an explicit body and is
therefore outside the proof-unit count. Its `#print axioms` result is
`[propext, Classical.choice, Quot.sound]`, with no `sorryAx`.
