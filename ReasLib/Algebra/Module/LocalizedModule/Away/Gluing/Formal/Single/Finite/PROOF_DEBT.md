# API rationale: finite principal-adic formal gluing

The functor data are explicit restrictions of the canonical module-level
formal-gluing functor.  Deferred proofs only certify finiteness, the pullback
map square, functor laws, and the final equivalence.

## Proof-unit manifest

The following theorem bodies in `Formal/Single/Finite.lean` are exactly
`:= sorry`.

1. `FGModuleCat.extendScalarsObj_finite`
2. `principalAdicFormalGlueingSingleFunctor_fst_finite`
3. `principalAdicFormalGlueingSingleFunctor_snd_finite`
4. `principalAdicFormalGlueingFGMap_comm`
5. `principalAdicFormalGlueingFGMap_id`
6. `principalAdicFormalGlueingFGMap_comp`
7. `principalAdicFormalGlueingFGFunctor_isEquivalence`

The object membership proofs, pullback-square proof, and functor laws are
Prop-valued fields.  The module carriers, component maps, comparison
isomorphism, object function, and morphism function are concrete data.
