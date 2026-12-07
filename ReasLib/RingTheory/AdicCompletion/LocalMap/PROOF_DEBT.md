# Maps between local completions: API design and proof debt

| Declaration | Design reason |
| --- | --- |
| `AdicCompletion.localQuotientMap` | Owns the explicit finite-stage quotient map induced by a local homomorphism. |
| `AdicCompletion.localQuotientMap_compatible` | Separates the coherence certificate required by the inverse-limit lift. |
| `AdicCompletion.mapLocal` | Owns the canonical ring homomorphism between maximal-ideal completions. |
| `AdicCompletion.mapLocalAlgebra` | Provides an explicit algebra view of `mapLocal` without installing a potentially ambiguous global instance. |
| `AdicCompletion.algebraMap_mapLocalAlgebra` | Identifies the explicit algebra structure's map with `mapLocal`. |
| `AdicCompletion.evalₐ_comp_mapLocal` | Gives the bundled finite-stage specification of the completion map. |
| `AdicCompletion.evalₐ_mapLocal` | Gives the pointwise form used for rewriting evaluations. |
| `AdicCompletion.evalₐ_mapLocal_mk` | Computes a finite stage on a Cauchy representative. |
| `AdicCompletion.mapLocal_comp` | States that the completion map extends the original local homomorphism. |
| `AdicCompletion.mapLocal_apply_algebraMap` | Supplies the simp-normal pointwise extension formula. |
| `AdicCompletion.mapLocal_comp_mapLocal` | Records functorial composition for the canonical maps. |
| `AdicCompletion.mapLocal_id` | Records the identity law. |

`localQuotientMap` has an explicit formula. Its current `sorryAx` dependency is
inherited only from the Prop-valued containment certificate
`RingHom.IsLocalHom.pow_maximalIdeal_le_comap` passed to `Ideal.quotientMap`;
Mathlib's finite-stage `evalₐ` is explicit. `mapLocal` is the canonical
`liftRingHom` applied to those maps and additionally consumes the Prop-valued
compatibility certificate. `mapLocalAlgebra` is a view of that same map, not a
second datum, and is intentionally not registered as an instance. No
declaration chooses an inverse from bijectivity.

## Exact proof-unit manifest

The following nine declarations in
`ReasLib/RingTheory/AdicCompletion/LocalMap.lean` have bodies exactly
`:= sorry`:

1. `AdicCompletion.localQuotientMap_compatible`
2. `AdicCompletion.algebraMap_mapLocalAlgebra`
3. `AdicCompletion.evalₐ_comp_mapLocal`
4. `AdicCompletion.evalₐ_mapLocal`
5. `AdicCompletion.evalₐ_mapLocal_mk`
6. `AdicCompletion.mapLocal_comp`
7. `AdicCompletion.mapLocal_apply_algebraMap`
8. `AdicCompletion.mapLocal_comp_mapLocal`
9. `AdicCompletion.mapLocal_id`

The three data declarations have explicit bodies. Public `#print axioms`
checks distinguish whole-declaration proof debt from debt inherited through the
containment and coherence arguments consumed by the canonical quotient and
inverse-limit constructors.
