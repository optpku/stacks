# Integral-closure quotient decompositions: API design and proof debt

This leaf owns the canonical map from the quotient of an integral closure to the corresponding
ambient quotient, together with the decomposition and localization conclusion of tag `09XH`.
The concrete quotient map is fully constructed; only proposition-valued facts remain deferred.

## API design reasons

| Declaration | Reuse | Design reason | Proof status |
| --- | ---: | --- | --- |
| `integralClosure.idealMap_le_comap` | 4/5 | This is the exact ideal-containment condition needed by any quotient map induced from the canonical inclusion `integralClosure A B -> B`. Keeping it separately named makes the algebraic compatibility reusable without exposing quotient-map implementation details. | `:= sorry` |
| `integralClosure.quotientMap` | 5/5 | The comparison is canonical data, so it is an `AlgHom` over `A / I`, not an existential theorem or a bare `RingHom`. This records scalar compatibility and lets downstream product decompositions compose algebra maps without rebuilding quotient instances. | complete data definition |
| `integralClosure.quotientMap_mk` | 5/5 | The representative formula is the computational interface for the quotient map. It is marked `simp` because reducing a canonical quotient map on a quotient constructor is terminating and removes implementation detail. | `:= sorry` |
| `exists_integralClosure_product_decomposition_mod_ideal_with_localization` | 5/5 | The theorem packages exactly the linked witnesses supplied by `09XH`: the lifted idempotent, the compatible product equivalence, its second-factor map, and the element whose away map is bijective. Keeping them in one existential statement preserves their compatibility equations and avoids globally choosing any of this noncanonical data. | `:= sorry` |

The base rings and algebras remain explicit typeclass structure, while `I` and `hprod` are
ordinary explicit inputs because they select the reduction and a noncanonical product
decomposition. The finite-type assumption belongs to the ambient algebra and the finite-module
assumption belongs only to the selected first factor; no Noetherian, local, domain, or
nontriviality assumptions are added. The four local quotient-algebra instances are scoped to the
implementation so they cannot create global instance-search alternatives.

`integralClosureQuotientScalarTower` and `ambientQuotientScalarTower` use
`IsScalarTower.of_algebraMap_eq' rfl`: they are definitional pins for Mathlib's canonical quotient
actions, not mathematical hypotheses. The concrete `quotientMap` supplies its ideal-containment
argument with a closed proof using `Ideal.mem_map_of_mem` instead of consuming the deferred public
theorem. Consequently `#print axioms integralClosure.quotientMap` contains no `sorryAx`; its only
axioms are the standard quotient/construction axioms `propext`, `Classical.choice`, and
`Quot.sound`.

The local notations `Abar`, `B'`, `IB`, `IB'`, and `Q` abbreviate repeated canonical types inside
the statement only. They deliberately do not become exported notation or parallel data owners.

## Exact proof-unit manifest

All deferred declarations are in
`ReasLib/RingTheory/IntegralClosure/QuotientDecomposition.lean` and have bodies exactly
`:= sorry`.

1. `integralClosure.idealMap_le_comap` -- use compatibility of the integral-closure inclusion
   with `algebraMap A B` and `Ideal.mem_map_of_mem`.
2. `integralClosure.quotientMap_mk` -- unfold the scalar extension of `Ideal.quotientMapₐ` and
   apply Mathlib's quotient-map representative formula.
3. `exists_integralClosure_product_decomposition_mod_ideal_with_localization` -- construct the
   compatible lifted idempotent decomposition and prove bijectivity of the selected away map.
