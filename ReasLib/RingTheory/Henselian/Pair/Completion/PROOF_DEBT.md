# Pair Henselization and adic completion: API design and proof debt

This leaf owns the two canonical completion comparison maps and the five clauses of tag `0AGV`
for a Noetherian ring pair.

## API design reasons

| Declaration | Reuse | Design reason | Proof status |
| --- | ---: | --- | --- |
| `adicCompletionIdeal` | 5/5 | The distinguished ideal in the completion is canonically the extension of `X.ideal`; an abbrev keeps it definitionally equal to `Ideal.map`. | complete abbrev |
| `adicCompletionPair` | 5/5 | Packages the preceding canonical ideal for use with the pair-Henselization adjunction without introducing a new structure. | complete abbrev |
| `adicCompletion_henselian` | 5/5 | Names the fact that Noetherian adic completion is complete for the extended ideal and hence henselian. It is separately reusable from the comparison map. | `:= sorry` |
| `toAdicCompletionPair_commutes` | 4/5 | Exposes the quotient square as a rewriting theorem for later categorical calculations. | `:= sorry` |
| `toAdicCompletionPair` | 5/5 | The source-to-completion pair morphism is deterministic data. Its square law is closed directly on quotient representatives, so it does not inherit the deferred public rewrite theorem. | complete data definition |
| `henselizationToAdicCompletion` | 5/5 | Transposes the preceding pair morphism through the Henselization adjunction and exposes the underlying ring map `A^h -> A^completion`. The target henselian proof is constructed internally from Mathlib completeness, keeping the map free of `sorryAx`. | complete data definition |
| `adicCompletionMapToHenselization` | 5/5 | This is the opposite comparison on completed modules, built canonically by `AdicCompletion.map`; it is kept separate because clause (1) concerns this direction. | complete abbrev |
| `adicCompletion_map_toHenselization_bijective` | 5/5 | States clause (1) directly on the canonical linear map without selecting an inverse. | `:= sorry` |
| `henselizationRing_isNoetherian` | 5/5 | Clause (2) is an unbundled Prop theorem rather than a global instance, avoiding a potentially expensive instance-search path through pair Henselization. | `:= sorry` |
| `henselizationToAdicCompletion_flat` | 5/5 | Keeps clause (4) at the ring-hom level, which is the weakest owner for flatness and avoids adding an unnecessary algebra wrapper. | `:= sorry` |
| `henselizationToAdicCompletion_faithfullyFlat` | 5/5 | Clause (5) is exposed independently because callers often need faithful flatness directly rather than reconstructing it from flatness and special-fiber arguments. | `:= sorry` |

`[IsNoetherianRing X.ring]` is retained exactly where finite generation/completeness arguments
need it. `[henselianPairInclusion.IsRightAdjoint]` remains the structural input selecting one
coherent Henselization functor. Neither is reconstructed by local instances in the public API.

Both concrete pair/ring maps have `#print axioms` output without `sorryAx`. The implementation
deliberately repeats two short closed proof obligations inside data constructors: quotient-square
commutativity is checked by extensionality and `rfl`, while completion henselianity is obtained
from `AdicCompletion.isAdicComplete`, `IsAdicComplete.map_algebraMap_iff`, and
`IsAdicComplete.henselianRing`. The corresponding public Prop theorems remain deferred because
they are useful named interfaces, but concrete data does not consume them.

## Exact proof-unit manifest

All deferred declarations are in `ReasLib/RingTheory/Henselian/Pair/Completion.lean` and have
bodies exactly `:= sorry`.

1. `RingPairCat.adicCompletion_henselian` -- transport adic completeness to the extended ideal
   and apply the complete-pair henselian theorem.
2. `RingPairCat.toAdicCompletionPair_commutes` -- verify the canonical quotient square.
3. `RingPairCat.adicCompletion_map_toHenselization_bijective` -- compare all infinitesimal
   quotients and use completion extensionality.
4. `RingPairCat.henselizationRing_isNoetherian` -- descend Noetherianity through the flat,
   infinitesimally identical Henselization map.
5. `RingPairCat.henselizationToAdicCompletion_flat` -- use the quotientwise completion
   comparison.
6. `RingPairCat.henselizationToAdicCompletion_faithfullyFlat` -- combine flatness with the
   unchanged closed fiber/Jacobson criterion.
