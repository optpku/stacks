# Reflexive modules: API design and proof debt

This leaf owns reusable propositions about the canonical predicate
`Module.IsReflexive`; it does not introduce a second reflexivity predicate or any
chosen module data.  All declarations below are proposition-valued, including
the named `SerreConditionS` instance.

## API design reasons

| Declaration | Reuse | Design reason | Proof status |
| --- | ---: | --- | --- |
| `LinearMap.bijective_of_localized_bijective_or_depth_ge_two_and_not_mem_associatedPrimes` | 5/5 | Keeps the map explicit and combines the two genuinely alternative local tests at each prime.  No associated prime or localization inverse is chosen. | `:= sorry` |
| `LinearMap.bijective_of_localized_bijective_or_depth_ge_two` | 5/5 | Removes the associated-prime clause exactly when torsion-freeness of the codomain makes it automatic.  The domain and Noetherian hypotheses belong to that reduction, not to the more general theorem above. | `:= sorry` |
| `Module.Dual.eval_ker_isTorsion` | 4/5 | Exposes the kernel half of generic-fiber bijectivity independently, so consumers need not package a cokernel. | `:= sorry` |
| `Module.Dual.eval_cokernel_isTorsion` | 4/5 | Symmetric cokernel half, stated for the canonical quotient by `eval.range` rather than an existential cokernel model. | `:= sorry` |
| `Module.Dual.eval_injective_iff_isTorsionFree` | 5/5 | Gives the exact public characterization used by reflexive and torsion-free arguments; finiteness is retained because the reverse implication uses the finite generic-fiber comparison. | `:= sorry` |
| `Module.Dual.eval_surjective_of_isPrincipalIdealRing` | 5/5 | Records the reusable PID theorem; the DVR theorem below is only its source-facing specialization. | `:= sorry` |
| `Module.Dual.eval_surjective_of_isDiscreteValuationRing` | 4/5 | Keeps the textbook DVR entry directly available without forcing callers to unfold the PID instance chain. | `:= sorry` |
| `Module.IsReflexive.baseChange_of_flat` | 5/5 | Uses the canonical tensor product and a `Flat` instance; no base-change equivalence or presentation is selected. | `:= sorry` |
| `Module.IsReflexive.linearMap_of_finitePresentation` | 5/5 | Requires finite presentation only for the source of `Hom`; this is weaker and more portable than baking Noetherian finite-to-presented conversion into the owner. | `:= sorry` |
| `Module.IsReflexive.atPrime_iff_bijective_eval` | 4/5 | Isolates the exact bridge between localized reflexivity and the localized canonical evaluation map. | `:= sorry` |
| `Module.IsReflexive.localization_tfae` | 5/5 | Packages global, prime-local, and maximal-local formulations in one `List.TFAE`, avoiding pairwise theorem proliferation. | `:= sorry` |
| `Module.IsReflexive.of_exact_of_range_torsionFree` | 5/5 | Uses the represented quotient `g.range`, the weakest object determined by an exact pair, so the target need not be finite or torsion-free. | `:= sorry` |
| `Module.IsReflexive.of_exact_of_torsionFree` | 4/5 | Provides the conventional finite exact-sequence view; Noetherianity is present only to supply the finiteness needed by the range form. | `:= sorry` |
| `Module.IsReflexive.iff_exists_fin_free_quotient_torsionFree` | 5/5 | Chooses only the mathematically noncanonical rank and embedding under `Exists`; the target is the canonical model `Fin n -> R`. | `:= sorry` |
| `Module.IsReflexive.iff_forall_localization_or_depth_ge_two` | 5/5 | States the local alternative directly at each prime and does not expose associated-prime proof infrastructure. | `:= sorry` |
| `Module.IsReflexive.moduleDepth_localizationAtPrime_ge_two` | 4/5 | Separates the depth consequence from the global `S2` instance so local arguments can use it without a global ring condition. | `:= sorry` |
| `Module.IsReflexive.instSerreConditionSTwo` | 5/5 | This is a canonical property and therefore an instance; its inputs are also canonical module/ring properties, with no proof-local choices. | `:= sorry` |

Independent universes are retained wherever the imported localization and depth
interfaces permit them.  Maps and local alternatives are ordinary explicit
parameters.  Canonical structural facts (`Finite`, `IsReflexive`, `Flat`, and
Serre conditions) remain typeclass parameters.

## Exact proof-unit manifest

Every item below is declared in `ReasLib/Algebra/Module/Reflexive.lean` with
body exactly `:= sorry`:

1. `LinearMap.bijective_of_localized_bijective_or_depth_ge_two_and_not_mem_associatedPrimes`
2. `LinearMap.bijective_of_localized_bijective_or_depth_ge_two`
3. `Module.Dual.eval_ker_isTorsion`
4. `Module.Dual.eval_cokernel_isTorsion`
5. `Module.Dual.eval_injective_iff_isTorsionFree`
6. `Module.Dual.eval_surjective_of_isPrincipalIdealRing`
7. `Module.Dual.eval_surjective_of_isDiscreteValuationRing`
8. `Module.IsReflexive.baseChange_of_flat`
9. `Module.IsReflexive.linearMap_of_finitePresentation`
10. `Module.IsReflexive.atPrime_iff_bijective_eval`
11. `Module.IsReflexive.localization_tfae`
12. `Module.IsReflexive.of_exact_of_range_torsionFree`
13. `Module.IsReflexive.of_exact_of_torsionFree`
14. `Module.IsReflexive.iff_exists_fin_free_quotient_torsionFree`
15. `Module.IsReflexive.iff_forall_localization_or_depth_ge_two`
16. `Module.IsReflexive.moduleDepth_localizationAtPrime_ge_two`
17. `Module.IsReflexive.instSerreConditionSTwo`

`Module.IsReflexive.to_isTorsionFree` is an upstream canonical instance theorem
that this leaf checks but does not redefine.
