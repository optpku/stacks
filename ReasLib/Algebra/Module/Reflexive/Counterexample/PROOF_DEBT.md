# Reflexive counterexample: API design and proof debt

This leaf owns the complete concrete example from 15.23.17.  Keeping its ring,
ideal, maps, equivalences, and properties in one namespace prevents downstream
files from reconstructing incompatible subtype elements or module actions.

## API design reasons

| Declaration | Reuse | Design reason | Status |
| --- | ---: | --- | --- |
| `Module.ReflexiveCounterexample.PolynomialRing` | 5/5 | Uses the canonical `MvPolynomial (Fin 2) k` model and gives the ambient carrier a stable name without adding notation. | explicit abbrev |
| `Module.ReflexiveCounterexample.x` | 5/5 | Fixes coordinate zero once, avoiding repeated `Fin` casts in every generator. | explicit data |
| `Module.ReflexiveCounterexample.y` | 5/5 | Symmetric coordinate-one datum for the source presentation. | explicit data |
| `Module.ReflexiveCounterexample.ring` | 5/5 | Stores exactly `k[y, x^2, xy, x^3]` as a `Subalgebra`; `Algebra.adjoin` is the canonical owner for this generated ring. | explicit data |
| `Module.ReflexiveCounterexample.y_mem_ring` | 4/5 | Isolates the membership proof needed to construct the corresponding subtype generator. | `:= sorry` |
| `Module.ReflexiveCounterexample.xSq_mem_ring` | 4/5 | Separate membership proof keeps each generator independently rewritable. | `:= sorry` |
| `Module.ReflexiveCounterexample.xy_mem_ring` | 4/5 | Separate membership proof for the mixed generator. | `:= sorry` |
| `Module.ReflexiveCounterexample.xCube_mem_ring` | 4/5 | Separate membership proof for the odd-power generator. | `:= sorry` |
| `Module.ReflexiveCounterexample.idealGeneratorY` | 4/5 | Packages the exact ambient polynomial and its membership proof as a stable subtype value. | explicit data |
| `Module.ReflexiveCounterexample.idealGeneratorXSq` | 4/5 | Same subtype boundary for `x^2`; avoids proof-term mismatches inside sets. | explicit data |
| `Module.ReflexiveCounterexample.idealGeneratorXY` | 4/5 | Same subtype boundary for `xy`. | explicit data |
| `Module.ReflexiveCounterexample.idealGeneratorXCube` | 4/5 | Same subtype boundary for `x^3`. | explicit data |
| `Module.ReflexiveCounterexample.idealGeneratorSet` | 4/5 | Exposes the four mathematical generators as a `Set`, the direct input expected by `Ideal.span`. | explicit data |
| `Module.ReflexiveCounterexample.ideal` | 5/5 | Uses `Ideal.span` rather than a custom carrier, preserving all canonical ideal API. | explicit data |
| `Module.ReflexiveCounterexample.ideal_mul_mem_ring` | 5/5 | This is the closure fact that makes every later multiplication map land in the subalgebra. | `:= sorry` |
| `Module.ReflexiveCounterexample.mulIntoRing` | 5/5 | Keeps the bilinear formula explicit before bundling either variable; this is the single computational owner for both dual maps. | explicit data |
| `Module.ReflexiveCounterexample.mulIntoRing_add_right` | 4/5 | Supplies the first additivity law independently for `idealElementAction`. | `:= sorry` |
| `Module.ReflexiveCounterexample.mulIntoRing_smul_right` | 4/5 | Supplies the first scalar law with the canonical subalgebra action. | `:= sorry` |
| `Module.ReflexiveCounterexample.mulIntoRing_add_left` | 4/5 | Supplies the second additivity law independently for `ambientElementAction`. | `:= sorry` |
| `Module.ReflexiveCounterexample.mulIntoRing_smul_left` | 4/5 | Supplies the second scalar law without inventing a global bilinear-map wrapper. | `:= sorry` |
| `Module.ReflexiveCounterexample.idealElementAction` | 5/5 | Bundles multiplication by an ideal element as the canonical dual functional. | explicit data |
| `Module.ReflexiveCounterexample.idealElementAction_add` | 4/5 | Provides the outer additivity law used to bundle `idealToAmbientDual`. | `:= sorry` |
| `Module.ReflexiveCounterexample.idealElementAction_smul` | 4/5 | Provides the outer scalar law used to bundle `idealToAmbientDual`. | `:= sorry` |
| `Module.ReflexiveCounterexample.idealToAmbientDual` | 5/5 | The forward multiplication map is explicit data, shared by the first equivalence and its inverse law. | explicit data |
| `Module.ReflexiveCounterexample.ambientDual_evalOne_mem_ideal` | 5/5 | Isolates the only subtype-membership obligation in evaluation at one. | `:= sorry` |
| `Module.ReflexiveCounterexample.ambientDualAtOne` | 5/5 | Makes evaluation at one computationally explicit together with its ideal-membership proof. | explicit data |
| `Module.ReflexiveCounterexample.ambientDualAtOne_add` | 4/5 | Supplies additivity for the bundled evaluation map. | `:= sorry` |
| `Module.ReflexiveCounterexample.ambientDualAtOne_smul` | 4/5 | Supplies scalar compatibility for the bundled evaluation map. | `:= sorry` |
| `Module.ReflexiveCounterexample.ambientDualToIdeal` | 5/5 | Bundles the explicit evaluation formula as the forward map of the first displayed equivalence. | explicit data |
| `Module.ReflexiveCounterexample.ambientDualToIdeal_bijective` | 4/5 | Gives an ergonomic proposition for clients that only need bijectivity, independent of the chosen equivalence packaging. | `:= sorry` |
| `Module.ReflexiveCounterexample.ambientDualToIdeal_comp_idealToAmbientDual` | 5/5 | First explicit inverse law; it lets the equivalence use a known inverse map rather than an inverse selected from bijectivity. | `:= sorry` |
| `Module.ReflexiveCounterexample.idealToAmbientDual_comp_ambientDualToIdeal` | 5/5 | Second explicit inverse law, completing the data-safe `LinearEquiv.ofLinear` construction. | `:= sorry` |
| `Module.ReflexiveCounterexample.ambientDualEquivIdeal` | 5/5 | Uses the two explicit linear maps through `LinearEquiv.ofLinear`; no hidden theorem-level choice determines either direction. | explicit data with deferred law fields |
| `Module.ReflexiveCounterexample.ambientDualEquivIdeal_apply` | 5/5 | Stable forward computation rule, so consumers never unfold `LinearEquiv.ofLinear`. | `:= sorry` |
| `Module.ReflexiveCounterexample.ambientDualEquivIdeal_symm_apply` | 5/5 | Stable inverse computation rule exposing multiplication. | `:= sorry` |
| `Module.ReflexiveCounterexample.ambientDualEquivIdeal_unique` | 4/5 | Characterizes the equivalence by its explicit forward map and prevents dependence on packaging details. | `:= sorry` |
| `Module.ReflexiveCounterexample.ambientElementAction` | 5/5 | Bundles multiplication by an ambient polynomial as a functional on the ideal. | explicit data |
| `Module.ReflexiveCounterexample.ambientElementAction_add` | 4/5 | Supplies additivity for the second multiplication map. | `:= sorry` |
| `Module.ReflexiveCounterexample.ambientElementAction_smul` | 4/5 | Supplies scalar compatibility for the second multiplication map. | `:= sorry` |
| `Module.ReflexiveCounterexample.ambientToIdealDual` | 5/5 | Keeps the multiplication map into the ideal dual explicit; it is the computational direction of the second equivalence. | explicit data |
| `Module.ReflexiveCounterexample.ambientToIdealDual_bijective` | 5/5 | States the substantive bijectivity fact separately so the inverse-producing data constructor can take it as an argument. | `:= sorry` |
| `Module.ReflexiveCounterexample.idealDualEquivAmbientOf` | 5/5 | The `Of` suffix records that inverse data are constructed from an explicit `hbij`; no hidden owner theorem is used to choose the inverse. | proof-parametric data |
| `Module.ReflexiveCounterexample.idealDualEquivAmbientOf_symm_apply` | 5/5 | Exposes the computationally explicit multiplication direction, which is the inverse of the displayed equivalence. | `:= sorry` |
| `Module.ReflexiveCounterexample.idealDualEquivAmbientOf_unique` | 4/5 | Characterizes the equivalence by its inverse linear map, the direction with a closed formula. | `:= sorry` |
| `Module.ReflexiveCounterexample.idealDualEquivAmbientOf_congr` | 5/5 | Proves independence from the proof argument used by `LinearEquiv.ofBijective`. | `:= sorry` |
| `Module.ReflexiveCounterexample.ringIsNoetherian` | 5/5 | Noetherianity is canonical structure for this fixed ring, so it is an instance. | `:= sorry` |
| `Module.ReflexiveCounterexample.ambientModuleFinite` | 5/5 | Finiteness of the ambient polynomial ring over the example subalgebra is canonical and is therefore an instance. | `:= sorry` |
| `Module.ReflexiveCounterexample.ambient_isReflexive` | 5/5 | Keeps the example's main module property as an explicit theorem, avoiding broad instance search through a parameterized counterexample namespace. | `:= sorry` |
| `Module.ReflexiveCounterexample.ambient_serreConditionSTwo` | 5/5 | Records the module-side `S2` conclusion independently from reflexivity for consumers comparing the two notions. | `:= sorry` |
| `Module.ReflexiveCounterexample.ring_not_serreConditionSTwo` | 5/5 | Supplies the negative ring-side clause that makes the construction a counterexample. | `:= sorry` |

The two local `Module` instances are deliberate definitional pins: the ambient
polynomial ring uses `Subalgebra.moduleLeft`, and the ideal subtype uses
`SMulMemClass.toModule`.  They are not exported as competing global instances.
The example-wide theorems retain `[Field k]`, matching the source construction;
only the ambient `PolynomialRing` abbreviation is generalized to a commutative
semiring because that data has no field dependence.

## Concrete-data audit

The added `#print axioms` checks distinguish formulas from their proof fields:

- `ring`, `x`, and `y` have no `sorryAx`.
- The four generator subtype values, `idealGeneratorSet`, and `ideal` inherit
  `sorryAx` only through their membership proofs.  Their carrier values are the
  displayed polynomials and are not selected by a proof.
- `mulIntoRing` and `ambientDualAtOne` inherit `sorryAx` only through subtype
  membership.  `idealElementAction`, `idealToAmbientDual`,
  `ambientDualToIdeal`, `ambientElementAction`, and `ambientToIdealDual` add
  deferred linearity law fields, while every `toFun` remains explicit.
- `ambientDualEquivIdeal` uses explicit forward and inverse linear maps through
  `LinearEquiv.ofLinear`.  Only the two inverse-law fields are deferred.
- `idealDualEquivAmbientOf` takes `hbij` explicitly.  Its remaining `sorryAx`
  comes from the law fields of the explicit input map `ambientToIdealDual`, not
  from a hidden bijectivity theorem or an opaque owner-level choice.  The
  `_congr` theorem records proof independence.

These uses satisfy the concrete-data rule: all non-Prop carrier functions are
visible in the definitions, and every deferred obligation is proof-valued.

## Exact proof-unit manifest

The following declarations in
`ReasLib/Algebra/Module/Reflexive/Counterexample.lean` have body exactly
`:= sorry`:

1. `Module.ReflexiveCounterexample.y_mem_ring`
2. `Module.ReflexiveCounterexample.xSq_mem_ring`
3. `Module.ReflexiveCounterexample.xy_mem_ring`
4. `Module.ReflexiveCounterexample.xCube_mem_ring`
5. `Module.ReflexiveCounterexample.ideal_mul_mem_ring`
6. `Module.ReflexiveCounterexample.mulIntoRing_add_right`
7. `Module.ReflexiveCounterexample.mulIntoRing_smul_right`
8. `Module.ReflexiveCounterexample.mulIntoRing_add_left`
9. `Module.ReflexiveCounterexample.mulIntoRing_smul_left`
10. `Module.ReflexiveCounterexample.idealElementAction_add`
11. `Module.ReflexiveCounterexample.idealElementAction_smul`
12. `Module.ReflexiveCounterexample.ambientDual_evalOne_mem_ideal`
13. `Module.ReflexiveCounterexample.ambientDualAtOne_add`
14. `Module.ReflexiveCounterexample.ambientDualAtOne_smul`
15. `Module.ReflexiveCounterexample.ambientDualToIdeal_bijective`
16. `Module.ReflexiveCounterexample.ambientDualToIdeal_comp_idealToAmbientDual`
17. `Module.ReflexiveCounterexample.idealToAmbientDual_comp_ambientDualToIdeal`
18. `Module.ReflexiveCounterexample.ambientDualEquivIdeal_apply`
19. `Module.ReflexiveCounterexample.ambientDualEquivIdeal_symm_apply`
20. `Module.ReflexiveCounterexample.ambientDualEquivIdeal_unique`
21. `Module.ReflexiveCounterexample.ambientElementAction_add`
22. `Module.ReflexiveCounterexample.ambientElementAction_smul`
23. `Module.ReflexiveCounterexample.ambientToIdealDual_bijective`
24. `Module.ReflexiveCounterexample.idealDualEquivAmbientOf_symm_apply`
25. `Module.ReflexiveCounterexample.idealDualEquivAmbientOf_unique`
26. `Module.ReflexiveCounterexample.idealDualEquivAmbientOf_congr`
27. `Module.ReflexiveCounterexample.ringIsNoetherian`
28. `Module.ReflexiveCounterexample.ambientModuleFinite`
29. `Module.ReflexiveCounterexample.ambient_isReflexive`
30. `Module.ReflexiveCounterexample.ambient_serreConditionSTwo`
31. `Module.ReflexiveCounterexample.ring_not_serreConditionSTwo`
