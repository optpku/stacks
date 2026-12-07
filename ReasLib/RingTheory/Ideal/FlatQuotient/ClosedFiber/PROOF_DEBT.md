# Closed-fiber flat quotient ideals: API design and proof debt

This leaf owns the predicate and base-change criteria for tags `0526`, `0527`, and `0528`.

## API design reasons

| Declaration | Reuse | Design reason | Proof status |
| --- | ---: | --- | --- |
| `Ideal.IsClosedFiberFlatQuotient` | 5/5 | The predicate keeps `J` as an ideal of the local base, requires `J ≤ maximalIdeal R`, and tests the canonical quotient module on precisely the primes over the closed point.  It is a reducible proposition rather than a class because many ideals may satisfy it. | proposition abbreviation, no proof debt |
| `Ideal.IsClosedFiberFlatQuotient.exists_isLeast` | 5/5 | The complete Noetherian local theorem returns an existential `IsLeast` witness instead of choosing a distinguished ideal as concrete data. | `:= sorry` |
| `Ideal.IsClosedFiberFlatQuotient.baseChange_iff_map_eq_bot_of_noetherian` | 5/5 | This version isolates the Noetherian-target route.  The local map and leastness proof are explicit mathematical inputs; the target's local/Noetherian structures remain canonical instances. | `:= sorry` |
| `Ideal.IsClosedFiberFlatQuotient.baseChange_iff_map_eq_bot_of_finiteType` | 5/5 | The finite-type companion removes target Noetherianity exactly when finite type of `R → S` supplies the alternative descent argument. | `:= sorry` |

The quotient ring/module and the ideal over the closed point are deterministic `let`-bound terms
inside the reducible predicate.  This exposes the full conjunction on unfolding without creating a
second `_spec` wrapper or chosen quotient presentation.  The local
`Algebra.TensorProduct.rightAlgebra` instance selects the canonical target-side tensor action only
inside the base-change section; it is not part of the public API.

`IsNoetherianRing R`, `IsNoetherianRing S`, adic completeness of the base, and finiteness of `M`
are needed by the least-ideal theorem.  The `0527` theorem adds target Noetherianity; `0528`
replaces that assumption with `Algebra.FiniteType R S` and does not silently retain both.

## Exact proof-unit manifest

The following declarations are in
`ReasLib/RingTheory/Ideal/FlatQuotient/ClosedFiber.lean` and have bodies exactly `:= sorry`.

1. `Ideal.IsClosedFiberFlatQuotient.exists_isLeast`.
2. `Ideal.IsClosedFiberFlatQuotient.baseChange_iff_map_eq_bot_of_noetherian`.
3. `Ideal.IsClosedFiberFlatQuotient.baseChange_iff_map_eq_bot_of_finiteType`.

The existence proof combines completeness with finite-stage flat-locus approximation.  The two
base-change criteria use the leastness property together with the corresponding ascent/descent
owners from `Ideal.FlatLocus`.
