# Flat-locus base change: API design and proof debt

This leaf owns the ascent half of the closed-subset flatness API for tags `052X` and `05LR`.

## API design reasons

| Declaration | Reuse | Design reason | Proof status |
| --- | ---: | --- | --- |
| `Ideal.FlatLocus.baseChange_of_map_le` | 5/5 | The core accepts arbitrary defining ideals `K` and `K'` in the source and base-changed algebras.  The containment of the mapped ideal is the exact contravariant condition needed for zero loci. | `:= sorry` |
| `Ideal.FlatLocus.baseChange` | 5/5 | This is the `052X` specialization where both closed subsets come from ideals of the base rings; callers avoid rebuilding the two ideal-map compositions. | `:= sorry` |
| `Ideal.FlatLocus.tensorTower_of_map_le` | 5/5 | The further-base-change core names the canonical tensor-product map explicitly and keeps the target ideal independent, so it also serves non-source closed subsets. | `:= sorry` |
| `Ideal.FlatLocus.tensorTower_add` | 5/5 | The `05LR` companion packages the recurring sum of an extended base ideal and a fixed algebra ideal while preserving the general core above. | `:= sorry` |

The local `Algebra.TensorProduct.rightAlgebra` instance is the canonical target-side algebra
structure needed to state the tensor base change; it is kept local as a definitional pin because
installing both tensor orientations globally would create ambiguous instance search.  The public
statements expose only ideals, zero loci, flatness loci, and canonical algebra maps.  No locality,
Noetherianity, finite presentation, or module finiteness is required.

## Exact proof-unit manifest

All four declarations are in `ReasLib/RingTheory/Flat/Locus/BaseChange.lean` and have bodies
exactly `:= sorry`, in the order shown in the API table.  Prove the general clauses by mapping a
prime through the tensor-product square and applying base change for localized flat modules; the
two source-shaped clauses are ideal-map and ideal-sum specializations.
