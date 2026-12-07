# Flat quotient base change: API design and proof debt

This leaf owns the concrete quotient and tensor comparisons used by the `0525` base-change
criterion.

## API design reasons

| Declaration | Reuse | Design reason | Proof status |
| --- | ---: | --- | --- |
| `Ideal.FlatQuotient.mapMemZero` | 5/5 | Converts the ideal-level equation `J.map (algebraMap R R') = bottom` into the elementwise kernel fact required by quotient lifts. | `:= sorry` |
| `Ideal.FlatQuotient.factorAlgHomOf` | 5/5 | This is the proof-parametric data owner: callers supply elementwise vanishing, and `Ideal.Quotient.liftₐ` determines the algebra homomorphism without any theorem-level choice. | concrete data, no `sorryAx` |
| `Ideal.FlatQuotient.factorAlgHom` | 5/5 | Provides the ergonomic view from the canonical ideal-image equation while reusing `factorAlgHomOf`; no second quotient map is defined. | concrete convenience data; inherited proof debt only |
| `Ideal.FlatQuotient.kernelAlgHom` | 5/5 | Names Mathlib's canonical injective comparison from the quotient by the algebra-map kernel. | concrete data, no `sorryAx` |
| `Ideal.FlatQuotient.mapSmulTop_eq_bot` | 5/5 | Isolates the proposition that a zero mapped ideal acts trivially on the base-changed module. | `:= sorry` |
| `Ideal.FlatQuotient.factorTensor` | 5/5 | Separates cancellation of the intermediate quotient base ring from quotienting the module; this map depends only on canonical tensor equivalences. | concrete data, no `sorryAx` |
| `Ideal.FlatQuotient.baseTensorOf` | 5/5 | This proof-parametric owner identifies tensoring `M / JM` with tensoring `M` when the induced ideal action is explicitly zero. | concrete data, no `sorryAx` |
| `Ideal.FlatQuotient.baseTensor` | 5/5 | Supplies the common ideal-image-zero specialization of `baseTensorOf` without duplicating its map formula. | concrete convenience data; inherited proof debt only |

The local `TensorProduct.CompatibleSMul` instance inside `factorTensor` is a documented
definitional pin: quotient-map surjectivity canonically determines it, and keeping it local avoids
polluting global instance search.  The target assumptions stop at an arbitrary commutative
`R`-algebra; flatness, Artinianity, locality, and finite generation are properties of downstream
theorems, not of these comparison maps.

`factorAlgHomOf`, `kernelAlgHom`, `factorTensor`, and `baseTensorOf` have axiom checks with no
`sorryAx`.  The convenience objects `factorAlgHom` and `baseTensor` inherit `sorryAx` only through
the proposition proofs supplied by `mapMemZero` and `mapSmulTop_eq_bot`; their non-Prop map formulas
remain those of the corresponding proof-parametric owners.

## Exact proof-unit manifest

Both deferred declarations are in
`ReasLib/RingTheory/Ideal/FlatQuotient/BaseChange.lean` and have bodies exactly `:= sorry`.

1. `Ideal.FlatQuotient.mapMemZero`.
2. `Ideal.FlatQuotient.mapSmulTop_eq_bot`.

The first follows from `Ideal.map_eq_bot_iff_le_ker`; the second rewrites the mapped ideal to
`bottom` and simplifies the induced ideal action.
