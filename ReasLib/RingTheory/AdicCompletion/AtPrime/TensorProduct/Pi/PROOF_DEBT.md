# Product of completed local factors proof debt

This leaf assembles the coordinate maps at all primes of `S` lying over a
fixed prime `p` of `R`.  The coordinate and product algebra homomorphisms are
explicit data; their formulas and finite Noetherian bijectivity are deferred
propositions.

## API rationale

| Declaration | Reuse | Design reason |
|---|---:|---|
| `AdicCompletion.AtPrime.TensorProduct.Pi.localMap_apply_algebraMap` | 5/5 | This is the scalar-compatibility law needed to bundle the completed local ring map as an `R`-algebra homomorphism.  It is separate so the only proof field of `baseMap` is auditable. |
| `AdicCompletion.AtPrime.TensorProduct.Pi.baseMap` | 5/5 | Each lying-over prime supplies a canonical completed local `R`-algebra map.  Owning it once avoids rebuilding an `AlgHom` from `AdicCompletion.mapLocal` at every coordinate. |
| `AdicCompletion.AtPrime.TensorProduct.Pi.factor` | 5/5 | `factor p q` is the actual coordinate map on the completed tensor product, formed by the standard tensor-product product map. |
| `AdicCompletion.AtPrime.TensorProduct.Pi.factor_tmul` | 5/5 | This pure-tensor formula specifies the coordinate map in terms of its two canonical factors and is the main downstream computation rule. |
| `AdicCompletion.AtPrime.TensorProduct.Pi.map` | 5/5 | `AlgHom.pi` assembles all coordinate maps into the canonical product comparison.  Keeping it as a map, rather than only an existential equivalence, preserves projections and formulas. |
| `AdicCompletion.AtPrime.TensorProduct.Pi.map_apply` | 5/5 | Evaluation at a prime recovers `factor`; this is the projection API for the dependent product. |
| `AdicCompletion.AtPrime.TensorProduct.Pi.map_tmul` | 5/5 | The coordinatewise pure-tensor formula combines `map_apply` and `factor_tmul` in the shape used by consumers. |
| `AdicCompletion.AtPrime.TensorProduct.Pi.map_tmul_one` | 4/5 | This specializes the product map to the completed-base generator and exposes `baseMap` directly. |
| `AdicCompletion.AtPrime.TensorProduct.Pi.map_one_tmul` | 4/5 | This specializes the product map to a dense element of `S`, giving the expected local image in every coordinate. |
| `AdicCompletion.AtPrime.TensorProduct.Pi.map_bijective` | 5/5 | Finiteness over a Noetherian base is imposed only where the product comparison becomes bijective; coordinate maps remain available under the weaker structural assumptions. |

The indexing type `p.primesOver S` retains both primality and the lying-over
law as canonical subtype data.  The theorem states bijectivity instead of
choosing an inverse equivalence, so no noncanonical data is hidden.  The
`Module.Finite` and Noetherian hypotheses occur only on that theorem.

## Proof-unit manifest

| File | Declaration | Proof body | Status |
|---|---|---|---|
| `ReasLib/RingTheory/AdicCompletion/AtPrime/TensorProduct/Pi.lean` | `AdicCompletion.AtPrime.TensorProduct.Pi.localMap_apply_algebraMap` | `:= sorry` | pending |
| `ReasLib/RingTheory/AdicCompletion/AtPrime/TensorProduct/Pi.lean` | `AdicCompletion.AtPrime.TensorProduct.Pi.factor_tmul` | `:= sorry` | pending |
| `ReasLib/RingTheory/AdicCompletion/AtPrime/TensorProduct/Pi.lean` | `AdicCompletion.AtPrime.TensorProduct.Pi.map_apply` | `:= sorry` | pending |
| `ReasLib/RingTheory/AdicCompletion/AtPrime/TensorProduct/Pi.lean` | `AdicCompletion.AtPrime.TensorProduct.Pi.map_tmul` | `:= sorry` | pending |
| `ReasLib/RingTheory/AdicCompletion/AtPrime/TensorProduct/Pi.lean` | `AdicCompletion.AtPrime.TensorProduct.Pi.map_tmul_one` | `:= sorry` | pending |
| `ReasLib/RingTheory/AdicCompletion/AtPrime/TensorProduct/Pi.lean` | `AdicCompletion.AtPrime.TensorProduct.Pi.map_one_tmul` | `:= sorry` | pending |
| `ReasLib/RingTheory/AdicCompletion/AtPrime/TensorProduct/Pi.lean` | `AdicCompletion.AtPrime.TensorProduct.Pi.map_bijective` | `:= sorry` | pending |

`baseMap`, `factor`, and `map` are concrete algebra homomorphisms.  Their
`sorryAx` exposure is confined to proposition-valued scalar compatibility
inherited by the bundled structures.
