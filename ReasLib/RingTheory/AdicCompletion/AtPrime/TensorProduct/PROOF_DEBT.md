# Completed-local tensor-map proof debt

This leaf owns the canonical tensor map associated with an algebra map into a
chosen prime-local completion.  The map is explicit data; pure-tensor,
unit, and naturality properties remain proposition-valued statement-stage
proof units.

## API rationale

| Declaration | Reuse | Design reason |
|---|---:|---|
| `AdicCompletion.AtPrime.TensorProduct.map` | 5/5 | `productLeftAlgHom` combines the completed base-local map with the dense image of the right algebra.  The chosen prime `q` and algebra map `f` stay explicit, while the `q`-dependent completion algebra is locally pinned rather than installed globally. |
| `AdicCompletion.AtPrime.TensorProduct.map_tmul` | 5/5 | The pure-tensor formula is the defining computational interface: completed transport on the left multiplied by the dense image of `f a` on the right. |
| `AdicCompletion.AtPrime.TensorProduct.map_tmul_one` | 4/5 | This isolates the completed-base factor and lets diagram proofs rewrite it directly to `AdicCompletion.mapLocal`. |
| `AdicCompletion.AtPrime.TensorProduct.map_one_tmul` | 5/5 | This isolates the right algebra factor and records that it enters through the canonical dense map of the target completion. |
| `AdicCompletion.AtPrime.TensorProduct.map_one_tmul_isUnit` | 5/5 | Avoidance of `q` is precisely the localization criterion making the right-factor image a unit; exposing it avoids rebuilding the local-ring unit argument. |
| `AdicCompletion.AtPrime.TensorProduct.map_comp_tensorMap` | 5/5 | Naturality in the right algebra map is the reusable composition law needed for subalgebras, presentations, and restriction of scalars. |

`Relative.mapAlgebra q` and its scalar tower are deliberately local instances:
they depend on the chosen prime and cannot be globally canonical.  The public
map remains explicit non-Prop data, constructed from
`Algebra.TensorProduct.productLeftAlgHom`; no map is supplied by `sorry`.
No finite type, Noetherian, or quasi-finite assumption belongs on this base
construction.

## Proof-unit manifest

| File | Declaration | Proof body | Status |
|---|---|---|---|
| `ReasLib/RingTheory/AdicCompletion/AtPrime/TensorProduct.lean` | `AdicCompletion.AtPrime.TensorProduct.map_tmul` | `:= sorry` | pending |
| `ReasLib/RingTheory/AdicCompletion/AtPrime/TensorProduct.lean` | `AdicCompletion.AtPrime.TensorProduct.map_tmul_one` | `:= sorry` | pending |
| `ReasLib/RingTheory/AdicCompletion/AtPrime/TensorProduct.lean` | `AdicCompletion.AtPrime.TensorProduct.map_one_tmul` | `:= sorry` | pending |
| `ReasLib/RingTheory/AdicCompletion/AtPrime/TensorProduct.lean` | `AdicCompletion.AtPrime.TensorProduct.map_one_tmul_isUnit` | `:= sorry` | pending |
| `ReasLib/RingTheory/AdicCompletion/AtPrime/TensorProduct.lean` | `AdicCompletion.AtPrime.TensorProduct.map_comp_tensorMap` | `:= sorry` | pending |

The data audit may inherit `sorryAx` from the proposition-valued laws of
`Relative.mapAlgebra`; its tensor-product carrier and algebra homomorphism are
fully explicit.
