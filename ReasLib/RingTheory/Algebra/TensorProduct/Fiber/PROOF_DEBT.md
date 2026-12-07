# Tensor-product fibers: API design and proof debt

This leaf owns the fiber data and compatible-prime existence result used by `05LL`.

## API design reasons

| Declaration | Reuse | Design reason | Proof status |
| --- | ---: | --- | --- |
| `Algebra.TensorProduct.fiberRightAlgEquiv` | 5/5 | The fiber over a prime of the right algebra is exactly Mathlib's canonical cancellation-of-base-change equivalence.  It is an abbreviation, so the leaf adds a discoverable name without creating duplicate data. | concrete abbreviation, no proof debt |
| `Algebra.TensorProduct.existsPrimeOver` | 5/5 | Compatibility of the two contractions is the weakest condition for lifting both primes to the tensor product.  The conclusion is existential because no prime is canonically chosen. | `:= sorry` |

The local right-algebra instance is used only to state contraction formulas in the chosen tensor
orientation.  Residue fields make the equivalence noncomputable, but its map is canonical and its
axiom audit contains no `sorryAx`.  No field, finite type, flatness, or nontriviality hypothesis is
added to either API.

## Exact proof-unit manifest

`Algebra.TensorProduct.existsPrimeOver` in
`ReasLib/RingTheory/Algebra/TensorProduct/Fiber.lean` is the only deferred declaration and has body
exactly `:= sorry`.  Prove it by passing to the common residue-field fiber, choosing a prime of the
nonzero tensor product, and transporting its contractions back through the canonical maps.
