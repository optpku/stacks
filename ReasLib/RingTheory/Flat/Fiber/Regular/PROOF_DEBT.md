# Proof debt: regular elements on closed fibers

This leaf uses the canonical residue-field fiber as its primary surface.  The
quotient form is retained as a source-facing bridge, so users can work with
either the tensor model or the ideal quotient without making a competing
fiber construction.

## API design reasons

| Declaration | Role and reason | Proof status |
| --- | --- | --- |
| `RingHom.EssFinitePresentation.flat_quotient_and_isRegular_of_closedFiber` | Atomic textbook conjunction for callers that need both consequences at once; the closed-fiber element is expressed through `Algebra.TensorProduct.includeRight`. | `:= sorry` |
| `RingHom.EssFinitePresentation.flat_quotient_of_closedFiber` | Flatness-only projection, avoiding repeated conjunction elimination in module arguments. | `:= sorry` |
| `RingHom.EssFinitePresentation.isRegular_of_closedFiber` | Regularity-only projection, useful for multiplicative-set and non-zero-divisor arguments. | `:= sorry` |
| `RingHom.EssFinitePresentation.flat_quotient_and_isRegular_of_closedFiberQuotient` | Source-compatible quotient presentation.  It is a bridge, not a second fiber owner, because the canonical quotient/fiber identification belongs to the lower `Ideal.Fiber` layer. | `:= sorry` |

The local-ring, local-map, flatness, and essential-finite-presentation
hypotheses remain explicit; no field or noetherian strengthening is hidden in
the API.

## Proof-unit manifest

1. `RingHom.EssFinitePresentation.flat_quotient_and_isRegular_of_closedFiber` --
   `ReasLib/RingTheory/Flat/Fiber/Regular.lean`.
2. `RingHom.EssFinitePresentation.flat_quotient_of_closedFiber` -- same file.
3. `RingHom.EssFinitePresentation.isRegular_of_closedFiber` -- same file.
4. `RingHom.EssFinitePresentation.flat_quotient_and_isRegular_of_closedFiberQuotient` -- same file.
