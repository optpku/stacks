# Closed-fiber local criteria: proof debt

The canonical API uses `Ideal.Fiber` and a single `S'`-module.  The lower
module structures are expressed through `RestrictScalars`, so none of the
proof units below constructs or selects an algebra, module, scalar-tower, or
tensor-product instance.

## API design

| Declaration family | Role |
| --- | --- |
| `Module.Flat.ClosedFiber` | The primary criterion: flatness of the top module over the base and on the canonical closed fiber implies flatness over the middle ring. |
| `RingHom.Flat.ClosedFiber` | The nontrivial-module consequence detecting flatness of the base-to-middle map.  `Nontrivial M` is intentionally absent from the module clause. |
| `of_noetherian` | The finite-module criterion over Noetherian local rings. |
| `of_essFinitePresentation` | The approximation-stable criterion for essentially finitely presented maps and a finitely presented module. |

The raw tensor expression is retained because it is Mathlib's standard base-change
representation.  `Algebra.TensorProduct.Right` chooses Mathlib's existing right action only
while elaborating the owner file; no local or global competing instance enters the public API.

## Exact proof-unit manifest

The following declarations have bodies exactly `:= sorry`:

| Owner file | Declaration | Remaining argument |
| --- | --- | --- |
| `Noetherian.lean` | `Module.Flat.ClosedFiber.of_noetherian` | Apply the Noetherian local criterion after transporting canonical fiber flatness to the maximal-ideal quotient. |
| `Noetherian.lean` | `RingHom.Flat.ClosedFiber.of_noetherian` | Turn the module conclusion into faithful flatness using nontriviality and Nakayama, then descend flatness of the ring map. |
| `FinitePresentation.lean` | `Module.Flat.ClosedFiber.of_essFinitePresentation` | Approximate the local diagram and finitely presented module by a Noetherian stage, apply the preceding criterion, and descend the result. |
| `FinitePresentation.lean` | `RingHom.Flat.ClosedFiber.of_essFinitePresentation` | Combine the module clause with local faithful-flatness detection and ring-map flatness descent. |
